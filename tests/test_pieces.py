import json
import os
import tempfile
import threading
import unittest
import urllib.error
import urllib.request
from http.server import ThreadingHTTPServer
from unittest import mock

from objectiva import pieces
from objectiva.web import Handler

SONG = {"name": "River runs dry", "kind": "song", "text": "I used to be afraid\nYou are the light",
        "song": {"speaker": "Me", "listener": "You", "repeats": False, "other": "x"},
        "lines": ["Me: I am not afraid.", "Me>You: You are light.", " "], "observed": {"Me": {"afraid": "eclipse", "light": ""}}}


class Pieces(unittest.TestCase):
    def setUp(self):
        self.home = tempfile.TemporaryDirectory()
        self.env = mock.patch.dict(os.environ, {"APPDATA": self.home.name}, clear=False)
        self.env.start()

    def tearDown(self):
        self.env.stop()
        self.home.cleanup()

    def test_save_load_replace_delete(self):
        self.assertEqual(pieces.load(), [])
        out = pieces.save(SONG)
        self.assertEqual(len(out), 1)
        p = pieces.load()[0]
        self.assertEqual(p["lines"], ["Me: I am not afraid.", "Me>You: You are light."])
        self.assertEqual(p["observed"], {"Me": {"afraid": "eclipse"}})
        self.assertEqual(p["song"], {"speaker": "Me", "listener": "You", "repeats": False})
        pieces.save({**SONG, "name": "river  RUNS dry", "observed": {}})
        self.assertEqual([(x["name"], x["observed"]) for x in pieces.load()], [("river RUNS dry", {})])
        pieces.save({"name": "Two", "lines": ["Ana: I am kind."]})
        self.assertEqual([x["name"] for x in pieces.delete("RIVER runs dry")], ["Two"])
        self.assertEqual(pieces.load()[0]["kind"], "lines")

    def test_bad_pieces_are_refused(self):
        for bad, words in ((None, "object"), ({"name": "  "}, "name"), ({"name": "x", "observed": {"A": {"b": "happy"}}}, "observed end")):
            with self.assertRaisesRegex(ValueError, words):
                pieces.save(bad)
        self.assertFalse(pieces.path().exists())

    def test_blind_tests_are_kept_apart(self):
        pieces.save({**SONG, "seen": False})
        self.assertFalse(pieces.load()[0]["seen"])
        out = pieces.add_test("river runs DRY", {"Me": {"afraid": "eclipse", "light": ""}})
        first = out[0]["blind"][0]
        self.assertEqual((first["marks"], first["fresh"], out[0]["seen"]), ({"Me": {"afraid": "eclipse"}}, True, True))
        self.assertEqual(out[0]["observed"], {"Me": {"afraid": "eclipse"}})  # the ordinary marks are untouched
        pieces.add_test("River runs dry", {"Me": {"afraid": "asis"}})
        self.assertFalse(pieces.load()[0]["blind"][1]["fresh"])  # a retake has seen the answers
        # saving from the main screen, which knows nothing of blind tests, keeps them
        pieces.save({**SONG, "observed": {}, "blind": []})
        p = pieces.load()[0]
        self.assertEqual([t["marks"]["Me"]["afraid"] for t in p["blind"]], ["eclipse", "asis"])
        self.assertTrue(p["seen"])
        with self.assertRaisesRegex(ValueError, "no piece"):
            pieces.add_test("Nothing", {"Me": {"afraid": "asis"}})
        with self.assertRaisesRegex(ValueError, "at least one"):
            pieces.add_test("River runs dry", {})
        with self.assertRaisesRegex(ValueError, "observed end"):
            pieces.add_test("River runs dry", {"Me": {"afraid": "happy"}})

    def test_seen(self):
        pieces.save({"name": "Old", "lines": ["Ana: I am kind."]})
        self.assertTrue(pieces.load()[0]["seen"])  # saved from the main screen, so its answers were shown
        pieces.save({"name": "New", "lines": ["Ana: I am kind."], "seen": False})
        self.assertFalse(pieces.load()[1]["seen"])
        self.assertTrue(pieces.mark_seen("new")[1]["seen"])
        pieces.add_test("New", {"Ana": {"kind": "asis"}})
        self.assertFalse(pieces.load()[1]["blind"][0]["fresh"])

    def test_undo_a_blind_set(self):
        pieces.save({**SONG, "seen": False})
        pieces.save({"name": "Old", "lines": ["Ana: I am kind."]})
        pieces.add_test("Old", {"Ana": {"kind": "asis"}})
        kept = pieces.load()[1]["blind"][0]
        # a set of two: the fresh song's first test, and a retake of Old
        song = pieces.add_test("River runs dry", {"Me": {"afraid": "eclipse"}})[0]["blind"][0]
        retake = pieces.add_test("Old", {"Ana": {"kind": "vanature"}})[1]["blind"][1]
        out = pieces.undo_tests([{"name": "river runs dry", "at": song["at"]}, {"name": "Old", "at": retake["at"]}])
        self.assertEqual((out[0]["blind"], out[0]["seen"]), ([], False))  # back to fresh: its next test counts and is fresh
        self.assertEqual((out[1]["blind"], out[1]["seen"]), ([kept], True))  # the earlier test stays the one that counts
        again = pieces.add_test("River runs dry", {"Me": {"afraid": "asis"}})[0]["blind"]
        self.assertEqual(len(again), 1)
        self.assertTrue(again[0]["fresh"])
        pieces.undo_tests([{"name": "Old", "at": "not a test"}])  # nothing that matches: nothing changes
        self.assertEqual(pieces.load()[1]["blind"], [kept])
        for bad in (None, [], "x"):
            with self.assertRaisesRegex(ValueError, "which blind tests"):
                pieces.undo_tests(bad)
        with self.assertRaisesRegex(ValueError, "no piece"):
            pieces.undo_tests([{"name": "Nothing", "at": kept["at"]}])

    def test_reset_blind_tests(self):
        pieces.save({**SONG, "seen": False})
        pieces.save({"name": "Old", "lines": ["Ana: I am kind."], "observed": {"Ana": {"kind": "asis"}}})
        pieces.add_test("River runs dry", {"Me": {"afraid": "eclipse"}})
        pieces.add_test("River runs dry", {"Me": {"afraid": "asis"}})
        pieces.add_test("Old", {"Ana": {"kind": "asis"}})
        out = pieces.reset_tests(["Old"])
        self.assertEqual((len(out[0]["blind"]), out[1]["blind"], out[1]["seen"]), (2, [], True))  # Old was seen before its test
        self.assertEqual(out[1]["observed"], {"Ana": {"kind": "asis"}})  # your ordinary marks are untouched
        out = pieces.reset_tests()
        self.assertEqual([(p["blind"], p["seen"]) for p in out], [([], False), ([], True)])
        with self.assertRaisesRegex(ValueError, "list"):
            pieces.reset_tests("Old")

    def test_used_to_lines_are_read_again(self):
        from objectiva.web import _reread
        song = {"name": "Past Self", "kind": "song", "text": "Not like before when I was empty\nI am in a frenzy",
                "song": {"speaker": "Vessel", "listener": "You"},
                "lines": ["Vessel: I am not empty.", "Vessel: I am in a frenzy.", "Vessel: I am not brave."],
                "observed": {"Vessel": {"empty": "vanature"}}}
        pieces.save(song)
        pieces.save({"name": "Typed", "lines": ["Ana: I am not kind."]})
        self.assertEqual(pieces.upgrade_left_behind(_reread), 1)
        p = pieces.load()[0]
        # only the line the reader now gives as "no longer"; "brave" was added by hand and stays
        self.assertEqual(p["lines"], ["Vessel: I am no longer empty.", "Vessel: I am in a frenzy.", "Vessel: I am not brave."])
        self.assertEqual(p["observed"], {"Vessel": {"empty": "vanature"}})  # your marks are untouched
        self.assertEqual(pieces.load()[1]["lines"], ["Ana: I am not kind."])
        self.assertEqual(pieces.upgrade_left_behind(_reread), 0)

    def test_only_this_page_may_save(self):
        server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        url = f"http://127.0.0.1:{server.server_address[1]}/pieces/"
        try:
            def post(action, body, headers):
                req = urllib.request.Request(url + action, json.dumps(body).encode(), {"Content-Type": "application/json", **headers})
                return json.load(urllib.request.urlopen(req))
            with self.assertRaises(urllib.error.HTTPError) as e:
                post("save", {"piece": SONG}, {})
            self.assertEqual(e.exception.code, 403)
            self.assertEqual(len(post("save", {"piece": SONG}, {"X-Objectiva": "1"})["pieces"]), 1)
            self.assertEqual(post("list", {}, {"X-Objectiva": "1"})["pieces"][0]["name"], "River runs dry")
            with self.assertRaises(urllib.error.HTTPError) as e:
                post("blind", {"name": "River runs dry", "marks": {"Me": {"afraid": "asis"}}}, {})
            self.assertEqual(e.exception.code, 403)
            out = post("blind", {"name": "River runs dry", "marks": {"Me": {"afraid": "asis"}}}, {"X-Objectiva": "1"})
            self.assertEqual(len(out["pieces"][0]["blind"]), 1)
            self.assertTrue(post("seen", {"name": "River runs dry"}, {"X-Objectiva": "1"})["pieces"][0]["seen"])
            at = out["pieces"][0]["blind"][0]["at"]
            with self.assertRaises(urllib.error.HTTPError) as e:
                post("blind_undo", {"tests": [{"name": "River runs dry", "at": at}]}, {})
            self.assertEqual(e.exception.code, 403)
            self.assertEqual(post("blind_undo", {"tests": [{"name": "River runs dry", "at": at}]}, {"X-Objectiva": "1"})["pieces"][0]["blind"], [])
            post("blind", {"name": "River runs dry", "marks": {"Me": {"afraid": "asis"}}}, {"X-Objectiva": "1"})
            self.assertEqual(post("blind_reset", {}, {"X-Objectiva": "1"})["pieces"][0]["blind"], [])
        finally:
            server.shutdown()
            server.server_close()


if __name__ == "__main__":
    unittest.main()
