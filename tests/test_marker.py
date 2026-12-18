import json
import os
import tempfile
import threading
import unittest
import urllib.error
import urllib.request
from http.server import ThreadingHTTPServer
from unittest import mock

from objectiva import marker, pieces
from objectiva.web import Handler, _run_request

WORKED = ["Sam: I am a good writer.", "Riley>Sam: You are not a good writer.", "Sam: I am a good writer.",
          "Jo>Sam: You are not a good writer.", "Sam: I am not a good writer.", "Sam: I am a hard worker.",
          "Riley>Sam: You are a hard worker."]


def words(lines, text="", rivals=""):
    out = _run_request({"lines": lines, "rivals": rivals}, playback=False)
    cells = [(n, c["attribute"]) for n, cs in out["final"].items() for c in cs]
    return marker.mark_words(cells, out["steps"], text, out["rivals"])


class Home(unittest.TestCase):
    def setUp(self):
        self.home = tempfile.TemporaryDirectory()
        self.env = mock.patch.dict(os.environ, {"APPDATA": self.home.name}, clear=False)
        self.env.start()

    def tearDown(self):
        self.env.stop()
        self.home.cleanup()


class WordMarker(unittest.TestCase):
    def test_the_let_go_anchor_is_marked_let_go(self):
        # "God Object, Man Subject": the Subject is named under an Object, so nothing of the speaker's own claims it
        out = words(["Ben: God Object, Man Subject."])
        self.assertEqual(out["marks"], {"Ben": {"man": "vanature"}})

    def test_coding_guide_worked_example(self):
        # the guide's own answers: Sam conceded "good writer", and Riley agreed Sam is a hard worker
        self.assertEqual(words(WORKED)["marks"], {"Sam": {"good writer": "vanature", "hard worker": "asis"}})

    def test_the_guide_questions(self):
        text = "Me: I am so thankful I finally got out.\nMe: I used to be afraid."
        lines = ["Me: I am thankful.", "Me: I am not afraid.", "Ana>Me: You are kind.",
                 "Me: I am strong.", "Bo>Me: You are not strong.", "Me: I am strong.", "Bo>Me: You are not strong.", "Me: I am strong.",
                 "Me: I am calm.", "Bo>Me: You are not calm.", "Me: I am tired."]
        got = words(lines, text)
        self.assertEqual(got["marks"]["Me"], {"thankful": "eclipse", "afraid": "eclipse", "kind": "asis",
                                              "strong": "unresolved", "calm": "eclipse", "tired": "asis"})
        self.assertIn("finally got out", got["reasons"]["Me"]["thankful"])
        self.assertNotIn("Me:", got["reasons"]["Me"]["thankful"])

    def test_the_attribute_is_not_its_own_loss(self):
        got = words(["Vessel: I am lost."], "I say I'm lost but I beg no pardon, up on the dice but low on the cards")
        self.assertEqual(got["marks"]["Vessel"]["lost"], "asis")
        got = words(["Vessel: I am lost."], "I am lost since I left home")
        self.assertEqual(got["marks"]["Vessel"]["lost"], "eclipse")  # a real loss beside it still counts

    def test_told_only_and_left(self):
        got = words(["Ana: I am here.", "Bo>Ana: You are not brave.", "Ana: I am kind.", "Bo>Ana: You are not kind."])
        self.assertEqual(got["marks"]["Ana"].get("brave"), "vanature")  # never claimed, only told they lack it
        self.assertNotIn("kind", got["marks"]["Ana"])  # Ana left with the outside word unanswered: no mark

    def test_displaced_only_with_rivals(self):
        lines = ["Ana: I am kind.", "Bo>Ana: You are not kind.", "Ana: I am not kind.", "Ana: I am calm."]
        self.assertEqual(words(lines, rivals="kind, calm")["marks"]["Ana"]["kind"], "displaced")
        self.assertEqual(words(lines)["marks"]["Ana"]["kind"], "vanature")

    def test_a_we_left_behind_marks_both(self):
        # To Whom It May Concern: "We used to be much stronger" is a loss the listener is part of too
        lines = ["Singer>Listener: We are no longer stronger.", "Singer>Listener: You are a ghoul.",
                 "Singer>Listener: We are your next-of-kin."]
        self.assertEqual(words(lines)["marks"], {
            "Singer": {"stronger": "eclipse", "next kin": "asis"},
            "Listener": {"stronger": "eclipse", "ghoul": "asis", "next kin": "asis"}})

    def test_works_on_its_own(self):
        import inspect
        src = inspect.getsource(marker)
        for outside in ("import net", "urllib", "http", "api."):  # nothing leaves the computer
            self.assertNotIn(outside, src)

    def test_never_reads_the_engine_ends(self):
        out = _run_request({"lines": WORKED}, playback=False)
        for cs in out["final"].values():
            for c in cs:
                c["end"], c["state"] = "eclipse", [0, 0, 0]
        for st in out["steps"]:
            st.pop("cells", None)
        cells = [(n, c["attribute"]) for n, cs in out["final"].items() for c in cs]
        self.assertEqual(marker.mark_words(cells, out["steps"])["marks"], words(WORKED)["marks"])


class Saved(Home):
    def test_auto_marks_kept_apart(self):
        pieces.save({"name": "Song", "lines": ["Me: I am kind."], "observed": {"Me": {"kind": "asis"}}})
        pieces.add_test("Song", {"Me": {"kind": "vanature"}})
        p = pieces.set_auto("Song", {"method": "words", "marks": {"Me": {"kind": "eclipse"}},
                                     "reasons": {"Me": {"kind": "a loss"}}, "lines": ["Me: I am kind."], "extra": {"in": 1}})[0]
        self.assertEqual(p["auto"]["marks"], {"Me": {"kind": "eclipse"}})
        self.assertEqual(p["observed"], {"Me": {"kind": "asis"}})  # your marks are untouched
        self.assertEqual(p["blind"][0]["marks"], {"Me": {"kind": "vanature"}})
        self.assertNotIn("extra", p["auto"])
        # saving from the page keeps them; marks of nothing are refused
        pieces.save({**p, "observed": {}})
        self.assertEqual(pieces.load()[0]["auto"]["reasons"]["Me"]["kind"], "a loss")
        with self.assertRaises(ValueError):
            pieces.set_auto("Song", {"marks": {"Me": {"kind": "great"}}})
        # the page starts without the marker's marks, so a save that sends none keeps the saved ones
        pieces.save({"name": "Song", "lines": ["Me: I am kind."]})
        self.assertEqual(pieces.load()[0]["auto"]["marks"], {"Me": {"kind": "eclipse"}})
        # an undo puts back what was there before, reasons and all
        before = pieces.load()[0]["auto"]
        pieces.set_auto("Song", {"method": "words", "marks": {"Me": {"kind": "asis"}}})
        self.assertEqual(pieces.set_auto("Song", before)[0]["auto"], before)
        self.assertNotIn("auto", pieces.set_auto("Song", None)[0])

    def test_each_start_is_base_mode(self):
        pieces.save({"name": "Song", "lines": ["Me: I am kind."], "observed": {"Me": {"kind": "asis"}}})
        pieces.save({"name": "Two", "lines": ["Me: I am calm."]})
        pieces.set_auto("Song", {"method": "words", "marks": {"Me": {"kind": "eclipse"}}})
        pieces.add_test("Song", {"Me": {"kind": "vanature"}})
        self.assertEqual(pieces.clear_auto(), 1)
        p = pieces.load()[0]
        self.assertNotIn("auto", p)
        self.assertEqual((p["observed"], len(p["blind"])), ({"Me": {"kind": "asis"}}, 1))  # your marks and tests stay
        self.assertEqual(pieces.clear_auto(), 0)

    def test_endpoint_is_guarded(self):
        server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        url = f"http://127.0.0.1:{server.server_address[1]}/marker/"
        try:
            def post(action, body, headers):
                req = urllib.request.Request(url + action, json.dumps(body).encode(), {"Content-Type": "application/json", **headers})
                return json.load(urllib.request.urlopen(req))
            with self.assertRaises(urllib.error.HTTPError) as e:
                post("mark", {"run": {"lines": WORKED}}, {})
            self.assertEqual(e.exception.code, 403)
            got = post("mark", {"run": {"lines": WORKED}, "text": ""}, {"X-Objectiva": "1"})
            self.assertEqual(got["method"], "words")
            self.assertEqual(got["marks"]["Sam"]["good writer"], "vanature")
            for gone in ("key", "status"):  # nothing outside the app: no keys, no other markers
                with self.assertRaises(urllib.error.HTTPError) as e:
                    post(gone, {"key": "sk-ant-zzz"}, {"X-Objectiva": "1"})
                self.assertEqual(e.exception.code, 400)
            with self.assertRaises(urllib.error.HTTPError) as e:
                post("mark", {"run": {"lines": []}}, {"X-Objectiva": "1"})
            self.assertEqual(e.exception.code, 400)
        finally:
            server.shutdown()
            server.server_close()


if __name__ == "__main__":
    unittest.main()
