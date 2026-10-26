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
        finally:
            server.shutdown()
            server.server_close()


if __name__ == "__main__":
    unittest.main()
