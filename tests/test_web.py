"""The browser page: the same Bath as the command line, served from this computer only."""

import json
import threading
import unittest
import urllib.error
import urllib.request
from http.server import ThreadingHTTPServer

from objectiva.bath import Bath
from objectiva.web import Handler, parse_line, run_lines


class Lines(unittest.TestCase):
    def test_parse(self):
        self.assertEqual(parse_line("Ana: I am kind."), ("Ana", None, "I am kind."))
        self.assertEqual(parse_line(" Ben>Ana : You are not kind."), ("Ben", "Ana", "You are not kind."))
        self.assertEqual(parse_line("god"), ("GOD", None, ""))
        for bad in ("no colon here", ": no name", "Ana:"):
            with self.assertRaises(ValueError):
                parse_line(bad)

    def test_matches_the_bath_it_replays(self):
        lines = ["Ana: I am kind.", "Ben>Ana: You are not kind.", "", "Ana>Ben: We are kind.", "DEMON", "GOD"]
        out = run_lines(lines, gap=1.0, t_end=50.0)
        bath = Bath()
        bath.say("Ana", "I am kind.")
        bath.live(1); bath.say("Ben", "You are not kind.", "Ana")
        bath.live(1); bath.say("Ana", "We are kind.", "Ben")
        bath.live(1); bath.invoke_demon()
        bath.live(1); bath.invoke_god()
        bath.live(50)
        for n, sp in bath.speakers.items():
            self.assertEqual({c["attribute"]: tuple(c["state"]) for c in out["final"][n]},
                             {a: c.state for a, c in sp.cells.items()})
        self.assertEqual(len(out["steps"]), 5)
        self.assertEqual(out["steps"][1]["heard"], {"Ana": out["steps"][1]["heard"]["Ana"]})
        self.assertEqual(out["links"], {"kind": [["Ana", "Ben"]]})
        self.assertEqual(out["steps"][3]["force"], "DEMON")

    def test_limits(self):
        with self.assertRaises(ValueError):
            run_lines(["Ana: I am."] * 201)
        with self.assertRaises(ValueError):
            run_lines(["Ana: I am kind."], lam=-1)


class Server(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        cls.url = f"http://127.0.0.1:{cls.server.server_address[1]}"
        threading.Thread(target=cls.server.serve_forever, daemon=True).start()

    @classmethod
    def tearDownClass(cls):
        cls.server.shutdown()
        cls.server.server_close()

    def post(self, body):
        req = urllib.request.Request(self.url + "/run", json.dumps(body).encode(), {"Content-Type": "application/json"})
        return json.load(urllib.request.urlopen(req))

    def test_page_and_run(self):
        page = urllib.request.urlopen(self.url + "/").read().decode()
        self.assertIn("<title>The Objectiva</title>", page)
        out = self.post({"lines": ["Ana: I will be what I am."], "lam": 0.01, "gap": 1, "t_end": 400})
        self.assertEqual(out["final"]["Ana"][0]["end"], "asis")

    def test_bad_line_is_a_readable_error(self):
        with self.assertRaises(urllib.error.HTTPError) as e:
            self.post({"lines": ["no colon"]})
        self.assertEqual(e.exception.code, 400)
        self.assertIn("NAME: text", json.load(e.exception)["error"])


if __name__ == "__main__":
    unittest.main()
