import json
import os
import tempfile
import threading
import unittest
import urllib.error
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from unittest import mock

from objectiva import marker, net, pieces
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
        for var in ("OBJECTIVA_ANTHROPIC_KEY", "ANTHROPIC_API_KEY"):
            os.environ.pop(var, None)

    def tearDown(self):
        self.env.stop()
        self.home.cleanup()


class WordMarker(unittest.TestCase):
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

    def test_told_only_and_left(self):
        got = words(["Ana: I am here.", "Bo>Ana: You are not brave.", "Ana: I am kind.", "Bo>Ana: You are not kind."])
        self.assertEqual(got["marks"]["Ana"].get("brave"), "vanature")  # never claimed, only told they lack it
        self.assertNotIn("kind", got["marks"]["Ana"])  # Ana left with the outside word unanswered: no mark

    def test_displaced_only_with_rivals(self):
        lines = ["Ana: I am kind.", "Bo>Ana: You are not kind.", "Ana: I am not kind.", "Ana: I am calm."]
        self.assertEqual(words(lines, rivals="kind, calm")["marks"]["Ana"]["kind"], "displaced")
        self.assertEqual(words(lines)["marks"]["Ana"]["kind"], "vanature")

    def test_never_reads_the_engine_ends(self):
        out = _run_request({"lines": WORKED}, playback=False)
        for cs in out["final"].values():
            for c in cs:
                c["end"], c["state"] = "eclipse", [0, 0, 0]
        for st in out["steps"]:
            st.pop("cells", None)
        cells = [(n, c["attribute"]) for n, cs in out["final"].items() for c in cs]
        self.assertEqual(marker.mark_words(cells, out["steps"])["marks"], words(WORKED)["marks"])


class ClaudeMarker(Home):
    def reply(self, cells, model="claude-opus-5-5", stop="end_turn"):
        return json.dumps({"model": model, "stop_reason": stop, "usage": {"input_tokens": 900, "output_tokens": 120},
                           "content": [{"type": "thinking", "thinking": ""}, {"type": "text", "text": json.dumps({"cells": cells})}]}).encode()

    def test_request_and_answer(self):
        sent = {}

        def post(url, headers, secret, timeout, data):
            sent.update(url=url, headers=headers, secret=secret, body=json.loads(data))
            return self.reply([{"number": 1, "end": "vanature", "reason": "Sam conceded."},
                               {"number": 2, "end": "skip", "reason": "Cannot tell."}, {"number": 9, "end": "asis", "reason": "?"}])

        cells = [("Sam", "good writer"), ("Sam", "hard worker")]
        got = marker.ask_claude(cells, "Sam: I'm a decent writer", "chat", WORKED, key="sk-ant-test", post=post)
        self.assertEqual(got["marks"], {"Sam": {"good writer": "vanature"}})
        self.assertEqual(got["reasons"]["Sam"]["good writer"], "Sam conceded.")
        self.assertEqual(got["method"], "claude")
        self.assertEqual(got["cost"], 0.006)  # 900 tokens in at $4 and 120 out at $20 a million
        self.assertEqual(sent["url"], marker.API)
        self.assertEqual(sent["secret"], {"x-api-key": "sk-ant-test"})  # the key only ever goes as a secret header
        b = sent["body"]
        self.assertEqual(b["model"], "claude-opus-5-5")
        self.assertEqual(b["output_config"]["format"]["type"], "json_schema")
        self.assertEqual(b["fallbacks"], "default")
        self.assertIn("server-side-fallback-2026-07-01", sent["headers"]["anthropic-beta"])
        self.assertNotIn("thinking", b)
        text = b["messages"][0]["content"]
        self.assertIn("1. Sam: good writer", text)
        self.assertIn("I'm a decent writer", text)
        for end in ("unresolved", "predict"):  # nothing of the engine's answer goes in
            self.assertNotIn(end, text)
        self.assertIn("defines itself by what it is not", b["system"])

    def test_errors(self):
        def refuse(code, body=b""):
            def post(*a):
                raise net.Refused(code, body)
            return post
        cells = [("A", "kind")]
        with self.assertRaises(marker.NeedsKey):
            marker.ask_claude(cells, "A: I am kind", key=None, post=refuse(401))
        with self.assertRaises(marker.NeedsKey):
            marker.ask_claude(cells, "A: I am kind", key="sk-ant-x", post=refuse(401))
        with self.assertRaisesRegex(ValueError, "no credit"):
            marker.ask_claude(cells, "A: I am kind", key="sk-ant-x",
                              post=refuse(400, b'{"error": {"message": "Your credit balance is too low"}}'))
        with self.assertRaisesRegex(ValueError, "declined"):
            marker.ask_claude(cells, "A: I am kind", key="sk-ant-x", post=lambda *a: self.reply([], stop="refusal"))

    def test_key_and_auto_choice(self):
        self.assertFalse(marker.status()["key"])
        with self.assertRaises(ValueError):
            marker.save_key("github_pat_123")
        out = _run_request({"lines": WORKED}, playback=False)
        cells = [(n, c["attribute"]) for n, cs in out["final"].items() for c in cs]
        self.assertEqual(marker.mark(cells, out["steps"], post=None)["method"], "words")
        marker.save_key("  sk-ant-abc  ")
        self.assertEqual(marker.read_key(), "sk-ant-abc")
        got = marker.mark(cells, out["steps"], post=lambda *a: self.reply([{"number": 1, "end": "asis", "reason": "r"}]))
        self.assertEqual(got["method"], "claude")
        self.assertEqual(marker.mark(cells, out["steps"], use="words", post=None)["method"], "words")
        marker.forget_key()
        self.assertFalse(marker.status()["key"])


class Saved(Home):
    def test_auto_marks_kept_apart(self):
        pieces.save({"name": "Song", "lines": ["Me: I am kind."], "observed": {"Me": {"kind": "asis"}}})
        pieces.add_test("Song", {"Me": {"kind": "vanature"}})
        p = pieces.set_auto("Song", {"method": "claude", "model": "claude-opus-5-5", "marks": {"Me": {"kind": "eclipse"}},
                                     "reasons": {"Me": {"kind": "a loss"}}, "lines": ["Me: I am kind."], "tokens": {"in": 1}})[0]
        self.assertEqual(p["auto"]["marks"], {"Me": {"kind": "eclipse"}})
        self.assertEqual(p["observed"], {"Me": {"kind": "asis"}})  # your marks are untouched
        self.assertEqual(p["blind"][0]["marks"], {"Me": {"kind": "vanature"}})
        self.assertNotIn("tokens", p["auto"])
        # saving from the page keeps them; marks of nothing are refused
        pieces.save({**p, "observed": {}})
        self.assertEqual(pieces.load()[0]["auto"]["reasons"]["Me"]["kind"], "a loss")
        with self.assertRaises(ValueError):
            pieces.set_auto("Song", {"marks": {"Me": {"kind": "great"}}})
        self.assertNotIn("auto", pieces.set_auto("Song", None)[0])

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
            self.assertTrue(post("key", {"key": "sk-ant-zzz"}, {"X-Objectiva": "1"})["key"])
            self.assertFalse(post("forget", {}, {"X-Objectiva": "1"})["key"])
            with self.assertRaises(urllib.error.HTTPError) as e:
                post("mark", {"run": {"lines": []}}, {"X-Objectiva": "1"})
            self.assertEqual(e.exception.code, 400)
        finally:
            server.shutdown()
            server.server_close()


class Post(unittest.TestCase):
    def test_net_posts_and_keeps_error_bodies(self):
        seen = {}

        class Echo(BaseHTTPRequestHandler):
            def do_POST(self):
                seen["body"] = self.rfile.read(int(self.headers["Content-Length"]))
                seen["key"] = self.headers.get("x-api-key")
                code = 400 if b"bad" in seen["body"] else 200
                self.send_response(code)
                self.end_headers()
                self.wfile.write(b'{"error": {"message": "nope"}}' if code == 400 else b"ok")

            def log_message(self, *a):
                pass

        server = ThreadingHTTPServer(("127.0.0.1", 0), Echo)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        url = f"http://127.0.0.1:{server.server_address[1]}/"
        try:
            self.assertEqual(net.get(url, {}, {"x-api-key": "k"}, 10, b'{"a": 1}'), b"ok")
            self.assertEqual((seen["body"], seen["key"]), (b'{"a": 1}', "k"))
            with self.assertRaises(net.Refused) as e:
                net.get(url, {}, None, 10, b"bad")
            self.assertIn(b"nope", e.exception.body)
            if net.shutil.which("curl"):
                with mock.patch.dict(os.environ, {"NO_PROXY": "127.0.0.1", "no_proxy": "127.0.0.1"}):
                    self.assertEqual(net.curl(url, {}, {"x-api-key": "c"}, b"via curl"), b"ok")
                self.assertEqual((seen["body"], seen["key"]), (b"via curl", "c"))
        finally:
            server.shutdown()
            server.server_close()


if __name__ == "__main__":
    unittest.main()
