import json
import os
import tempfile
import threading
import unittest
import urllib.error
import urllib.request
from http.server import ThreadingHTTPServer
from pathlib import Path
from unittest import mock

from objectiva import phone, pieces, talks, web

TALK = {"name": "Talk with Engine", "setup": {"engine": "Engine", "you": "You", "opening": "I am kind.", "think": 40, "counts": True},
        "run": {"force": 0.01, "rivals": ""}, "lines": ["Engine: I am kind."],
        "turns": [{"by": "engine", "text": "I am kind.", "cells": []}, {"by": "you", "text": "Hello"}]}


class Talks(unittest.TestCase):
    def setUp(self):
        self.home = tempfile.TemporaryDirectory()
        self.env = mock.patch.dict(os.environ, {"APPDATA": self.home.name, "HOME": self.home.name, "USERPROFILE": self.home.name})
        self.env.start()

    def tearDown(self):
        self.env.stop()
        self.home.cleanup()

    def test_save_list_open(self):
        self.assertEqual(talks.folder(), Path(self.home.name) / "Documents" / "Objectiva talks")
        self.assertEqual(talks.listing(), [])
        out = talks.save(TALK)
        self.assertEqual(out["file"], "Talk with Engine.talk.json")
        self.assertTrue(Path(out["path"]).is_file())
        self.assertEqual(talks.save(TALK)["exists"], True)  # asks before replacing
        talks.save({**TALK, "turns": TALK["turns"][:1]}, replace=True)
        talks.save({**TALK, "name": "Second"})
        got = talks.listing()
        self.assertEqual({t["file"] for t in got}, {"Second.talk.json", "Talk with Engine.talk.json"})
        t = talks.load("Talk with Engine.talk.json")
        self.assertEqual(t["lines"], ["Engine: I am kind."])
        self.assertEqual(len(t["turns"]), 1)
        self.assertEqual(t["setup"]["engine"], "Engine")
        self.assertTrue(t["saved"])
        talks.delete("Second.talk.json")
        self.assertEqual([t["file"] for t in talks.listing()], ["Talk with Engine.talk.json"])
        with self.assertRaises(ValueError):
            talks.delete("Second.talk.json")  # already gone
        with self.assertRaises(ValueError):
            talks.delete("../pieces.json")

    def test_names_and_paths_are_safe(self):
        self.assertEqual(talks.file_name('a/b:c?  d.'), "a b c d.talk.json")
        with self.assertRaises(ValueError):
            talks.file_name(" ..// ")
        talks.save({**TALK, "name": "../../escape"})
        self.assertEqual([t["file"] for t in talks.listing()], ["escape.talk.json"])
        for bad in ("../x.talk.json", "sub/x.talk.json", "x.json", ""):
            with self.assertRaises(ValueError):
                talks.load(bad)
        with self.assertRaises(ValueError):
            talks.save({"name": "x", "lines": []})  # no setup: not a talk

    def test_folder_can_move(self):
        with self.assertRaises(ValueError):
            talks.set_folder("relative/place")
        there = Path(self.home.name) / "Elsewhere" / "Talks"
        talks.set_folder(str(there))
        self.assertEqual(talks.folder(), there)
        self.assertEqual(Path(talks.save(TALK)["path"]).parent, there)
        # a stray or broken file in the folder is left out of the list
        (there / "broken.talk.json").write_text("{", encoding="utf-8")
        self.assertEqual([t["file"] for t in talks.listing()], ["Talk with Engine.talk.json"])

    def test_talks_in_my_pieces_move_to_the_folder(self):
        old = {"setup": TALK["setup"], "turns": TALK["turns"]}
        pieces._write([{"name": "1", "kind": "lines", "lines": TALK["lines"], "force": 0.02, "rivals": "kind cold", "talk": old},
                       {"name": "Song", "kind": "song", "lines": ["Me: I am kind."]},
                       {"name": "Same", "lines": TALK["lines"], "talk": old},
                       {"name": "Other", "lines": TALK["lines"], "talk": {**old, "turns": old["turns"][:1]}}])
        talks.save({**TALK, "name": "Same"})
        talks.save({**TALK, "name": "Other"})
        self.assertEqual(talks.move_from_pieces(), 3)
        self.assertEqual([p["name"] for p in pieces.load()], ["Song"])  # every other piece stays
        self.assertEqual(sorted(t["file"] for t in talks.listing()),
                         ["1.talk.json", "Other (from My pieces).talk.json", "Other.talk.json", "Same.talk.json"])
        one = talks.load("1.talk.json")
        self.assertEqual((one["run"], one["lines"], one["turns"]), ({"force": 0.02, "rivals": "kind cold"}, TALK["lines"], TALK["turns"]))
        self.assertEqual(len(talks.load("Other (from My pieces).talk.json")["turns"]), 1)
        self.assertEqual(talks.move_from_pieces(), 0)

    def test_endpoints_laptop_and_phone(self):
        laptop = ThreadingHTTPServer(("127.0.0.1", 0), web.Handler)
        handset = ThreadingHTTPServer(("127.0.0.1", 0), web.PhoneHandler)
        for s in (laptop, handset):
            threading.Thread(target=s.serve_forever, daemon=True).start()

        def ask(server, action, body, headers):
            req = urllib.request.Request(f"http://127.0.0.1:{server.server_address[1]}/talks/{action}", json.dumps(body).encode(),
                                         {"Content-Type": "application/json", **headers})
            try:
                return 200, json.load(urllib.request.urlopen(req))
            except urllib.error.HTTPError as e:
                return e.code, e.read()
        try:
            self.assertEqual(ask(laptop, "save", {"talk": TALK}, {})[0], 403)
            code, out = ask(laptop, "save", {"talk": TALK}, {"X-Objectiva": "1"})
            self.assertEqual(code, 200)
            self.assertEqual([t["file"] for t in out["talks"]], ["Talk with Engine.talk.json"])
            code, out = ask(laptop, "open", {"file": "Talk with Engine.talk.json"}, {"X-Objectiva": "1"})
            self.assertEqual(out["talk"]["lines"], TALK["lines"])
            self.assertEqual(ask(laptop, "delete", {"file": "Talk with Engine.talk.json"}, {})[0], 403)
            there = str(Path(self.home.name) / "Moved")
            self.assertEqual(ask(laptop, "folder", {"path": there}, {"X-Objectiva": "1"})[1]["folder"], there)
            key = phone.pair(phone.code(), "Pixel")
            pk = {"X-Objectiva": "1", "Cookie": f"{phone.COOKIE}={key}"}
            self.assertEqual(ask(handset, "save", {"talk": {**TALK, "name": "From phone"}}, pk)[0], 200)
            code, out = ask(handset, "folder", {"path": str(Path(self.home.name) / "Phone")}, pk)
            self.assertEqual(code, 400)
            self.assertIn(b"laptop", out)
            self.assertEqual(talks.folder(), Path(there))
            self.assertEqual([t["file"] for t in talks.listing()], ["From phone.talk.json"])
            self.assertEqual(ask(handset, "delete", {"file": "From phone.talk.json"}, pk)[1]["talks"], [])
        finally:
            for s in (laptop, handset):
                s.shutdown()
                s.server_close()


if __name__ == "__main__":
    unittest.main()
