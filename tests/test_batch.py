"""Batch runs: a spreadsheet of conversations, run and scored together."""

import json
import os
import subprocess
import sys
import tempfile
import unittest

from objectiva.batch import TEMPLATE, cells_csv, parse_csv, run_batch
from objectiva.scenarios import SCENARIOS
from objectiva.web import _batch_request, _run_request

RUN = lambda b: _run_request(b, playback=False)


class Reading(unittest.TestCase):
    def test_template(self):
        convs = parse_csv(TEMPLATE)
        self.assertEqual([c["id"] for c in convs], ["c1", "c2", "c3"])
        self.assertEqual(convs[0]["lines"], ["Ana: I am kind.", "Ben>Ana: You are not kind."])
        self.assertEqual(convs[1]["force"], "0.3")
        self.assertEqual(convs[2]["rivals"], "kind, calm")
        self.assertEqual(convs[2]["observed"], {"Ana": {"calm": "asis", "kind": "vanature"}})

    def test_headers_delimiters_and_carry_on(self):
        text = "﻿ID;Text;Who;Word;Outcome\nx;Ana: I am kind.;;;\n;Ben>Ana: You are not kind.;;;\n;;Ana;kind;Eclipse\n"
        (c,) = parse_csv(text)
        self.assertEqual((c["id"], len(c["lines"]), c["observed"]), ("x", 2, {"Ana": {"kind": "eclipse"}}))

    def test_problems_stay_with_their_conversation(self):
        (c,) = parse_csv("conversation,line,speaker,attribute,observed\nc,Ana: I am kind.,,,\nc,,Ana,kind,happy\nc,,,kind,asis\n")
        self.assertEqual(len(c["problems"]), 2)
        self.assertEqual(c["observed"], {})

    def test_bad_sheets(self):
        for text in ("", "a,b\n1,2\n", "conversation,line\n", "conversation,line\n,Ana: I am.\n"):
            with self.assertRaises(ValueError):
                parse_csv(text)


class Running(unittest.TestCase):
    def test_scores_match_single_runs(self):
        out = run_batch(RUN, {}, parse_csv(TEMPLATE))
        for conv in parse_csv(TEMPLATE):
            body = {"lines": conv["lines"], "force": conv.get("force", 0.01), "rivals": conv.get("rivals", "")}
            one = RUN(body)
            ends = {(n, c["attribute"]): c["end"] for n, cs in one["final"].items() for c in cs}
            for cell in (c for c in out["cells"] if c["conversation"] == conv["id"]):
                self.assertEqual(cell["end"], ends[(cell["speaker"], cell["attribute"])])
        p = out["pooled"]
        self.assertEqual(p["n"], 4)
        self.assertEqual(p["matched"], sum(c["matched"] for c in out["conversations"]))
        self.assertIn("conversation,speaker,attribute", cells_csv(out))

    def test_every_scenario_as_a_batch_agrees_with_its_expectation(self):
        convs = [{"id": s["id"], "lines": s["lines"], "observed": s["expect"], "force": s.get("force"), "rivals": s.get("rivals"),
                  "settings": {k: s[k] for k in ("gap", "t_end", "params", "kappa", "rho") if k in s}} for s in SCENARIOS]
        out = _batch_request({"run": {}, "conversations": convs})
        self.assertEqual(out["pooled"]["rate"], 1.0)
        self.assertEqual(out["pooled"]["kappa"], 1.0)
        self.assertEqual(len(out["inputs"]), len(SCENARIOS))

    def test_a_broken_conversation_does_not_stop_the_rest(self):
        text = "conversation,line,speaker,attribute,observed\na,no colon here,,,\nb,Ana: I am kind.,,,\nb,,Ana,kind,asis\nb,,Cy,kind,asis\n"
        out = _batch_request({"run": {}, "csv": text})
        a, b = out["conversations"]
        self.assertTrue(a["problems"])
        self.assertEqual((b["observed"], b["matched"]), (2, 1))  # Cy never spoke: a miss
        self.assertEqual(out["pooled"]["confusion"], {"asis": {"asis": 1, "none": 1}})


class CommandLine(unittest.TestCase):
    def test_batch_command(self):
        with tempfile.TemporaryDirectory() as d:
            sheet, cells = os.path.join(d, "t.csv"), os.path.join(d, "cells.csv")
            env = dict(os.environ, PYTHONPATH=os.getcwd())
            subprocess.run([sys.executable, "-m", "objectiva", "batch", sheet, "--template"], check=True, env=env, capture_output=True)
            out = subprocess.run([sys.executable, "-m", "objectiva", "batch", sheet, "--out", cells],
                                 check=True, env=env, capture_output=True, text=True).stdout
            self.assertIn("all observed cells: 2 of 4 match", out)
            with open(cells) as fh:
                self.assertEqual(len(fh.read().strip().splitlines()), 5)


if __name__ == "__main__":
    unittest.main()
