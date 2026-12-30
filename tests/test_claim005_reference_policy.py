"""Signed reference-only construction regressions. No model training."""
from fractions import Fraction as Q
from itertools import product
import random
import unittest

from experiments import claim005_reference_policy as r
from experiments import claim005_reference_policy_report as report
from experiments import claim005_feasibility as s
from experiments import claim005_measurement as m
from experiments import claim005_qualification as q
from experiments import claim005_trainer as t
from tests.test_claim005_measurement import anchor_archive


class ReferencePolicyTests(unittest.TestCase):
    def setUp(self):
        self.box = s.AffineBox(q.Interval(.099, .101), q.Interval(.899, .901))
        self.boxes = dict.fromkeys(("C", "E"), self.box)

    def test_complete_signed_rectangle(self):
        rng = random.Random(41)
        for _ in range(200):
            a, b = sorted([rng.random()*.2, rng.random()*.2])
            c, d = sorted([.7+rng.random()*.3, .7+rng.random()*.3])
            x, y = sorted([rng.random(), rng.random()])
            box = s.AffineBox(q.Interval(a, b), q.Interval(c, d))
            v = r.signed_score(q.Interval(x, y), box)
            for z, u, w in product((x, (x+y)/2, y), (a, (a+b)/2, b), (c, (c+d)/2, d)):
                truth = (Q(z)-Q(u))/(Q(w)-Q(u))
                self.assertLessEqual(Q(v.lo), truth)
                self.assertGreaterEqual(Q(v.hi), truth)

    def test_boundary_signed_but_force_stays_strict(self):
        for raw, level in ((.1, 0.), (.9, 1.)):
            v = r.signed_score(q.Interval(raw, raw), self.box)
            self.assertLess(v.lo, level)
            self.assertGreater(v.hi, level)
            self.assertLessEqual(r.max_abs(r.difference(v, q.Interval(level, level))), r.MARGIN)
            with self.assertRaises(ValueError):
                self.box.normalized(q.Interval(raw, raw))
        for raw, level in ((.04, 0.), (.96, 1.)):
            v = r.signed_score(q.Interval(raw, raw), self.box)
            self.assertGreater(r.max_abs(r.difference(v, q.Interval(level, level))), r.MARGIN)
        self.assertEqual(m.bank_bounds(report.records()[0]["logits"], self.boxes,
                                       floor=.05)["status"], "INCONCLUSIVE")

    def test_complete_reference_and_all_failures(self):
        data = report.records()
        block = r.block_reference(iter(data), self.boxes)
        self.assertEqual(len(block["rows"]), len(r.CELLS)*8)
        self.assertFalse(block["failures"])
        block["shortcut"] = r.shortcut_reference(report.shortcuts())
        self.assertFalse(block["shortcut"]["failures"])
        self.assertEqual(r._summarize({"one": block})["fixture_gate"], "NOT_ESTABLISHED")
        self.assertEqual(r._summarize({str(i): block for i in range(128)})["fixture_gate"], "PASS")
        bad = report.records()
        idx = next(i for i, row in enumerate(bad) if row["cell"][1] == 0.)
        bad[idx]["logits"]["reference"]["C"] = report.logits("C", .04)
        row = bad[idx]["logits"]["bank1"]["E"]
        row[next(k for k in row if k not in ("yes", "no"))] = 50.
        result = r.block_reference(bad, self.boxes)
        self.assertEqual(len(result["rows"]), len(r.CELLS)*8)
        kinds = {x[-1] for x in result["failures"]}
        self.assertTrue({"reference_accuracy", "mass"} <= kinds)
        result = r.block_reference(data, None)
        self.assertEqual(len(result["failures"]), len(r.CELLS)*8)
        self.assertTrue(all(x["signed_score"] is None for x in result["rows"]))
        for invalid in (data[:-1], data+[data[0]]):
            with self.assertRaises(ValueError):
                r.block_reference(invalid, self.boxes)

    def test_shortcut_mass_and_inventory(self):
        data = report.shortcuts()
        row = data[0]["logits"]
        row[next(k for k, v in row.items() if v == -30.)] = 50.
        self.assertTrue(r.shortcut_reference(data)["failures"])
        with self.assertRaises(ValueError):
            r.shortcut_reference(data[:-1])

    def test_bernstein_fit_roster_and_uncertain_endpoints(self):
        for tiny in (Q(0), Q(1, 2**2000), Q(2)):
            upper = r._sqrt_upper(tiny)
            self.assertGreaterEqual(upper**2, tiny)
            if upper:
                self.assertLess((upper-Q(1,m.DEN))**2, tiny)
        rows = [(f"ruler_fit:{i}", tuple(q.Interval(v-.001, v+.001)
                 for v in (.1, .9, .1, .9))) for i in range(1024)]
        roster = [b for b, _ in rows]
        eb = r.bernstein_ruler_candidate(rows, roster, .01)
        h = m.ruler_boxes(rows, roster, .01)
        self.assertFalse(eb["adopted"])
        self.assertIsNotNone(eb["boxes"])
        self.assertLess(eb["radii"][0][0], h["radius"])
        self.assertLess(eb["intervals"][0].lo, .099)
        self.assertGreater(eb["intervals"][0].hi, .101)
        for invalid in (rows[:-1], rows+[rows[0]]):
            with self.assertRaises(ValueError):
                r.bernstein_ruler_candidate(invalid, roster, .01)

    def test_archive_wrapper_refuses_missing_cohort_and_keeps_failures(self):
        manifest = t.plan({stage: 1 for stage in t.STAGES})
        fit = anchor_archive(manifest, "ruler_fit")
        verify = anchor_archive(manifest, "instrument_verify")
        result = r.archive_reference([verify], [fit], manifest, .01)
        self.assertEqual(result["status"], "INCONCLUSIVE")
        self.assertEqual(result["fixture_gate"], "NOT_ESTABLISHED")
        self.assertFalse(result["coverage_registered"])
        self.assertEqual(result["sha256"], q.digest({k: v for k, v in result.items() if k != "sha256"}))
        block = next(iter(result["blocks"].values()))
        self.assertEqual(len(block["rows"]), len(r.CELLS)*8)
        with self.assertRaises(ValueError):
            r.archive_reference([], [fit], manifest, .01)
