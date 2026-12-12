"""Observed against predicted: the agreement score and Cohen's kappa."""

import unittest

from objectiva.observe import agreement, clean, cohen_kappa
from objectiva.scenarios import SCENARIOS
from objectiva.sweep import sweep
from objectiva.web import _run_request


class Score(unittest.TestCase):
    def test_kappa(self):
        self.assertEqual(cohen_kappa([("asis", "asis"), ("eclipse", "eclipse")]), 1.0)
        # a textbook case: 20 pairs, 70% raw agreement, 50% expected by chance -> 0.4
        pairs = [("a", "a")] * 7 + [("b", "b")] * 7 + [("a", "b")] * 3 + [("b", "a")] * 3
        self.assertAlmostEqual(cohen_kappa(pairs), 0.4)
        self.assertIsNone(cohen_kappa([("asis", "asis")]))  # one label only: chance already agrees fully
        self.assertIsNone(cohen_kappa([]))

    def test_clean(self):
        self.assertEqual(clean({"Ana": {"kind": " Asis ", "calm": ""}, "Ben": {}}), {"Ana": {"kind": "asis"}})
        self.assertEqual(clean(None), {})
        for bad in ({"Ana": {"kind": "happy"}}, {"Ana": "asis"}, ["Ana"]):
            with self.assertRaises(ValueError):
                clean(bad)

    def test_agreement_counts_a_cell_the_engine_never_made_as_a_miss(self):
        final = {"Ana": [{"attribute": "kind", "end": "asis"}], "Ben": [{"attribute": "kind", "end": "eclipse"}]}
        out = agreement(final, {"Ana": {"kind": "asis"}, "Ben": {"kind": "asis"}, "Cy": {"kind": "vanature"}})
        self.assertEqual((out["n"], out["matched"]), (3, 1))
        self.assertAlmostEqual(out["rate"], 1 / 3)
        self.assertEqual(out["confusion"], {"asis": {"asis": 1, "eclipse": 1}, "vanature": {"none": 1}})
        self.assertIsNone(next(r for r in out["rows"] if r["speaker"] == "Cy")["predicted"])

    def test_every_scenario_agrees_with_its_own_expectation(self):
        for s in SCENARIOS:
            body = {k: s[k] for k in ("lines", "rivals", "force", "gap", "t_end", "params", "kappa", "rho") if k in s}
            out = _run_request(dict(body, observed=s["expect"]), playback=False)
            self.assertEqual(out["agreement"]["rate"], 1.0, s["id"])

    def test_a_sweep_finds_the_force_that_fits_the_observations(self):
        # observed: Dee came out of the eclipse; the engine agrees only once lam is past about 0.028
        body = {"lines": ["Cy>Dee: You are what I say to be."], "observed": {"Dee": {"self": "asis"}}}
        out = sweep(lambda b: _run_request(b, playback=False), body, "lam", 0.001, 2, 11, log=True)
        self.assertEqual(out["observed"], 1)
        self.assertEqual(out["best"]["rate"], 1.0)
        self.assertGreater(min(out["best"]["values"]), 0.028)
        self.assertEqual(out["agreement"][0], 0.0)
        self.assertNotIn("agreement", sweep(lambda b: _run_request(b, playback=False), {"lines": body["lines"]}, "lam", 0.001, 2, 3, log=True))


if __name__ == "__main__":
    unittest.main()
