"""Sweeps find where a cell's end changes as one setting moves."""

import unittest

from objectiva.scenarios import SCENARIOS
from objectiva.sweep import grid, sweep, with_value
from objectiva.web import _run_request, _sweep_request


def scenario(sid):
    s = next(x for x in SCENARIOS if x["id"] == sid)
    return {k: s[k] for k in ("lines", "rivals", "force", "gap", "t_end", "params", "kappa", "rho") if k in s}


class Sweep(unittest.TestCase):
    def test_with_value(self):
        body = {"lines": ["Ana: I am kind."], "force": {"shape": "ramp", "start": 0, "end": 1, "t0": 0, "t1": 1}}
        self.assertEqual(with_value(body, "lam", 0.3)["force"], 0.3)
        self.assertEqual(with_value(body, "beta", 27)["params"], [5, 27, 1, 7, 1])
        self.assertEqual(with_value(body, "rho", 0.01)["rho"], 0.01)
        self.assertEqual(body["force"]["shape"], "ramp")  # the request itself is left alone

    def test_grid(self):
        self.assertEqual(grid(0, 1, 3, False), [0, 0.5, 1])
        g = grid(0.01, 1, 3, True)
        self.assertAlmostEqual(g[1], 0.1)

    def test_the_eclipse_lets_go_near_lam_0_03(self):
        # "You are what I say to be" holds as an eclipse only under a weak force (lam below about 0.03)
        out = sweep(lambda b: _run_request(b, playback=False), scenario("anchors"), "lam", 0.001, 2, 21, log=True)
        dee = next(c for c in out["cells"] if c["speaker"] == "Dee")
        self.assertEqual(dee["ends"][0], "eclipse")
        self.assertEqual(dee["ends"][-1], "asis")
        flips = [f for f in out["flips"] if f["speaker"] == "Dee"]
        self.assertEqual(len(flips), 1)
        f = flips[0]
        self.assertEqual((f["from"], f["to"]), ("eclipse", "asis"))
        self.assertTrue(0.02 < f["at"] < 0.04)
        self.assertLess(f["between"][1] / f["between"][0], 1.02)  # narrowed well inside one grid step
        # the other two anchors do not move
        ends = {(c["speaker"], c["attribute"]): set(c["ends"]) for c in out["cells"]}
        self.assertEqual(ends[("Ana", "self")], {"asis"})
        self.assertEqual(ends[("Ben", "man")], {"vanature"})

    def test_each_value_matches_a_single_run(self):
        body = scenario("rehearsal")
        out = sweep(lambda b: _run_request(b, playback=False), body, "rho", 0, 0.1, 5)
        for v, end in zip(out["values"], out["cells"][0]["ends"]):
            one = _run_request(dict(body, rho=v))
            self.assertEqual(one["final"]["Ana"][0]["end"], end)

    def test_bad_sweeps_are_readable_errors(self):
        body = scenario("anchors")
        run = lambda b: _run_request(b, playback=False)
        for args in [("zeta", 0, 1), ("lam", 1, 0.5), ("lam", 0, 1, 21, True), ("beta", 0, 1), ("rho", -1, 1), ("lam", 0, 1, 2)]:
            with self.assertRaises(ValueError):
                sweep(run, body, *args)
        with self.assertRaises(ValueError):
            _sweep_request({"vary": "lam", "from": 0, "to": 1})
        with self.assertRaises(ValueError):
            _sweep_request({"run": {"lines": ["no colon"]}, "vary": "lam", "from": 0, "to": 1})


if __name__ == "__main__":
    unittest.main()
