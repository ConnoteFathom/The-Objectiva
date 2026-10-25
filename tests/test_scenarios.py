"""The ready-made scenarios end where their descriptions say they do."""

import unittest

from objectiva.scenarios import SCENARIOS
from objectiva.web import SHAPES, _run_request


class ReadyMade(unittest.TestCase):
    def test_each_scenario_ends_as_described(self):
        for s in SCENARIOS:
            with self.subTest(s["id"]):
                body = {k: s[k] for k in ("lines", "rivals", "force", "gap", "t_end", "params", "kappa", "rho") if k in s}
                out = _run_request(body)
                ends = {n: {c["attribute"]: c["end"] for c in cells} for n, cells in out["final"].items()}
                for name, want in s["expect"].items():
                    self.assertEqual(ends[name], want)

    def test_scenarios_are_well_formed(self):
        ids = [s["id"] for s in SCENARIOS]
        self.assertEqual(len(ids), len(set(ids)))
        for s in SCENARIOS:
            self.assertTrue(s["name"] and s["about"] and s["lines"] and s["expect"])
            if "force" in s:
                self.assertIn(s["force"]["shape"], SHAPES)
                self.assertEqual(set(s["force"]) - {"shape"}, set(SHAPES[s["force"]["shape"]]))

    def test_the_anchors_resolve_as_the_paper_says(self):
        anchors = next(s for s in SCENARIOS if s["id"] == "anchors")
        self.assertEqual(sorted(e for cell in anchors["expect"].values() for e in cell.values()),
                         ["asis", "eclipse", "vanature"])


if __name__ == "__main__":
    unittest.main()
