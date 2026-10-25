"""The paper's numerical checks (Step 3, Section IV) at a small scale; `python -m objectiva paper --full` runs them in full."""

import unittest

from objectiva.paper import CHECKS, Scale, report

SMALL = Scale(main=40, threshold_sets=3, threshold_starts=6, survey=300, decay=3, finite=60, comparison=8,
              between=10, return_states=600, no_return_states=2000, kick_sets=5, boundary=4)


class PaperChecks(unittest.TestCase):
    def test_every_proved_claim_holds(self):
        for name, fn in CHECKS:
            with self.subTest(check=name):
                checks = fn(SMALL, 0, 1)
                failed = [c for c in checks if c.passed is False]
                self.assertFalse(failed, report(failed))


if __name__ == "__main__":
    unittest.main()
