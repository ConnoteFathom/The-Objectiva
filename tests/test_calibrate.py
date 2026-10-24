"""The fitter recovers known constants from readings the model itself generated."""

import os
import tempfile
import unittest

from objectiva.calibrate import fit, load_runs, synthetic_runs
from objectiva.dynamics import Params, lambda_c


class Recovery(unittest.TestCase):
    def test_recovers_constants_and_threshold(self):
        true, A0 = Params(3.0, 1.0, 1.0, 4.0, 1.5), 0.3
        lc = lambda_c(true)
        times = [i * 0.5 for i in range(41)]
        runs = synthetic_runs(true, A0, (0.4, 0.6), [0.3 * lc, 0.6 * lc, 1.2 * lc, 2 * lc], times, noise=0.01)
        f = fit(runs, max_dt=0.1)
        for got, want in ((f.params.alpha, 3.0), (f.params.gamma, 1.0), (f.params.delta, 4.0), (f.params.eta, 1.5)):
            self.assertLess(abs(got - want) / want, 0.1)
        self.assertLess(abs(f.lambda_c - lc) / lc, 0.05)

    def test_recovers_beta_when_lam_is_in_other_units(self):
        true, A0 = Params(3.0, 1.0, 1.0, 4.0, 1.5), 0.3
        lc = lambda_c(true)
        times = [i * 0.5 for i in range(41)]
        runs = synthetic_runs(true, A0, (0.4, 0.6), [0.3 * lc, 0.6 * lc, 1.2 * lc, 2 * lc], times, noise=0.01)
        for r in runs:
            r.lam *= 0.2  # the experiment reports lam in units 5 times larger than the model's
        f = fit(runs, max_dt=0.1, fit_beta=True)
        self.assertLess(abs(f.params.beta - 5.0) / 5.0, 0.1)


class Loading(unittest.TestCase):
    def test_contradiction_rows_are_skipped(self):
        rows = "arm,lam,t,C,E\nwithdraw,0.5,0,0.4,0.6\nwithdraw,0.5,1,0.5,0.4\ncontradict,0,0,0.4,0.6\n"
        with tempfile.NamedTemporaryFile("w", suffix=".csv", delete=False) as fh:
            fh.write(rows)
        try:
            runs = load_runs(fh.name)
        finally:
            os.unlink(fh.name)
        self.assertEqual([(r.lam, len(r.t)) for r in runs], [(0.5, 2)])


if __name__ == "__main__":
    unittest.main()
