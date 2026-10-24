"""Step 3: the coupled system, Theorems 2-4 and the paper's worked examples."""

import math
import random
import unittest

from objectiva.certify import certify
from objectiva.dynamics import (
    Params, classify, contradiction_entropy, equilibria, in_no_return, in_return_r1, in_return_r2,
    jacobian, eigenvalues3, lambda_c, rhs, simulate, t_eps_a_priori,
)


def random_params(rng):
    return Params(rng.uniform(0.5, 4), rng.uniform(0.5, 2), rng.uniform(0.1, 3),
                  rng.uniform(0.5, 5), rng.uniform(0.5, 2))


def random_state(rng):
    return (rng.uniform(0.01, 1), rng.uniform(0.05, 1), rng.uniform(0, 1))


class Threshold(unittest.TestCase):
    def test_lambda_c_branches(self):
        self.assertAlmostEqual(lambda_c(Params(3, 1, 1, 4, 1)), 4 * 3 / 16)
        self.assertAlmostEqual(lambda_c(Params(1, 1, 3, 4, 1)), 1.0)

    def test_asis_eigenvalues(self):
        p, lam = Params(2, 1.5, 1, 3, 0.7), 0.4
        eigs = eigenvalues3(jacobian(p, (1 - 1e-9, 0.0, 1.0), lam))
        for got, want in zip(eigs, sorted([-p.alpha, -p.beta * lam, -p.eta])):
            self.assertAlmostEqual(got.real, want, places=5)

    def test_above_threshold_reaches_asis(self):
        rng = random.Random(1)
        for _ in range(25):
            p = random_params(rng)
            lam = lambda_c(p) * rng.uniform(1.05, 3)
            tr = simulate(p, random_state(rng), lam, 600)
            self.assertEqual(classify(tr.final), "asis")

    def test_invariance_of_cube(self):
        rng = random.Random(2)
        for _ in range(15):
            p = random_params(rng)
            tr = simulate(p, random_state(rng), lambda_c(p) * rng.uniform(0.05, 2), 100)
            for s in tr.states:
                self.assertTrue(all(-1e-12 <= x <= 1 + 1e-12 for x in s))


class WorkedExamples(unittest.TestCase):
    """Numbers quoted in Step 3, Sections III-IV."""

    def setUp(self):
        self.p = Params(3, 1, 1, 4, 1)
        self.s0 = (0.315, 0.4, 0.0)

    def test_exact_trajectory_ends_in_vanature(self):
        C, E, A = simulate(self.p, self.s0, 0.3, 400).final
        self.assertLess(C, 1e-8)
        self.assertAlmostEqual(E, 0.918, places=3)
        self.assertAlmostEqual(A, 0.082, places=3)

    def test_plain_euler_is_fooled(self):
        s, dt = self.s0, 0.25
        for k in range(1, 1000):
            s = tuple(min(1, max(0, x + dt * y)) for x, y in zip(s, rhs(self.p, s, 0.3)))
            if abs(s[0] - 1) < 1e-3 and s[1] < 1e-3 and abs(s[2] - 1) < 1e-3:
                break
        self.assertEqual(k, 158)

    def test_algorithm_1_verdicts(self):
        self.assertEqual(certify(self.p, self.s0, 0.3, h=0.003).status, "Vanature")
        self.assertEqual(certify(self.p, self.s0, 0.3, h=0.001).status, "Vanature")
        self.assertEqual(certify(self.p, self.s0, 0.3, h=0.01, n_max=20_000).status, "Undecided")

    def test_persistent_eclipse(self):
        eqs = [e for e in equilibria(Params(4, 1, 0.64, 2, 1), 0.0024) if e.kind == "eclipse" and e.stable]
        self.assertEqual(len(eqs), 1)
        C, E, A = eqs[0].state
        self.assertEqual((round(C, 3), round(E, 3), round(A, 3)), (0.804, 0.994, 0.810))
        self.assertEqual([round(z.real, 2) for z in eqs[0].eigenvalues], [-2.93, -0.71, -0.34])


class Regions(unittest.TestCase):
    def test_return_and_no_return_are_honest(self):
        rng = random.Random(3)
        checked = 0
        for _ in range(3000):
            p = random_params(rng)
            lam = lambda_c(p) * rng.uniform(0.02, 1.5)
            s = (rng.uniform(0.01, 1), rng.uniform(0, 1), rng.uniform(0, 1))
            if in_return_r1(p, s, lam) or in_return_r2(p, s, lam):
                self.assertEqual(classify(simulate(p, s, lam, 800).final, tol=1e-3), "asis")
                checked += 1
            elif in_no_return(p, s, lam):
                self.assertLess(simulate(p, s, lam, 800).final[0], 1e-3)
                checked += 1
            if checked >= 40:
                break
        self.assertGreater(checked, 10)


class Entropy(unittest.TestCase):
    def test_bounds(self):
        self.assertAlmostEqual(contradiction_entropy((0.5, 0.5, 0.3)), 1.0)
        self.assertEqual(contradiction_entropy((1.0, 0.0, 1.0)), 0.0)
        with self.assertRaises(ValueError):
            contradiction_entropy((0.0, 0.0, 1.0))


class DecayRate(unittest.TestCase):
    def test_late_time_rate_of_e(self):
        p, lam = Params(2, 1, 1, 1, 1), 0.9
        tr = simulate(p, (0.6, 0.5, 0.5), lam, 60)
        late = [(t, s) for t, s in zip(tr.t, tr.states) if t > 30]
        (t1, s1), (t2, s2) = late[0], late[-1]
        rate = -(math.log(s2[1]) - math.log(s1[1])) / (t2 - t1)
        self.assertAlmostEqual(rate, p.beta * lam, places=4)

    def test_a_priori_bound(self):
        p, lam, s0, eps = Params(2, 1, 1, 1, 1), 1.5, (0.6, 0.5, 0.7), 1e-3
        bound = t_eps_a_priori(p, lam, s0[1], s0[2], eps)
        tr = simulate(p, s0, lam, 50)
        t_eps = next(t for t, s in zip(tr.t, tr.states) if s[1] < eps)
        self.assertLessEqual(t_eps, bound)


class Soundness(unittest.TestCase):
    def test_certified_verdicts_match_exact_flow(self):
        rng = random.Random(4)
        for _ in range(12):
            p = random_params(rng)
            lam = lambda_c(p) * rng.uniform(0.05, 0.95)
            s0 = random_state(rng)
            cert = certify(p, s0, lam, h=0.002, n_max=50_000)
            end = classify(simulate(p, s0, lam, 2000).final, tol=1e-3)
            if cert.status == "Asis":
                self.assertEqual(end, "asis")
            elif cert.status == "Vanature":
                self.assertEqual(end, "vanature")


if __name__ == "__main__":
    unittest.main()
