"""Step 3: the coupled system, Theorems 2-4 and the paper's worked examples."""

import math
import random
import unittest
from fractions import Fraction

from objectiva.certify import certify
from objectiva.dynamics import (
    Params, classify, contradiction_entropy, equilibria, in_no_return, in_return_r1, in_return_r2,
    jacobian, eigenvalues3, lambda_c, rhs, simulate, t_eps_a_priori,
    critical_force_exact, threshold_relation, vanature_roots, vanature_rate, vanature_slope,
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


class VanatureBoundary(unittest.TestCase):
    def test_adjacent_transverse_threshold(self):
        p = Params(3, 1, 1, 4, 1)
        for lam, relation, stable in ((math.nextafter(.75, 0), -1, True),
                                      (.75, 0, None),
                                      (math.nextafter(.75, 1), 1, False)):
            with self.subTest(lam=lam):
                self.assertEqual(threshold_relation(p, lam), relation)
                eq = next(e for e in equilibria(p, lam) if e.kind == "vanature")
                self.assertIs(eq.stable, stable)
                mu = vanature_rate(p, lam)
                self.assertEqual((mu > 0) - (mu < 0), relation)
                self.assertIn(complex(mu), eq.eigenvalues)
                if stable is True:
                    self.assertTrue(all(z.real < 0 for z in eq.eigenvalues))

    def test_fold_from_both_sides(self):
        for a, g in ((1, 3), (3, 3), (3, 1)):
            p = Params(a, 1, g, 4, 1)
            lo, hi = math.nextafter(1., 0.), math.nextafter(1., 2.)
            self.assertLess(vanature_roots(p, lo)[0], .5)
            self.assertGreater(vanature_slope(p, lo), 0)
            self.assertEqual(vanature_roots(p, 1.), (.5, .5))
            self.assertIsNone(vanature_slope(p, 1.))
            self.assertIsNone(vanature_roots(p, hi))
            low = [e for e in equilibria(p, lo) if e.kind in ("vanature", "saddle")]
            self.assertEqual(len(low), 2)
            self.assertIs(low[0].stable, a <= g)
            self.assertIs(low[1].stable, False)
            at = [e for e in equilibria(p, 1.) if e.kind in ("vanature", "saddle")]
            self.assertEqual(len(at), 1)
            self.assertIs(at[0].stable, False if a > g else None)

    def test_exact_fold_existence_despite_rounded_product(self):
        for delta in (1., 5.):
            p = Params(1, 3, 1, delta, 1)
            lam = delta / 12
            self.assertEqual(1 - 4 * p.beta * lam / p.delta, 0)
            exists = Fraction(lam) < Fraction(delta) / 12
            self.assertEqual(vanature_roots(p, lam) is not None, exists)
            if exists:
                self.assertLess(vanature_rate(p, lam), 0)
                self.assertGreater(vanature_slope(p, lam), 0)

    def test_small_lower_root_is_not_cancelled(self):
        p = Params(3, 1, 1, 4, 1)
        self.assertGreater(vanature_roots(p, 1e-20)[0], 0)
        self.assertAlmostEqual(vanature_roots(p, 1e-20)[0] / 1e-20, .25)

    def test_exact_products_against_rational_oracle(self):
        rng = random.Random(5107)
        for _ in range(150):
            p = random_params(rng)
            a,b,g,d = map(Fraction, (p.alpha,p.beta,p.gamma,p.delta))
            exact = d*a*g / (b*(a+g)**2) if a > g else d/(4*b)
            fold = d/(4*b)
            for f in (exact, fold):
                center = float(f)
                for lam in (math.nextafter(center, 0), center, math.nextafter(center, math.inf)):
                    x = Fraction(lam)
                    self.assertEqual(threshold_relation(p, lam), (x > exact) - (x < exact))
                    self.assertEqual(vanature_roots(p, lam) is not None, x <= fold)
                    rate = vanature_rate(p, lam)
                    if rate is not None:
                        sign = (x > exact) - (x < exact) if a > g else -1 if a < g or x < fold else 0
                        self.assertEqual((rate > 0) - (rate < 0), sign)

    def test_strict_global_return_shortcut_uses_exact_threshold(self):
        from objectiva.force import Constant
        p = Params(9.768156408692516, 8.687225345379074, 8.642830899463286,
                   1.5659829459089694, 6.405358552433886)
        below = math.nextafter(lambda_c(p), math.inf)
        self.assertEqual(below.hex(), "0x1.6fcc80645d223p-5")
        self.assertLess(Fraction(below), critical_force_exact(p))
        above = math.nextafter(float(critical_force_exact(p)), math.inf)
        for force in (below, Constant(below)):
            cert = certify(p, (.01, .9, .1), force, n_max=0)
            self.assertEqual(cert.status, "Undecided")
            self.assertIsNone(cert.t_cert)
        for force in (above, Constant(above)):
            cert = certify(p, (.01, .9, .1), force, n_max=0)
            self.assertEqual(cert.status, "Asis")
            self.assertEqual(cert.t_cert, 0)
            self.assertIn("Theorem 3", cert.reason)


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
