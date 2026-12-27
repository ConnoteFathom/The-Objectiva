"""The Lean proofs (lean/*.lean) as checks the engine must pass.

Lean is the rulebook: each theorem proved in the lean/ folder has a check here, run
against the engine's own code (logic.py, dynamics.py), so a change that breaks proved
maths fails. The update refuses a new version whose engine fails these checks
(update.run_checks), and every theorem in lean/ must have one (LeanCoverage).

Proofs use exact numbers; the engine uses computer decimals. So where a theorem holds
for every value, the check tries the defaults (α=5 β=27 γ=1 δ=7 η=1) and many random
values, to within rounding.

A new theorem: add `@proves("File.theorem_name")` to a check, and a row to lean/README.md.
"""

import itertools
import math
import random
import re
import sys
import unittest
from itertools import product
from fractions import Fraction
from pathlib import Path

from objectiva.dynamics import (
    in_no_return, in_return_r1, kick_absorbed, in_return_r2, t_eps_a_posteriori, t_eps_a_priori,
    ASIS, Params, contradiction_entropy, eclipse_equilibria, eigenvalues3, equilibria, jacobian, lambda_c, rhs,
    classify, rhs_linked, rhs_rivals, simulate, simulate_rivals, vanature_roots, we_share,
    critical_force_exact, threshold_relation,
    bottleneck_delay_bound, bottleneck_passage_bounds, bottleneck_sigma, bottleneck_upper_bound, growth_delay,
    smallest_strip, vanature_rate, vanature_slope, restore, rhs_restored, simulate_restored,
    comes_home, home_threshold, lasting_window, letgo_rest, letgo_threshold, lets_go, net_fates,
    group_comes_home, group_home_threshold, group_lasting, group_lets_go, group_letgo_threshold,
    graph_boxes, threshold_boxes,
)
from objectiva.paper import (
    KICK_GRID, KICK_RUNS, KICK_STEP, certified_relapse_kick, exact_kick_run, kick_dn, kick_hi_step, kick_lo_step,
    kick_r2, kick_rates, kick_up, kick_v, smallest_relapse_kick, time_to_box,
)
from objectiva.bath import Bath, agreed
from objectiva.certify import ASIS_STATUS, VANATURE_STATUS, certify, make_stepper, step_hi, step_lo
from objectiva.force import Sine
from objectiva.lexomorph import Lexomorph
from objectiva.bridge import (
    FIRST_BETA_ZEROS, FIRST_ZEROS, dirichlet_beta, letgo_levels, level, line_force, mirror, riemann_zeta,
)
from objectiva import objective as ob
from objectiva import stances as st
from objectiva import synthesis as sy
from objectiva.logic import (
    B, F, N, T, VERDICTS, And, Atom, Not, Or, Valuation, entails, entangle, evaluate, knot_operator, Verdict,
    withdraw,
)

LEAN = Path(__file__).resolve().parent.parent / "lean"
DEFAULTS = Params(5.0, 27.0, 1.0, 7.0, 1.0)
LAMS = (0.001, 0.05, 0.3, 1.0, 4.0)

PROVED: dict[str, str] = {}  # "File.theorem" -> the check's name
PROVED_FUNCTIONS = {}  # keep identity even if a class or method is later replaced


def proves(*names: str):
    def mark(fn):
        for name in names:
            PROVED[name] = fn.__name__
            PROVED_FUNCTIONS[name] = fn
        return fn
    return mark


def draws(n: int = 200, seed: int = 99):
    """The defaults first, then random positive constants and forces."""
    rnd = random.Random(seed)
    for lam in LAMS:
        yield DEFAULTS, lam
    for _ in range(n):
        yield Params(*(rnd.uniform(0.05, 40) for _ in range(5))), rnd.uniform(1e-4, 5)


def asisJ(p: Params, lam: float) -> list[list[float]]:
    """The matrix of Asis.lean, written out the same way."""
    return [[-p.alpha, -p.gamma, 0.0],
            [0.0, -(p.beta * lam), 0.0],
            [0.0, 0.0, -p.eta]]


def det3(M: list[list[float]]) -> float:
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


class Knot(unittest.TestCase):
    """lean/Knot.lean against logic.py."""

    @proves("Knot.knot_survives_not")
    def test_knot_survives_not(self):
        self.assertEqual(~B, B)

    @proves("Knot.not_not")
    def test_not_not(self):
        for v in VERDICTS:
            self.assertEqual(~~v, v)

    @proves("Knot.withdraw_knot")
    def test_withdraw_knot(self):
        self.assertEqual(withdraw(B), T)
        self.assertEqual(withdraw(B), Verdict(1, 0))

    @proves("Knot.withdraw_twice")
    def test_withdraw_twice(self):
        for v in VERDICTS:
            self.assertEqual(withdraw(withdraw(v)), withdraw(v))


class Asis(unittest.TestCase):
    """lean/Asis.lean against dynamics.py."""

    @proves("Asis.asis_is_rest")
    def test_asis_is_rest(self):
        self.assertEqual(ASIS, (1.0, 0.0, 1.0))
        for p, lam in draws():
            self.assertEqual(rhs(p, ASIS, lam), (0.0, 0.0, 0.0))

    @proves("Asis.expand_C", "Asis.expand_E", "Asis.expand_A")
    def test_expansions(self):
        rnd = random.Random(7)
        for p, lam in draws():
            a_, b_, g_, d_, h_ = p.alpha, p.beta, p.gamma, p.delta, p.eta
            for _ in range(5):
                c, e, a = (rnd.uniform(-0.3, 0.3) for _ in range(3))
                if e > 1 + c:  # expand_A needs e <= 1 + c (true near Asis)
                    continue
                dC, dE, dA = rhs(p, (1 + c, e, 1 + a), lam)
                C = (-a_ * c - g_ * e) + (-a_ * c ** 2 - a_ * a * c - a_ * a * c ** 2 - g_ * e * c)
                E = (-(b_ * lam) * e) + (-d_ * a * e + d_ * a * e ** 2)
                A = -h_ * a
                scale = 1 + a_ + b_ * lam + g_ + d_ + h_
                self.assertAlmostEqual(dC, C, delta=1e-12 * scale)
                self.assertAlmostEqual(dE, E, delta=1e-12 * scale)
                self.assertAlmostEqual(dA, A, delta=1e-12 * scale)

    @proves("Asis.linear_part_is_asisJ")
    def test_linear_part_is_asisJ(self):
        # the matrix times (c, e, a) is the straight-line part, and the engine's own
        # Jacobian at Asis (taken numerically from rhs) is that same matrix
        rnd = random.Random(3)
        for p, lam in draws():
            J = asisJ(p, lam)
            c, e, a = (rnd.uniform(-1, 1) for _ in range(3))
            Jv = [sum(J[i][k] * x for k, x in enumerate((c, e, a))) for i in range(3)]
            want = [-p.alpha * c - p.gamma * e, -(p.beta * lam) * e, -p.eta * a]
            for x, y in zip(Jv, want):
                self.assertAlmostEqual(x, y, places=9)
            # dA/dt has its kink at E = C, far from Asis, so the numerical Jacobian is valid there
            num = jacobian(p, ASIS, lam)
            for i, j in product(range(3), repeat=2):
                self.assertAlmostEqual(num[i][j], J[i][j], delta=1e-5 * (1 + abs(J[i][j])))

    @proves("Asis.charpoly_at_asis")
    def test_charpoly_at_asis(self):
        rnd = random.Random(5)
        for p, lam in draws(60):
            J = asisJ(p, lam)
            for x in [rnd.uniform(-50, 50) for _ in range(6)]:
                M = [[J[i][j] - (x if i == j else 0.0) for j in range(3)] for i in range(3)]
                want = (-p.alpha - x) * (-(p.beta * lam) - x) * (-p.eta - x)
                self.assertAlmostEqual(det3(M), want, delta=1e-9 * (1 + abs(want)))
            # and the engine finds exactly those three numbers
            got = sorted(z.real for z in eigenvalues3(jacobian(p, ASIS, lam)))
            for g, w in zip(got, sorted((-p.alpha, -(p.beta * lam), -p.eta))):
                self.assertAlmostEqual(g, w, delta=1e-4 * (1 + abs(w)))

    @proves("Asis.asis_stable")
    def test_asis_stable(self):
        for p, lam in draws():
            eigs = eigenvalues3(jacobian(p, ASIS, lam))
            self.assertTrue(all(z.real < 0 for z in eigs), (p, lam, eigs))


class LetGo(unittest.TestCase):
    """lean/LetGo.lean against dynamics.py."""

    @proves("LetGo.letgo_is_rest")
    def test_letgo_is_rest(self):
        found = 0
        for p, lam in draws():
            roots = vanature_roots(p, lam)
            if roots is None:
                continue
            for E in roots:
                found += 1
                for x in rhs(p, (0.0, E, 1 - E), lam):
                    self.assertAlmostEqual(x, 0.0, delta=1e-9 * (1 + p.beta * lam + p.delta))
        self.assertGreater(found, 10)

    @proves("LetGo.letgo_trap_iff")
    def test_letgo_trap_iff(self):
        checked = 0
        for p, lam in draws(400):
            if not p.alpha > p.gamma:
                continue
            roots = vanature_roots(p, lam)
            if roots is None:
                continue
            E = roots[1]  # the upper let-go level, E >= 1/2
            lc = lambda_c(p)
            if abs(lam - lc) <= 1e-6 * lc:
                continue
            below = lam < lc
            # the theorem's two sides, as the engine computes them
            self.assertEqual(p.alpha * (1 - E) - p.gamma * E < 0, below, (p, lam))
            self.assertEqual(p.beta * lam * (p.alpha + p.gamma) ** 2 < p.delta * p.alpha * p.gamma, below)
            # and the engine's own verdict on the let-go resting point
            van = [q for q in equilibria(p, lam) if q.kind == "vanature"]
            self.assertEqual(len(van), 1)
            self.assertEqual(van[0].stable, below, (p, lam, van[0]))
            checked += 1
        self.assertGreater(checked, 10)


def eclipse_draws(n: int = 600, seed: int = 11):
    """Weak forces, where lasting Eclipses can exist, plus the usual draws."""
    rnd = random.Random(seed)
    yield from draws()
    for _ in range(n):
        p = Params(*(rnd.uniform(0.2, 8) for _ in range(5)))
        yield p, lambda_c(p) * rnd.uniform(0.001, 1.5)


class Eclipse(unittest.TestCase):
    """lean/Eclipse.lean against dynamics.py."""

    @proves("Eclipse.eclipse_rest_equations")
    def test_eclipse_rest_equations(self):
        found = 0
        for p, lam in eclipse_draws():
            for C, E, A in eclipse_equilibria(p, lam):
                found += 1
                for x in rhs(p, (C, E, A), lam):
                    self.assertAlmostEqual(x, 0.0, delta=1e-7)
                tol = 1e-7 * (1 + p.alpha + p.gamma + p.delta + p.beta * lam)
                self.assertAlmostEqual(A, 1 - (E - C), delta=1e-9)
                self.assertAlmostEqual(p.alpha * A * (1 - C), p.gamma * E, delta=tol)
                self.assertAlmostEqual(p.delta * (E - C) * (1 - E), p.beta * lam, delta=tol)
        self.assertGreater(found, 10)

    @proves("Eclipse.eclipse_needs_weak_force")
    def test_eclipse_needs_weak_force(self):
        found = 0
        for p, lam in eclipse_draws():
            eclipses = [s for s in eclipse_equilibria(p, lam) if s[1] >= s[0]]
            bound = p.delta * p.alpha * p.gamma / (p.alpha + p.gamma) ** 2
            if p.beta * lam > bound * (1 + 1e-9):
                self.assertEqual(eclipses, [], (p, lam))
            for C, E, A in eclipses:
                found += 1
                self.assertLessEqual(p.beta * lam * (p.alpha + p.gamma) ** 2,
                                     p.delta * p.alpha * p.gamma * (1 + 1e-9))
        self.assertGreater(found, 10)


class Logic(unittest.TestCase):
    """lean/Logic.lean against logic.py."""

    @proves("Logic.ent_comm")
    def test_ent_comm(self):
        for u, w in product(VERDICTS, repeat=2):
            self.assertEqual(entangle(u, w), entangle(w, u))

    @proves("Logic.ent_assoc")
    def test_ent_assoc(self):
        for u, w, z in product(VERDICTS, repeat=3):
            self.assertEqual(entangle(entangle(u, w), z), entangle(u, entangle(w, z)))

    @proves("Logic.ent_idem")
    def test_ent_idem(self):
        for u in VERDICTS:
            self.assertEqual(entangle(u, u), u)

    @proves("Logic.ent_neither")
    def test_ent_neither(self):
        for u in VERDICTS:
            self.assertEqual(entangle(u, N), u)

    @proves("Logic.ent_grows")
    def test_ent_grows(self):
        for u, w in product(VERDICTS, repeat=2):
            self.assertTrue(u <= entangle(u, w))

    @proves("Logic.knot_from_entangling")
    def test_knot_from_entangling(self):
        self.assertEqual(entangle(T, ~T), B)

    @proves("Logic.neg_mono")
    def test_neg_mono(self):
        for u, w in product(VERDICTS, repeat=2):
            if u <= w:
                self.assertTrue(~u <= ~w)

    @proves("Logic.conj_mono", "Logic.disj_mono")
    def test_conj_disj_mono(self):
        for u, u2, w, w2 in product(VERDICTS, repeat=4):
            if u <= u2 and w <= w2:
                self.assertTrue((u & w) <= (u2 & w2))
                self.assertTrue((u | w) <= (u2 | w2))

    @proves("Logic.withdraw_lowers")
    def test_withdraw_lowers(self):
        for u in VERDICTS:
            self.assertTrue(withdraw(u) <= u)

    @proves("Logic.knot_regions")
    def test_knot_regions(self):
        v = knot_operator({1, 2}, {2, 3})  # 2 said and negated, 1 only said, 3 only negated, 4 neither
        self.assertEqual((v[2], v[1], v[3], v[4]), (B, T, F, N))

    @proves("Logic.non_explosion")
    def test_non_explosion(self):
        p, q = Atom(0), Atom(1)
        self.assertFalse(entails([p, Not(p)], q))
        v = Valuation({0: B})  # the Lean witness: 0 is a knot, everything else neither
        self.assertTrue(evaluate(p, v).designated and evaluate(Not(p), v).designated)
        self.assertFalse(evaluate(q, v).designated)

    @proves("Logic.contradiction_is_knot")
    def test_contradiction_is_knot(self):
        x = Atom("x")
        for u in VERDICTS:
            self.assertEqual(evaluate(And(x, Not(x)), Valuation({"x": u})).designated, u == B)

    @proves("Logic.permanence")
    def test_permanence(self):
        rnd = random.Random(13)

        def formula(depth):
            if depth == 0 or rnd.random() < 0.3:
                return Atom(rnd.randrange(3))
            k = rnd.randrange(3)
            if k == 0:
                return Not(formula(depth - 1))
            return (And if k == 1 else Or)(formula(depth - 1), formula(depth - 1))

        for _ in range(400):
            f = formula(4)
            v = Valuation({x: rnd.choice(VERDICTS) for x in range(3)})
            w = Valuation({x: rnd.choice(VERDICTS) for x in range(3)})
            self.assertTrue(evaluate(f, v) <= evaluate(f, v.entangle(w)))


class Entropy(unittest.TestCase):
    """lean/Entropy.lean against contradiction_entropy in dynamics.py."""

    def pairs(self, n=400, seed=21):
        rnd = random.Random(seed)
        for _ in range(n):
            yield rnd.uniform(1e-6, 1), rnd.uniform(1e-6, 1)

    @proves("Entropy.entropy_asis")
    def test_entropy_asis(self):
        self.assertEqual(contradiction_entropy(ASIS), 0.0)
        for C, _ in self.pairs():
            self.assertEqual(contradiction_entropy((C, 0.0, 1.0)), 0.0)

    @proves("Entropy.entropy_letgo")
    def test_entropy_letgo(self):
        for _, E in self.pairs():
            self.assertEqual(contradiction_entropy((0.0, E, 1 - E)), 0.0)

    @proves("Entropy.entropy_zero_iff", "Entropy.entropy_knot_pos")
    def test_entropy_zero_only_at_the_ends(self):
        for C, E in self.pairs():
            self.assertGreater(contradiction_entropy((C, E, 0.5)), 0.0)

    @proves("Entropy.eclipse_entropy_pos")
    def test_eclipse_entropy_pos(self):
        found = 0
        for p, lam in eclipse_draws():
            for C, E, A in eclipse_equilibria(p, lam):
                if 0 < C <= E:
                    found += 1
                    self.assertGreater(contradiction_entropy((C, E, A)), 0.0)
        self.assertGreater(found, 10)

    @proves("Entropy.entropy_le_one")
    def test_entropy_le_one(self):
        for C, E in self.pairs():
            self.assertLessEqual(contradiction_entropy((C, E, 0.5)), 1.0 + 1e-12)

    @proves("Entropy.entropy_even")
    def test_entropy_even(self):
        for C, _ in self.pairs():
            self.assertAlmostEqual(contradiction_entropy((C, C, 0.5)), 1.0, places=12)

    @proves("Entropy.entropy_symm")
    def test_entropy_symm(self):
        for C, E in self.pairs():
            self.assertAlmostEqual(contradiction_entropy((C, E, 0.5)), contradiction_entropy((E, C, 0.5)), places=12)


class Settle(unittest.TestCase):
    """lean/Settle.lean against rhs and simulate in dynamics.py."""

    def regions(self, n=150, seed=31):
        """(p, lam, c, e, m, s, K) satisfying the file's conditions: defaults first, then random."""
        rnd = random.Random(seed)
        tries = [(DEFAULTS, 0.3, 0.5, 0.4, 0.5)]
        for _ in range(n * 20):
            p = Params(*(rnd.uniform(0.2, 30) for _ in range(5)))
            tries.append((p, rnd.uniform(0.01, 5), rnd.uniform(0.1, 0.95), rnd.uniform(0, 0.5), rnd.uniform(0, 0.9)))
        found = 0
        for p, lam, c, e, m in tries:
            r = p.beta * lam - p.delta * m
            if not (e < c and r > 0 and p.gamma * e <= p.alpha * (1 - m) * (1 - c)):
                continue
            s = min(p.alpha * (1 - m) * c, r / 2, p.eta)
            yield p, lam, c, e, m, s, 2 * p.gamma / r
            found += 1
            if found >= n:
                return

    def points(self, c, e, m, rnd, k=20):
        for _ in range(k):
            yield rnd.uniform(c, 1), rnd.uniform(0, e), rnd.uniform(1 - m, 1)

    @proves("Settle.settle_A_rate", "Settle.settle_E_rate", "Settle.settle_C_rate",
            "Return.settle_A_rate", "Return.settle_E_rate", "Return.settle_C_rate")
    def test_rates(self):
        rnd = random.Random(1)
        for p, lam, c, e, m, s, K in self.regions():
            for C, E, A in self.points(c, e, m, rnd):
                dC, dE, dA = rhs(p, (C, E, A), lam)
                tol = 1e-9 * (1 + p.alpha + p.gamma + p.delta * 2 + p.beta * lam + p.eta)
                self.assertAlmostEqual(dA, p.eta * (1 - A), delta=tol)
                self.assertLessEqual(dE, -(p.beta * lam - p.delta * m) * E + tol)
                self.assertLessEqual(-dC, -(p.alpha * (1 - m) * c) * (1 - C) + p.gamma * E + tol)

    @proves("Settle.keep_C_floor", "Settle.keep_C_ceiling", "Return.keep_C_floor", "Return.keep_C_ceiling")
    def test_edges_point_inward(self):
        rnd = random.Random(2)
        for p, lam, c, e, m, s, K in self.regions():
            for _, E, A in self.points(c, e, m, rnd):
                self.assertGreaterEqual(rhs(p, (c, E, A), lam)[0], -1e-12)
                self.assertLessEqual(rhs(p, (1.0, E, A), lam)[0], 1e-12)

    @proves("Settle.settle_lyapunov", "Return.settle_lyapunov")
    def test_settle_lyapunov(self):
        rnd = random.Random(3)
        for p, lam, c, e, m, s, K in self.regions():
            for C, E, A in self.points(c, e, m, rnd):
                dC, dE, dA = rhs(p, (C, E, A), lam)
                W = (1 - C) + K * E + (1 - A)
                tol = 1e-9 * (1 + p.alpha + p.gamma + p.delta * 2 + p.beta * lam + p.eta) * (1 + K)
                self.assertLessEqual(-dC + K * dE - dA, -s * W + tol)

    @proves("Settle.decay", "Settle.settles_back", "Return.decay", "Return.settles_back")
    def test_settles_back(self):
        rnd = random.Random(4)
        for p, lam, c, e, m, s, K in list(self.regions(n=12)):
            for C0, E0, A0 in self.points(c, e, m, rnd, k=4):
                tr = simulate(p, (C0, E0, A0), lam, 10.0)
                W0 = (1 - C0) + K * E0 + (1 - A0)
                for t, (C, E, A) in zip(tr.t, tr.states):
                    # the trusted step: the path stays in the region
                    self.assertTrue(-1e-12 <= E <= e + 1e-12 and c - 1e-9 <= C <= 1 + 1e-12
                                    and 1 - m - 1e-9 <= A <= 1 + 1e-12, (p, lam, t))
                    W = (1 - C) + K * E + (1 - A)
                    self.assertLessEqual(W, W0 * math.exp(-s * t) + 1e-7)

    @proves("Settle.stays_nonneg", "Return.stays_nonneg", "Return.walls")
    def test_walls(self):
        """E >= 0, C >= 0, A <= 1, C <= 1 hold along paths from anywhere in the unit box."""
        rnd = random.Random(5)
        for p, lam in list(draws(n=20)):
            s0 = (rnd.uniform(0, 1), rnd.uniform(0, 1), rnd.uniform(0, 1))
            for C, E, A in simulate(p, s0, lam, 5.0).states:
                self.assertGreaterEqual(E, 0.0)
                self.assertGreaterEqual(C, 0.0)
                self.assertLessEqual(A, 1.0 + 1e-12)
                self.assertLessEqual(C, 1.0 + 1e-12)

    @proves("Settle.first_touch_nonneg", "Settle.touch_contra", "Settle.barrier3",
            "Settle.stays_in_region", "Settle.settles_back_full", "Return.first_touch_nonneg",
            "Return.touch_contra", "Return.barrier3", "Return.stays_in_region", "Return.settles_back_full")
    def test_stays_in_region(self):
        """Starting strictly inside (with the strict conditions), paths never leave and W decays."""
        rnd = random.Random(6)
        tested = 0
        for p, lam, c, e, m, s, K in list(self.regions(n=40)):
            r = p.beta * lam - p.delta * m
            if not (e > 0 and m > 0 and c <= 1 and p.gamma * e < p.alpha * (1 - m) * (1 - c) and r > 0):
                continue
            for _ in range(3):
                C0, E0, A0 = rnd.uniform(c, 1), rnd.uniform(0, e), rnd.uniform(1 - m, 1)
                if not (C0 > c and E0 < e and A0 > 1 - m):
                    continue
                tested += 1
                tr = simulate(p, (C0, E0, A0), lam, 10.0)
                W0 = (1 - C0) + K * E0 + (1 - A0)
                for t, (C, E, A) in zip(tr.t, tr.states):
                    self.assertTrue(E <= e + 1e-12 and C >= c - 1e-12 and A >= 1 - m - 1e-12, (p, lam, t))
                    self.assertLessEqual((1 - C) + K * E + (1 - A), W0 * math.exp(-s * t) + 1e-7)
        self.assertGreater(tested, 20)

    @proves("Settle.letgo_escape", "Return.letgo_escape")
    def test_letgo_escape(self):
        """Above lambda_c, a path starting next to let go with a little told-true leaves the window."""
        found = 0
        for p, lam in draws(n=1500):
            if not lambda_c(p) < lam < p.delta / (4 * p.beta):
                continue
            E_star = max(vanature_roots(p, lam))
            rate = p.alpha * (1 - E_star) - p.gamma * E_star
            self.assertGreater(rate, -1e-12)
            if rate < 0.05:
                continue
            eps = min(0.02, rate / (4 * (p.alpha + p.gamma + 1)))
            c1, a1, e1 = eps, 1 - E_star - eps, E_star + eps
            if p.alpha * a1 * (1 - c1) - p.gamma * e1 <= 0:
                continue
            found += 1
            tr = simulate(p, (1e-4, E_star, 1 - E_star), lam, 60.0 / rate)
            left = any(C > c1 or A < a1 or E > e1 for C, E, A in tr.states)
            self.assertTrue(left, (p, lam))
        self.assertGreater(found, 2)


class WeLink(unittest.TestCase):
    """lean/WeLink.lean against we_share, rhs_linked and simulate_rivals in dynamics.py."""

    def nets(self, n=200, seed=41):
        rnd = random.Random(seed)
        for _ in range(n):
            k = rnd.randint(2, 6)
            links = [[] for _ in range(k)]
            for i in range(k):
                for j in range(i + 1, k):
                    if rnd.random() < 0.5:
                        links[i].append(j)
                        links[j].append(i)
            yield rnd, k, links, rnd.uniform(0, 5)

    @proves("WeLink.share_equal", "WeLink.share_at_asis")
    def test_share_equal(self):
        for rnd, k, links, omega in self.nets():
            a = rnd.uniform(0, 1)
            states = [(rnd.uniform(0, 1), rnd.uniform(0, 1), a) for _ in range(k)]
            for i in range(k):
                self.assertEqual(we_share(states, links, omega, i), 0.0)
        # Asis stays a resting point of the linked system, and the run stays there
        p = DEFAULTS
        links = [[1], [0]]
        for d in rhs_linked(p, [ASIS, ASIS], 0.3, links, 2.0):
            for x in d:
                self.assertAlmostEqual(x, 0.0, places=12)
        for tr in simulate_rivals(p, [ASIS, ASIS], 0.3, 5.0, [[], []], links=links, omega=2.0):
            self.assertEqual(tr.final, ASIS)

    @proves("WeLink.share_sum_identity", "WeLink.we_energy")
    def test_we_energy(self):
        for rnd, k, links, omega in self.nets():
            eta = rnd.uniform(0.05, 10)
            u = [rnd.uniform(-1, 1) for _ in range(k)]
            w = [[1.0 if j in links[i] else 0.0 for j in range(k)] for i in range(k)]
            S = sum(w[i][j] * u[i] * (u[j] - u[i]) for i in range(k) for j in range(k))
            Q = sum(w[i][j] * (u[i] - u[j]) ** 2 for i in range(k) for j in range(k))
            self.assertAlmostEqual(2 * S, -Q, places=10)
            # the engine's coupling, written for u = 1 - A, in the region E <= C
            states = [(1.0, 0.0, 1 - x) for x in u]
            p = Params(DEFAULTS.alpha, DEFAULTS.beta, DEFAULTS.gamma, DEFAULTS.delta, eta)
            du = [-d[2] for d in rhs_linked(p, states, 0.3, links, omega)]
            lhs = sum(x * dx for x, dx in zip(u, du))
            self.assertLessEqual(lhs, -eta * sum(x * x for x in u) + 1e-9)

    @proves("WeLink.we_two_charpoly", "WeLink.we_two_stable")
    def test_we_two(self):
        rnd = random.Random(43)
        for _ in range(100):
            eta, omega = rnd.uniform(0.05, 10), rnd.uniform(0, 5)
            p = Params(DEFAULTS.alpha, DEFAULTS.beta, DEFAULTS.gamma, DEFAULTS.delta, eta)
            h = 1e-6
            # the engine's wholeness part at two linked Asis cells, by small nudges
            J = []
            for k in range(2):
                nudged = [list(ASIS), list(ASIS)]
                nudged[k][2] -= h
                d = rhs_linked(p, [tuple(x) for x in nudged], 0.3, [[1], [0]], omega)
                J.append([d[0][2] / -h, d[1][2] / -h])
            J = [[J[0][0], J[1][0]], [J[0][1], J[1][1]]]
            self.assertAlmostEqual(J[0][0], -eta - omega, places=5)
            self.assertAlmostEqual(J[0][1], omega, places=5)
            tr = J[0][0] + J[1][1]
            det = J[0][0] * J[1][1] - J[0][1] * J[1][0]
            disc = math.sqrt(max(tr * tr - 4 * det, 0))
            roots = sorted(((tr - disc) / 2, (tr + disc) / 2))
            self.assertAlmostEqual(roots[0], -eta - 2 * omega, places=4)
            self.assertAlmostEqual(roots[1], -eta, places=4)
            self.assertTrue(all(r < 0 for r in roots))


class Words(unittest.TestCase):
    """lean/Words.lean against saturate, _step, read_clauses and state_from."""

    @proves("Words.step_sat", "Words.fresh_count")
    def test_step_matches_saturate(self):
        from objectiva.lexomorph import _step
        from objectiva.text import saturate
        for n in range(200):
            self.assertAlmostEqual(_step(saturate(n), n), saturate(n + 1), places=12)
        x = 0.0
        for n in range(200):
            self.assertAlmostEqual(x, saturate(n), places=12)
            x = _step(x, n)

    @proves("Words.gap_step", "Words.gap_after")
    def test_gap(self):
        from objectiva.lexomorph import _step
        rnd = random.Random(51)
        for _ in range(300):
            x, a, k = rnd.uniform(0, 1), rnd.randrange(50), rnd.randrange(50)
            self.assertAlmostEqual(1 - _step(x, a), (1 - x) * (a + 1) / (a + 2), places=12)
            y = x
            for i in range(k):
                y = _step(y, a + i)
            self.assertAlmostEqual(1 - y, (1 - x) * (a + 1) / (a + k + 1), places=10)

    @proves("Words.step_bounds", "Words.never_whole", "Words.sat_lt_one", "Words.sat_strictMono")
    def test_bounds(self):
        from objectiva.lexomorph import _step
        from objectiva.text import saturate
        rnd = random.Random(52)
        for _ in range(300):
            x, n = rnd.uniform(0, 1 - 1e-9), rnd.randrange(1000)
            self.assertTrue(x <= _step(x, n) < 1)
        self.assertEqual(_step(1.0, 3), 1.0)
        for n in range(500):
            self.assertLess(saturate(n), 1)
            self.assertLess(saturate(n), saturate(n + 1))

    @proves("Words.order_free", "Words.counts_grow")
    def test_order_and_growth(self):
        from objectiva.lexomorph import Lexomorph
        from objectiva.text import read_clauses, state_from
        lines = ["I am kind.", "They say I am not kind.", "I am kind.", "You must be what I am.",
                 "I used to be kind.", "I am not kind."]
        base = state_from([r for ln in lines for r in read_clauses(ln)]).cells
        rnd = random.Random(53)
        for _ in range(30):
            order = lines[:]
            rnd.shuffle(order)
            cells = state_from([r for ln in order for r in read_clauses(ln)]).cells
            for a in base:
                self.assertAlmostEqual(cells[a][0], base[a][0], places=12)
                self.assertAlmostEqual(cells[a][1], base[a][1], places=12)
            sp, before = Lexomorph("x"), {}
            for ln in order:
                sp.say(ln)
                for a, c in sp.cells.items():
                    tt, tf = before.get(a, (0, 0))
                    self.assertGreaterEqual(c.told_true, tt)
                    self.assertGreaterEqual(c.told_false, tf)
                    before[a] = (c.told_true, c.told_false)

    @proves("Words.anchor_asis", "Words.anchor_eclipse", "Words.anchor_vanature",
            "Words.left_behind_eclipse", "Words.told_both_knot")
    def test_anchors(self):
        from objectiva.text import read_clauses, state_from

        def cells(text):
            return state_from(read_clauses(text)).cells

        C, E, _ = cells("I will be what I am")["self"]
        self.assertEqual((C, E), (0.5, 0.0))
        for eclipse in ("You are what I say to be", "You are what they call me"):
            C, E, _ = cells(eclipse)["self"]
            self.assertLess(C, E)
        self.assertEqual(cells("God Object, Man Subject")["man"][0], 0.0)
        C, E, _ = cells("I am no longer kind")["kind"]
        self.assertTrue(0 < C < E)
        ts = state_from(read_clauses("I am kind. I am not kind."))
        self.assertEqual(ts.valuation["kind"], B)

    @proves("Words.not_not_cancels", "Words.one_not")
    def test_not_not(self):
        from objectiva.ingest import statements
        from objectiva.text import read_clauses
        for k in range(6):
            text = "I am " + "not " * k + "kind"
            (r,) = read_clauses(text)
            self.assertEqual(r.record, "told_false" if k % 2 else "told_true", text)
            (st,) = statements(text + ".", [])
            self.assertEqual(st["negated"], k % 2 == 1, text)
        self.assertEqual(read_clauses("I can't not be kind")[0].record, "told_true")
        self.assertEqual(read_clauses("I am neither kind nor calm")[0].record, "told_false")
        # "not unlike" (litotes): the "un" is a second "not", so k "not"s before "unlike" read as k + 1
        for k in range(1, 5):
            text = "I am " + "not " * k + "unlike you"
            (r,) = read_clauses(text)
            self.assertEqual((r.attribute, r.record), ("like you", "told_false" if (k + 1) % 2 else "told_true"), text)
            (st,) = statements(text + ".", [])
            self.assertEqual((st["what"], st["negated"]), ("like you", (k + 1) % 2 == 1), text)


class Rivals(unittest.TestCase):
    """lean/Rivals.lean against rhs_rivals and simulate_rivals in dynamics.py."""

    def systems(self, n=200, seed=51):
        """Random rooms: cells, rivals (both ways), links, kappa, rho, omega, states."""
        rnd = random.Random(seed)
        for _ in range(n):
            k = rnd.randint(1, 5)
            rivals, links = [[] for _ in range(k)], [[] for _ in range(k)]
            for i in range(k):
                for j in range(i + 1, k):
                    if rnd.random() < 0.5:
                        rivals[i].append(j)
                        rivals[j].append(i)
                    if rnd.random() < 0.5:
                        links[i].append(j)
                        links[j].append(i)
            p = Params(*(rnd.uniform(0.05, 40) for _ in range(5)))
            states = [tuple(rnd.uniform(0, 1) for _ in range(3)) for _ in range(k)]
            yield (rnd, p, rnd.uniform(1e-4, 5), states, rivals, links,
                   rnd.uniform(0, 4), rnd.uniform(0, 1), rnd.uniform(0, 5))

    @proves("Rivals.together_off", "Rivals.rivals_none")
    def test_together_off(self):
        for _, p, lam, states, rivals, links, kappa, rho, omega in self.systems():
            paper = [rhs(p, s, lam) for s in states]
            off = rhs_rivals(p, states, lam, rivals, 0.0, 0.0, links, 0.0)
            alone = rhs_rivals(p, states, lam, [[] for _ in states], kappa, 0.0)
            for a, b, c in zip(paper, off, alone):
                for x, y, z in zip(a, b, c):
                    self.assertAlmostEqual(x, y, places=10)
                    self.assertAlmostEqual(x, z, places=10)

    @proves("Rivals.face_C", "Rivals.face_E")
    def test_faces(self):
        for rnd, p, lam, states, rivals, links, kappa, rho, omega in self.systems():
            i = rnd.randrange(len(states))
            for k in (0, 1):
                st = list(states)
                st[i] = tuple(0.0 if m == k else x for m, x in enumerate(st[i]))
                self.assertEqual(rhs_rivals(p, st, lam, rivals, kappa, rho, links, omega)[i][k], 0.0)
        # and the engine's runs keep a zero exactly zero
        p = DEFAULTS
        trs = simulate_rivals(p, [(0.0, 0.4, 0.6), (0.7, 0.0, 0.9)], 0.3, 20.0, [[1], [0]], 2.0, 0.05,
                              links=[[1], [0]], omega=1.0)
        self.assertTrue(all(s[0] == 0.0 for s in trs[0].states))
        self.assertTrue(all(s[1] == 0.0 for s in trs[1].states))

    @proves("Rivals.winner_rest", "Rivals.rehearse_face", "Rivals.together_A_rest")
    def test_winner_rest(self):
        for rnd, p, lam, states, rivals, links, kappa, rho, omega in self.systems():
            # one winner per rival group: each cell is whole only if no rival of it is
            win = []
            for i in range(len(states)):
                win.append(rnd.random() < 0.5 and not any(win[j] for j in rivals[i] if j < i))
            st = [(1.0 if w else 0.0, 0.0, 1.0) for w in win]
            for d in rhs_rivals(p, st, lam, rivals, kappa, rho, links, omega):
                for x in d:
                    self.assertEqual(x, 0.0)
        trs = simulate_rivals(DEFAULTS, [ASIS, (0.0, 0.0, 1.0)], 0.3, 50.0, [[1], [0]], 2.0, 0.05,
                              links=[[1], [0]], omega=1.0)
        self.assertEqual([t.final for t in trs], [ASIS, (0.0, 0.0, 1.0)])

    def two(self, p, lam, kappa, rho, c1, c2):
        return rhs_rivals(p, [(1 + c1, 0.0, 1.0), (c2, 0.0, 1.0)], lam, [[1], [0]], kappa, rho)

    @proves("Rivals.expand_winner", "Rivals.expand_loser")
    def test_expansions(self):
        rnd = random.Random(52)
        for p, lam in draws():
            kappa, c1, c2 = rnd.uniform(0, 4), rnd.uniform(-0.5, 0), rnd.uniform(0, 0.5)
            a = p.alpha
            w, l = self.two(p, lam, kappa, 0.0, c1, c2)
            self.assertAlmostEqual(w[0], (-a * c1 - a * kappa * c2) + (-a * c1 ** 2 - a * kappa * c1 * c2), places=8)
            self.assertAlmostEqual(l[0], a * (1 - kappa) * c2 + (-a * c2 ** 2 - a * kappa * c1 * c2), places=8)

    @proves("Rivals.rival_charpoly", "Rivals.winner_takes_all", "Rivals.rival_gets_in")
    def test_rival_rates(self):
        rnd = random.Random(53)
        h = 1e-6
        for p, lam in draws(100):
            kappa = rnd.choice([2.0, rnd.uniform(0, 4)])
            # the engine's own straight-line part, by small nudges
            J = [[(self.two(p, lam, kappa, 0.0, -h, 0.0)[k][0] / -h) for k in (0, 1)],
                 [(self.two(p, lam, kappa, 0.0, 0.0, h)[k][0] / h) for k in (0, 1)]]
            J = [[J[0][0], J[1][0]], [J[0][1], J[1][1]]]
            for got, want in zip(sum(J, []), (-p.alpha, -p.alpha * kappa, 0.0, p.alpha * (1 - kappa))):
                self.assertAlmostEqual(got, want, delta=1e-4 * (1 + abs(want)))
            if kappa > 1:
                self.assertTrue(J[0][0] < 0 and J[1][1] < 0)
            elif kappa < 1:
                self.assertGreater(J[1][1], 0)
        # with the default kappa = 2, a rival that is not yet there cannot get in
        trs = simulate_rivals(DEFAULTS, [ASIS, (1e-3, 0.0, 1.0)], 0.3, 50.0, [[1], [0]], 2.0)
        self.assertEqual(classify(trs[0].final), "asis")
        self.assertLess(trs[1].final[0], 1e-6)
        # below 1 it can, and the two settle together
        trs = simulate_rivals(DEFAULTS, [ASIS, (1e-3, 0.0, 1.0)], 0.3, 200.0, [[1], [0]], 0.5)
        self.assertGreater(trs[1].final[0], 0.5)

    @proves("Rivals.coexist_rest")
    def test_coexist_rest(self):
        rnd = random.Random(54)
        for p, lam in draws():
            kappa = rnd.uniform(0, 4)
            c = 1 / (1 + kappa)
            for d in rhs_rivals(p, [(c, 0.0, 1.0), (c, 0.0, 1.0)], lam, [[1], [0]], kappa, rnd.uniform(0, 1)):
                for x in d:
                    self.assertAlmostEqual(x, 0.0, places=12)

    @proves("Rivals.displaced_falls")
    def test_displaced_falls(self):
        for rnd, p, lam, states, rivals, links, kappa, rho, omega in self.systems(400):
            d = rhs_rivals(p, states, lam, rivals, kappa, rho, links, omega)
            for i, (C, E, A) in enumerate(states):
                if kappa * sum(states[j][0] for j in rivals[i]) >= 1:
                    self.assertLessEqual(d[i][0], 1e-12)
        # a run: once the rival is at 1/kappa or more, this self only falls
        trs = simulate_rivals(DEFAULTS, [(0.9, 0.1, 0.9), (0.6, 0.0, 1.0)], 0.3, 30.0, [[1], [0]], 2.0)
        Cs = [s[0] for s, r in zip(trs[0].states, trs[1].states) if 2.0 * r[0] >= 1]
        self.assertTrue(all(b <= a + 1e-12 for a, b in zip(Cs, Cs[1:])))

    @proves("Rivals.rehearse_lowers", "Rivals.rehearse_letgo_same")
    def test_rehearse_lowers(self):
        for rnd, p, lam, states, rivals, links, kappa, rho, omega in self.systems():
            on = rhs_rivals(p, states, lam, rivals, kappa, rho, links, omega)
            off = rhs_rivals(p, states, lam, rivals, kappa, 0.0, links, omega)
            for (C, E, A), a, b in zip(states, on, off):
                self.assertLessEqual(a[1], b[1] + 1e-12)
            gone = [(0.0, E, A) for _, E, A in states]
            on = rhs_rivals(p, gone, lam, rivals, kappa, rho, links, omega)
            off = rhs_rivals(p, gone, lam, rivals, kappa, 0.0, links, omega)
            self.assertEqual(on, off)

    @proves("Rivals.expand_rehearse", "Rivals.rehearse_stable")
    def test_rehearse_at_asis(self):
        rnd = random.Random(55)
        for p, lam in draws():
            rho, c, e, a = rnd.uniform(0, 1), rnd.uniform(-0.3, 0), rnd.uniform(0, 0.3), rnd.uniform(-0.3, 0)
            d = rhs_rivals(p, [(1 + c, e, 1 + a)], lam, [[]], 2.0, rho)[0][1]
            want = (-(p.beta * lam + rho) * e) + (-rho * c * e - p.delta * a * e + p.delta * a * e ** 2)
            self.assertAlmostEqual(d, want, places=9)
        # with no outside force, rehearsal alone still brings Asis back
        trs = simulate_rivals(DEFAULTS, [(0.95, 0.05, 0.95)], 0.0, 400.0, [[]], 2.0, 0.05)
        self.assertEqual(classify(trs[0].final), "asis")

    def test_simulate_runs_this_system(self):
        """simulate_rivals moves each cell at the rate rhs_rivals gives (the same system)."""
        for rnd, p, lam, states, rivals, links, kappa, rho, omega in self.systems(60):
            states = [tuple(min(max(x, 0.05), 0.95) for x in s) for s in states]
            dt = 1e-7
            trs = simulate_rivals(p, states, lam, dt, rivals, kappa, rho, links=links, omega=omega)
            for s, tr, d in zip(states, trs, rhs_rivals(p, states, lam, rivals, kappa, rho, links, omega)):
                for x0, x1, dx in zip(s, tr.final, d):
                    self.assertAlmostEqual((x1 - x0) / dt, dx, delta=1e-3 * (1 + abs(dx)))


class SharedNot(unittest.TestCase):
    """lean/SharedNot.lean against agreed and Bath in bath.py, and Lexomorph.release."""

    def room(self):
        bath = Bath(shared_not=True)
        bath.say("ana", "I am kind. I am kind. I am kind.")
        return bath

    @proves("SharedNot.one_voice_never", "SharedNot.afresh")
    def test_one_voice(self):
        for n in range(1, 6):
            self.assertFalse(agreed(["ana"] * n))
        bath = self.room()
        for _ in range(4):
            bath.say("ana", "I am not kind.")
        self.assertEqual(bath.let_go, [])
        # after a let go, one new "not" is not enough
        bath.say("ben", "you are not kind", to="ana")
        self.assertEqual(bath.let_go, [("ana", "kind")])
        bath.say("ana", "I am kind. I am kind.")
        bath.say("ben", "you are not kind", to="ana")
        self.assertEqual(bath.let_go, [("ana", "kind")])

    @proves("SharedNot.two_voices", "SharedNot.order_free", "SharedNot.more_keeps")
    def test_two_voices(self):
        rnd = random.Random(61)
        for _ in range(100):
            names = [rnd.choice("abcd") for _ in range(rnd.randint(1, 6))]
            self.assertEqual(agreed(names), len(set(names)) >= 2)
            shuffled = names[:]
            rnd.shuffle(shuffled)
            self.assertEqual(agreed(names), agreed(shuffled))
            if agreed(names):
                self.assertTrue(agreed(names + [rnd.choice("abcd")]))
        for first, second in ((("ana", "I am not kind.", None), ("ben", "you are not kind", "ana")),
                              (("ben", "you are not kind", "ana"), ("ana", "I am not kind."))):
            bath = self.room()
            bath.say(*first)
            bath.say(*second)
            self.assertEqual(bath.let_go, [("ana", "kind")])
            self.assertEqual(bath.speakers["ana"].cells["kind"].state[0], 0.0)

    @proves("SharedNot.release_letgo", "SharedNot.release_twice", "SharedNot.stays_let_go")
    def test_release(self):
        lx = Lexomorph("ana")
        lx.say("I am kind. They say I am not kind.")
        C, E, A = lx.cells["kind"].state
        self.assertTrue(lx.release("kind"))
        self.assertEqual(lx.cells["kind"].state, (0.0, E, A))
        self.assertFalse(lx.release("kind"))
        self.assertEqual(lx.cells["kind"].state, (0.0, E, A))
        lx.live(200.0)
        self.assertEqual(lx.cells["kind"].state[0], 0.0)
        self.assertEqual(lx.outcomes()["kind"], "vanature")
class Bridge(unittest.TestCase):
    """lean/Bridge.lean against bridge.py and dynamics.py: the shared mirror."""

    def points(self, n: int = 300, seed: int = 5):
        rnd = random.Random(seed)
        for _ in range(n):
            yield complex(rnd.uniform(-5, 5), rnd.uniform(-40, 40))
            yield complex(0.5, rnd.uniform(-40, 40))

    @proves("Bridge.mirror_fixed_iff")
    def test_mirror_fixed_iff(self):
        for s in self.points():
            self.assertEqual(mirror(s) == s, s.real == 0.5, s)

    @proves("Bridge.mirror_mirror")
    def test_mirror_mirror(self):
        for s in self.points():
            self.assertAlmostEqual(abs(mirror(mirror(s)) - s), 0.0, delta=1e-12)

    @proves("Bridge.rh_iff_mirror")
    def test_zeros_rest_under_the_mirror(self):
        # the first zeros of zeta, found by the engine's own zeta, rest under the mirror
        for t in FIRST_ZEROS:
            for s in (complex(0.5, t), complex(0.5, -t)):
                self.assertLess(abs(riemann_zeta(s)), 1e-9, s)
                self.assertEqual(mirror(s), s)
                # just off the line (or just above) it is not a zero
                self.assertGreater(abs(riemann_zeta(s + 0.05)), 1e-3, s)
                self.assertGreater(abs(riemann_zeta(s + 0.05j)), 1e-3, s)
        # the trivial zeros are zeros, but not on the line: the hypothesis leaves them out
        for n in (1, 2, 3):
            s = complex(-2 * n, 0)
            self.assertLess(abs(riemann_zeta(s)), 1e-6, s)
            self.assertNotEqual(mirror(s), s)

    @proves("Bridge.zeta_reflect")
    def test_zeta_reflect(self):
        for t in FIRST_ZEROS:
            s = complex(0.5, t)
            self.assertLess(abs(riemann_zeta(1 - s)), 1e-9, s)

    @proves("Bridge.level_reflect", "Bridge.level_conj", "Bridge.level_mirror_root")
    def test_level_symmetry(self):
        rnd = random.Random(8)
        for p, lam in draws():
            E = complex(rnd.uniform(-3, 3), rnd.uniform(-3, 3))
            scale = 1 + p.delta * (1 + abs(E)) ** 2 + p.beta * lam
            self.assertAlmostEqual(abs(level(p, lam, 1 - E) - level(p, lam, E)), 0.0, delta=1e-12 * scale)
            self.assertAlmostEqual(abs(level(p, lam, E.conjugate()) - level(p, lam, E).conjugate()), 0.0,
                                   delta=1e-12 * scale)
            for r in letgo_levels(p, lam):
                self.assertAlmostEqual(abs(level(p, lam, mirror(r))), 0.0, delta=1e-9 * scale)

    @proves("Bridge.level_on_line", "Bridge.level_rh")
    def test_level_on_line(self):
        past = 0
        for p, lam in draws(400):
            if not lam > line_force(p) * (1 + 1e-9):
                continue
            past += 1
            self.assertIsNone(vanature_roots(p, lam))  # no real let-go level: the engine agrees
            for r in letgo_levels(p, lam):
                self.assertAlmostEqual(abs(level(p, lam, r)), 0.0, delta=1e-9 * (1 + p.beta * lam))
                self.assertEqual(r.real, 0.5)
                self.assertAlmostEqual(abs(mirror(r) - r), 0.0, delta=1e-12)
        self.assertGreater(past, 10)

    @proves("Bridge.lambda_c_le_quarter")
    def test_lambda_c_le_quarter(self):
        for p, _ in draws(400):
            self.assertLessEqual(lambda_c(p), line_force(p) * (1 + 1e-12))


class Regions(unittest.TestCase):
    """lean/Regions.lean against in_return_r1, in_return_r2, in_no_return, lambda_c,
    vanature_roots, t_eps_a_posteriori and simulate in dynamics.py."""

    def states(self, n=20000, seed=71):
        rnd = random.Random(seed)
        for _ in range(n):
            p = Params(*(rnd.uniform(0.05, 10) for _ in range(5)))
            yield rnd, p, rnd.uniform(1e-3, 2), (rnd.uniform(0, 1), rnd.uniform(0, 1), rnd.uniform(0, 1))

    @proves("Regions.e_rate")
    def test_e_rate(self):
        for rnd, p, lam, s in self.states(3000):
            amin = rnd.uniform(0, s[2])
            self.assertLessEqual(rhs(p, s, lam)[1], -(p.beta * lam - p.delta * (1 - amin)) * s[1] + 1e-12)

    @proves("Regions.r1_E_falls", "Regions.r2_E_holds", "Regions.r2_A_rises",
            "Regions.v_C_falls", "Regions.v_E_grows")
    def test_regions(self):
        seen = {"r1": 0, "r2": 0, "v": 0}
        for rnd, p, lam, s in self.states():
            d = rhs(p, s, lam)
            if in_return_r1(p, s, lam) and s[1] > 0:
                seen["r1"] += 1
                self.assertLess(d[1], 0)
            if in_return_r2(p, s, lam):
                seen["r2"] += 1
                self.assertLessEqual(d[1], 1e-15)
                self.assertGreaterEqual(d[2], 0)
            if in_no_return(p, s, lam):
                seen["v"] += 1
                self.assertLess(d[0], 0)
                self.assertGreaterEqual(d[1], -1e-15)
        self.assertTrue(all(v >= 20 for v in seen.values()), seen)

    @proves("Regions.letgo_needs_quarter", "Regions.letgo_level_root")
    def test_letgo_levels(self):
        for p, lam in draws():
            roots = vanature_roots(p, lam)
            self.assertEqual(roots is None, 4 * p.beta * lam > p.delta)
            if roots is not None:
                upper = (1 + math.sqrt(1 - 4 * p.beta * lam / p.delta)) / 2
                self.assertAlmostEqual(roots[1], upper, places=12)
                for E in roots:
                    self.assertAlmostEqual(p.delta * E * (1 - E), p.beta * lam, places=9)

    @proves("Regions.letgo_trap_small_alpha")
    def test_letgo_trap_small_alpha(self):
        rnd = random.Random(72)
        for _ in range(300):
            g = rnd.uniform(0.05, 20)
            p = Params(rnd.uniform(0.01, g), rnd.uniform(0.05, 40), g, rnd.uniform(0.05, 40), rnd.uniform(0.05, 10))
            self.assertAlmostEqual(lambda_c(p), p.delta / (4 * p.beta), places=12)
            lam = rnd.uniform(0, 1) * p.delta / (4 * p.beta)
            roots = vanature_roots(p, lam)
            E2 = roots[1]
            self.assertLessEqual(p.alpha * (1 - E2) - p.gamma * E2, 1e-12)

    @proves("Regions.decay", "Regions.e_decay", "Regions.t_eps_bound", "Regions.t_eps_a_posteriori",
            "Return.t_eps_bound")
    def test_t_eps(self):
        rnd = random.Random(73)
        eps, done = 1e-3, 0
        while done < 40:
            p = Params(*(rnd.uniform(0.5, 6) for _ in range(5)))
            lam = rnd.uniform(0.05, 1)
            s0 = (rnd.uniform(0.3, 1), rnd.uniform(0.05, 0.6), rnd.uniform(0.5, 1))
            tr = simulate(p, s0, lam, 60.0)
            amin = min(s[2] for s in tr.states)
            r = p.beta * lam - p.delta * (1 - amin)
            if r <= 0:
                continue
            done += 1
            for t, s in zip(tr.t, tr.states):
                self.assertLessEqual(s[1], s0[1] * math.exp(-r * t) * (1 + 1e-6) + 1e-12)
            bound = t_eps_a_posteriori(p, lam, s0[1], amin, eps)
            self.assertAlmostEqual(bound, max(0.0, math.log(s0[1] / eps)) / r, places=12)
            for t, s in zip(tr.t, tr.states):
                if t >= bound:
                    self.assertLessEqual(s[1], eps * (1 + 1e-6))


class Return(unittest.TestCase):
    """lean/Return.lean against in_return_r1, rhs and simulate in dynamics.py."""

    def starts(self, n=40, seed=81):
        """R1 starts (A > 0) with the file's sizes m1, m2, K2, s2 and Settle's region."""
        rnd = random.Random(seed)
        found = 0
        while found < n:
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = rnd.uniform(0.05, 2)
            s0 = (rnd.uniform(0.01, 1), rnd.uniform(0, 1), rnd.uniform(0.01, 1))
            if not in_return_r1(p, s0, lam):
                continue
            mx, mhi = max(1 - s0[2], s0[1]), min(1.0, p.beta * lam / p.delta)
            m2 = (mx + mhi) / 2
            m1 = (s0[1] + m2) / 2
            r2 = p.beta * lam - p.delta * m2
            K2 = max(1.0, 2 * p.eta / r2)
            s2 = 0.99 * min(p.eta, p.eta / K2)
            c, m = 0.5, min(0.5, m2)
            e = min(0.25, 0.5 * p.alpha * (1 - m) * (1 - c) / p.gamma)
            r = p.beta * lam - p.delta * m
            region = (c, e, m, min(p.alpha * (1 - m) * c, r / 2, p.eta), 2 * p.gamma / r)
            found += 1
            yield p, lam, s0, m1, m2, K2, s2, region

    @proves("Return.r1_box", "Return.c_stays_pos")
    def test_box_and_floor(self):
        for p, lam, s0, m1, m2, K2, s2, _ in self.starts():
            tr = simulate(p, s0, lam, 60.0)
            for t, (C, E, A) in zip(tr.t, tr.states):
                self.assertLess(E, m1 + 1e-9)
                self.assertGreater(A, 1 - m2 - 1e-9)
                self.assertGreaterEqual(C, s0[0] * math.exp(-p.gamma * t) * (1 - 1e-6))

    @proves("Return.w2_decay", "Return.eventually_below", "Return.late_small")
    def test_w2_decay(self):
        for p, lam, s0, m1, m2, K2, s2, _ in self.starts():
            tr = simulate(p, s0, lam, 60.0)
            w0 = (1 - s0[2]) + K2 * s0[1]
            for t, (C, E, A) in zip(tr.t, tr.states):
                self.assertLessEqual((1 - A) + K2 * E, w0 * math.exp(-s2 * t) * (1 + 1e-6) + 1e-8)
            # the time the file picks: W0 / (s2 eps) is late enough for any eps
            eps = 1e-3
            T = w0 / (s2 * eps)
            self.assertLess(w0 * math.exp(-s2 * T), eps)

    @proves("Return.shift_deriv")
    def test_shift(self):
        for p, lam, s0, *_ in self.starts(10):
            whole = simulate(p, s0, lam, 20.0).final
            half = simulate(p, simulate(p, s0, lam, 10.0).final, lam, 10.0).final
            for a, b in zip(whole, half):
                self.assertAlmostEqual(a, b, places=6)

    @proves("Return.shift_cont")
    def test_shift_cont(self):
        # a path moved on in time has no jumps: small time steps give small state steps
        for p, lam, s0, *_ in self.starts(5):
            a = simulate(p, s0, lam, 3.0).final
            for h in (1e-2, 1e-3, 1e-4):
                b = simulate(p, s0, lam, 3.0 + h).final
                self.assertLess(max(abs(x - y) for x, y in zip(a, b)), 50 * h)

    def r2_starts(self, n=40, seed=91):
        """Starts strictly inside R2 that are not in R1, with the R1 sizes the file needs."""
        rnd = random.Random(seed)
        found = 0
        while found < n:
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = rnd.uniform(0.05, 2)
            C, E, A = rnd.uniform(0.05, 1), rnd.uniform(0, 1), rnd.uniform(0, 1)
            g = (C - E, p.alpha * A * (1 - E) - p.gamma * E, p.beta * lam - p.delta * (1 - A) * (1 - E))
            if min(g) <= 0 or in_return_r1(p, (C, E, A), lam):
                continue
            found += 1
            yield p, lam, (C, E, A)

    @proves("Return.walls2", "Return.stays_pos_upto", "Return.first_exit3", "Return.r2_stays")
    def test_r2_stays(self):
        for p, lam, s0 in self.r2_starts():
            tr = simulate(p, s0, lam, 200.0)
            for C, E, A in tr.states:
                self.assertTrue(E <= 1 and A >= 0)
                self.assertGreater(C - E, 0)
                self.assertGreater(p.alpha * A * (1 - E) - p.gamma * E, 0)
                self.assertGreater(p.beta * lam - p.delta * (1 - A) * (1 - E), 0)

    @proves("Return.r2_reaches_asis")
    def test_r2_reaches_asis(self):
        for p, lam, s0 in self.r2_starts():
            tr = simulate(p, s0, lam, 4000.0)
            self.assertEqual(classify(tr.final, tol=1e-3), "asis")
            # wholeness returns at rate eta, and the path reaches R1
            for t, (C, E, A) in zip(tr.t, tr.states):
                self.assertLessEqual(1 - A, (1 - s0[2]) * math.exp(-p.eta * t) * (1 + 1e-6) + 1e-8)
            self.assertTrue(any(in_return_r1(p, st, lam) for st in tr.states))

    @proves("Return.r1_reaches_asis")
    def test_r1_reaches_asis(self):
        for p, lam, s0, m1, m2, K2, s2, (c, e, m, s, K) in self.starts():
            tr = simulate(p, s0, lam, 4000.0)
            self.assertEqual(classify(tr.final, tol=1e-3), "asis")
            k = next(i for i, (C, E, A) in enumerate(tr.states)
                     if C > c and E < e and A > 1 - m
                     and all(E2 < e and A2 > 1 - m for _, E2, A2 in tr.states[i:]))
            T = tr.t[k]
            W = lambda st: (1 - st[0]) + K * st[1] + (1 - st[2])
            for t, st in zip(tr.t[k:], tr.states[k:]):
                self.assertLessEqual(W(st), W(tr.states[k]) * math.exp(-s * (t - T)) * (1 + 1e-6) + 1e-8)


    def sizes(self, p, lam):
        """The sizes sizes_exist builds, exactly as in the Lean proof."""
        L = p.beta * lam
        m2 = L / (L + p.delta)
        x = 2 * p.eta / (L - p.delta * m2)
        K2, s2 = 1 + x, p.eta / (2 * (1 + x))
        c, m, e = 0.5, m2 / 2, p.alpha / (8 * (p.alpha + p.gamma))
        r = L - p.delta * m
        K = 2 * p.gamma / r
        s = min(p.alpha * (1 - m) * c, r / 2, p.eta)
        return m2 / 2, m2, K2, s2, c, e, m, s, K

    @proves("Return.sizes_exist")
    def test_sizes_exist(self):
        rnd = random.Random(101)
        for _ in range(500):
            p = Params(*(rnd.uniform(0.05, 30) for _ in range(5)))
            lam = rnd.choice([1e-4, rnd.uniform(1e-3, 3)])
            L = p.beta * lam
            m1, m2, K2, s2, c, e, m, s, K = self.sizes(p, lam)
            self.assertTrue(0 < m1 < m2 <= 1 and p.delta * m2 < L)
            self.assertTrue(K2 >= 1 and 2 * p.eta <= K2 * (L - p.delta * m2) * (1 + 1e-12))
            self.assertTrue(0 < s2 <= p.eta and s2 * K2 <= p.eta * (1 + 1e-12))
            self.assertTrue(0 < e < c < 1 and 0 < m <= 1 and p.delta * m < L)
            self.assertLess(p.gamma * e, p.alpha * (1 - m) * (1 - c))
            self.assertTrue(K >= 0 and math.isclose(K * (L - p.delta * m), 2 * p.gamma, rel_tol=1e-9))
            self.assertTrue(0 < s <= p.alpha * (1 - m) * c and 2 * s <= L - p.delta * m and s <= p.eta)

    @proves("Return.kick_absorbed")
    def test_kick_absorbed(self):
        rnd = random.Random(111)
        for _ in range(30):
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = rnd.uniform(0.05, 2)
            Ek = rnd.uniform(0, 0.98) * p.alpha / (p.alpha + p.gamma)
            self.assertTrue(kick_absorbed(p, Ek))
            s0 = (1.0, Ek, 1.0)
            # the kick lands strictly inside R2, so r2_reaches_asis applies
            g = (1 - Ek, p.alpha * (1 - Ek) - p.gamma * Ek, p.beta * lam)
            self.assertGreater(min(g), 0)
            tr = simulate(p, s0, lam, 4000.0)
            self.assertEqual(classify(tr.final, tol=1e-3), "asis")
        # and kick_absorbed says no exactly at and above alpha/(alpha+gamma)
        p = Params(1, 1, 3, 4, 1)
        edge = p.alpha / (p.alpha + p.gamma)
        self.assertFalse(kick_absorbed(p, edge))
        self.assertTrue(kick_absorbed(p, edge * (1 - 1e-9)))


    def edge_starts(self, n=30, seed=121):
        """Representable starts at or just inside R2's force edge, with E < C and
        alpha A (1 - E) > gamma E. The exact edge is generally not a float."""
        rnd = random.Random(seed)
        found = 0
        while found < n:
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = rnd.uniform(0.05, 2)
            E = rnd.uniform(0, 0.9)
            edge = 1 - Fraction(p.beta) * Fraction(lam) / (Fraction(p.delta) * (1 - Fraction(E)))
            A = float(edge)
            if Fraction(A) < edge:  # round toward the inside of the weak force inequality
                A = math.nextafter(A, math.inf)
            C = rnd.uniform(E, 1)
            if not (0 <= A <= 1) or C - E <= 1e-3 or p.alpha * A * (1 - E) - p.gamma * E <= 1e-3:
                continue
            found += 1
            yield p, lam, (C, E, A)

    @proves("Return.edge_moves_in", "Return.r2_closed_reaches_asis")
    def test_r2_edge(self):
        # Keep a truly exact edge case in addition to the rounded random samples.
        exact_edge = [(Params(1, 1, 1, 4, 1), .75, (.5, .25, .75))]
        for p, lam, s0 in itertools.chain(exact_edge, self.edge_starts()):
            C, E, A = s0
            self.assertTrue(in_return_r2(p, s0, lam))
            # at the exact edge the force margin's rate is eta beta lam > 0;
            # the random samples are at most one float inward.
            dC, dE, dA = rhs(p, s0, lam)
            rate = p.delta * dA * (1 - E) + p.delta * (1 - A) * dE
            self.assertAlmostEqual(rate, p.eta * p.beta * lam, delta=1e-9 * (1 + p.eta * p.beta * lam))
            tr = simulate(p, s0, lam, 4000.0)
            self.assertEqual(classify(tr.final, tol=1e-3), "asis")
            # a moment later it is strictly inside R2
            k = next(i for i, t in enumerate(tr.t) if t > 0)
            C1, E1, A1 = tr.states[k]
            self.assertGreater(p.beta * lam - p.delta * (1 - A1) * (1 - E1), 0)

    def r1_starts(self, n=40, seed=131):
        rnd = random.Random(seed)
        found = 0
        while found < n:
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = rnd.uniform(0.05, 2)
            s0 = (rnd.uniform(0, 1), rnd.uniform(0.01, 0.99), rnd.uniform(0.01, 1))
            M = max(1 - s0[2], s0[1])
            if p.delta * M >= p.beta * lam:
                continue
            found += 1
            yield p, lam, s0, M

    @proves("Return.apriori_box", "Return.e_decay_a_priori", "Return.t_eps_a_priori")
    def test_apriori(self):
        eps = 1e-3
        for p, lam, s0, M in self.r1_starts():
            tr = simulate(p, s0, lam, 200.0)
            r = p.beta * lam - p.delta * M
            bound = t_eps_a_priori(p, lam, s0[1], s0[2], eps)
            self.assertAlmostEqual(bound, max(0.0, math.log(s0[1] / eps)) / r, places=12)
            for t, (C, E, A) in zip(tr.t, tr.states):
                self.assertLessEqual(E, s0[1] * (1 + 1e-9) + 1e-12)
                self.assertGreaterEqual(A, 1 - M - 1e-9)
                self.assertLessEqual(E, s0[1] * math.exp(-r * t) * (1 + 1e-6) + 1e-12)
                if t >= bound:
                    self.assertLessEqual(E, eps * (1 + 1e-6))
        # A itself can fall below A(0) (E above C at the start): the box needs 1 - M, not A(0)
        p = Params(1, 1, 1, 1, 1)
        tr = simulate(p, (0.01, 0.2, 1.0), 2.0, 5.0)
        self.assertLess(min(s[2] for s in tr.states), 1.0)


    def quarter_sizes(self, p, lam, s0):
        """kappa, x, rho and M exactly as global_quarter builds them."""
        L = p.beta * lam
        kappa = (4 * L - p.delta) / (2 * p.delta + 2)
        x = p.eta * kappa / (1 + kappa)
        rho = min(x / 2, (L - p.delta * (1 + kappa) / 4) / 2)
        M = (1 - s0[2]) + (1 + kappa) * s0[1] + 1
        return kappa, x, rho, M

    @proves("Return.c_pos", "Return.quarter_box", "Return.global_quarter")
    def test_global_quarter(self):
        rnd = random.Random(141)
        for _ in range(40):
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = rnd.uniform(1.01, 3) * p.delta / (4 * p.beta)
            s0 = (rnd.uniform(1e-3, 1), rnd.uniform(0, 1), rnd.uniform(0, 1))
            kappa, x, rho, M = self.quarter_sizes(p, lam, s0)
            self.assertTrue(kappa > 0 and 0 < rho < x and rho < p.beta * lam - p.delta * (1 + kappa) / 4)
            tr = simulate(p, s0, lam, 4000.0)
            self.assertEqual(classify(tr.final, tol=1e-3), "asis")
            for t, (C, E, A) in zip(tr.t, tr.states):
                self.assertGreater(C, 0)
                bound = M * math.exp(-rho * t)
                self.assertLess(1 - A, bound * (1 + 1e-6) + 1e-9)
                self.assertLess((1 + kappa) * E, bound * (1 + 1e-6) + 1e-9)


    @proves("Return.walls_t", "Return.quarter_box_t", "Return.resolve", "Return.global_quarter_t")
    def test_global_quarter_moving_force(self):
        """A force that changes in time, lam(t) = lam0 (2 + sin 1.7 t) >= lam0, as in the
        paper's own check."""
        rnd = random.Random(151)
        for _ in range(30):
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam0 = rnd.uniform(1.01, 3) * p.delta / (4 * p.beta)
            def lam(t, lam0=lam0):
                return lam0 * (2 + math.sin(1.7 * t))
            s0 = (rnd.uniform(1e-3, 1), rnd.uniform(0, 1), rnd.uniform(0, 1))
            kappa, x, rho, M = self.quarter_sizes(p, lam0, s0)
            tr = simulate(p, s0, lam, 400.0)
            self.assertEqual(classify(tr.final, tol=1e-3), "asis")
            for t, (C, E, A) in zip(tr.t, tr.states):
                self.assertTrue(0 <= E <= 1 and 0 < C <= 1 and 0 <= A <= 1)
                bound = M * math.exp(-rho * t)
                self.assertLess(1 - A, bound * (1 + 1e-6) + 1e-9)
                self.assertLess((1 + kappa) * E, bound * (1 + 1e-6) + 1e-9)


    @proves("Return.walls_halfline")
    def test_cube_invariance_halfline(self):
        # Exact rational face signs, checked independently of integration and clipping.
        pset = (Params(1, 1, 3, 4, 1), Params(5, 27, 1, 7, 1))
        grid = (Fraction(0), Fraction(1, 5), Fraction(1, 2), Fraction(1))
        for p in pset:
            for lam in (Fraction(0), Fraction(1, 3), Fraction(4)):
                for s in product(grid, repeat=3):
                    for x, dx in zip(s, rhs(p, s, lam)):
                        if x == 0:
                            self.assertGreaterEqual(dx, 0)
                        if x == 1:
                            self.assertLessEqual(dx, 0)

        # Force need only be defined on forward time, and can be zero, grow
        # without bound or be continuous without being differentiable at 0.
        def forward_force(kind):
            def force(t):
                if t < 0:
                    raise AssertionError("force evaluated before its domain")
                if kind == "sqrt":
                    return math.sqrt(t)
                if kind == "ramp":
                    return t / 4
                return 0.0
            return force

        starts = list(product((0., 1.), repeat=3)) + [(.2, .8, .3), (1., .4, 0.)]
        for p in pset:
            for kind in ("zero", "sqrt", "ramp"):
                for start in starts:
                    with self.subTest(params=p, force=kind, start=start):
                        tr = simulate(p, start, forward_force(kind), 4.)
                        self.assertAlmostEqual(tr.t[-1], 4.)
                        for state in tr.states:
                            self.assertTrue(all(0 <= x <= 1 for x in state))
        # Sampled output bounds are regression evidence only: the solver
        # can clip displayed coordinates and cannot prove exact invariance.


    @proves("Return.vanishing_input")
    def test_vanishing_input_tail(self):
        # Analytic nonnegative, nonmonotonic y with b = y' + k*y -> 0.
        # b need not have an exponential or integrable upper envelope.
        k = 2.0
        y = lambda t: (2 + math.sin(t)) / (1 + t)
        for eps in (0.5, 0.1, 0.02, 0.001):
            T = 2 * (3 * k + 1) / (k * eps)
            B = max(y(T) - eps / 2, 0)
            S = B / (k * (eps / 2))
            for u in (0, .01, .5, 2, 10, S, S + 100):
                t = T + u
                dy = math.cos(t) / (1 + t) - y(t) / (1 + t)
                b = dy + k * y(t)
                self.assertLessEqual(b, k * eps / 2)
                self.assertLessEqual(y(t), eps / 2 + B * math.exp(-k * u) + 1e-15)
                if u >= S:
                    self.assertLess(y(t), eps)

    @proves("Return.c_pos_cube", "Return.a_of_external_decay",
            "Return.resolve_external_decay_cube", "Return.external_decay")
    def test_external_activation_decay(self):
        # Numerical mirrors, not proof of an asymptotic or universal result.
        p = Params(1, 1, 1, 1, 1)
        cases = [
            ((1, .25, 1), lambda t: 1 / (1 + t), 2000),
            ((.5, .25, 0), lambda t: min(t, 1) * (2 + .5 * math.sin(t)), 60),
            ((1e-6, 0, 0), lambda t: t * t, 60),
        ]
        for i, (start, force, horizon) in enumerate(cases):
            with self.subTest(case=i):
                tr = simulate(p, start, force, horizon)
                for t, (c, e, a) in zip(tr.t, tr.states):
                    self.assertTrue(0 < c <= 1 and 0 <= e <= 1 and 0 <= a <= 1)
                    dc, _, da = rhs(p, (c, e, a), force(t))
                    self.assertGreaterEqual(dc, -p.gamma * c - 1e-12)
                    self.assertLessEqual(-da, -p.eta * (1-a) + p.eta * e + 1e-12)
                    w = 1 / c - 1
                    expected = -(p.alpha * a - p.gamma * e) * w + p.gamma * e
                    self.assertTrue(math.isclose(-dc / c**2, expected,
                                                 rel_tol=1e-9, abs_tol=1e-9))
                    if i == 0:
                        self.assertAlmostEqual(e, .25 / (1 + t), delta=1e-8)
                self.assertEqual(classify(tr.final, tol=1e-3), "asis")
                if i == 1:
                    self.assertGreater(max(s[1] for s in tr.states), start[1])
        # Exact zero is invariant even if E is already zero.
        tr = simulate(p, (0, 0, 1), lambda t: t*t, 30)
        self.assertEqual(tr.final, (0, 0, 1))

    def test_force_decay_is_not_activation_decay(self):
        # Astra:S4.2-01, analytic boundary result; this samples its inequalities.
        p = Params(1, 1, 4, 1, 1)
        tr = simulate(p, (1, 1, 1), lambda t: math.exp(-t), 60)
        for t, (c, e, a) in zip(tr.t, tr.states):
            self.assertGreaterEqual(e + 1e-10, math.exp(-(1 - math.exp(-t))))
            self.assertLessEqual(c, math.exp(-(4 / math.e - 1) * t) + 1e-10)
            dc, de, _ = rhs(p, (c, e, a), math.exp(-t))
            self.assertGreaterEqual(de, -math.exp(-t) * e - 1e-12)
            self.assertLessEqual(dc, (1 - 4 / math.e) * c + 1e-12)
        self.assertGreaterEqual(tr.final[1], 1 / math.e)
        self.assertLess(tr.final[0], 1e-12)


    @proves("Return.critical_q_bounds", "Return.critical_c_rate", "Return.critical_wall_push")
    def test_critical_wall_inequalities(self):
        # Exact rational pointwise checks, including all simultaneous faces.
        p = Params(1, 1, 3, 4, 1)
        self.assertEqual(lambda_c(p), 1)
        half = Fraction(1, 2)
        for t in (Fraction(0), Fraction(1, 10), Fraction(1), Fraction(10), Fraction(4000)):
            q = 1 / (10 + 4 * t)
            self.assertTrue(0 < q <= Fraction(1, 10))
            self.assertEqual((10 + 4 * t) * q, 1)
            for c in (0, q**2 / 2, q**2):
                for e in (half + q, (half + q + 1) / 2, 1):
                    for a in (0, (half - q) / 2, half - q):
                        dc, de, da = rhs(p, (c, e, a), 1)
                        self.assertLessEqual(dc, (-1 - 4*q) * c)
                        if c == q**2:
                            self.assertLess(dc, -8*q**3)
                        if e == half + q:
                            self.assertGreater(de, -4*q**2)
                        if a == half - q:
                            self.assertLess(da, 4*q**2)
                        self.assertLessEqual(4*c + (10 + 4*t)*dc, -(10 + 4*t)*c)

    @proves("Return.barrier3_closed_strict", "Return.critical_region", "Return.critical_boundary")
    def test_critical_boundary_log_checkpoints(self):
        # The three margins start at equality. Check the exact expression in
        # log coordinates at sampled times, even after displayed C underflows.
        p = Params(1, 1, 3, 4, 1)
        start = (0.01, 0.6, 0.4)
        t = 0.
        cp = start
        for end in (0.001, .01, .1, 1, 10, 50, 100, 400, 800, 1600, 4000):
            tr = simulate(p, cp, 1, end - t, rtol=1e-11)
            self.assertAlmostEqual(tr.t[-1], end-t)
            cp = tr.checkpoint
            t = end
            q = 1 / (10 + 4*t)
            c, e, a = cp.state
            self.assertIsNotNone(cp.log_c)
            self.assertLessEqual(cp.log_c, 2*math.log(q) + 1e-9)
            self.assertLessEqual(cp.log_c, -t-math.log(100+40*t) + 1e-9)
            self.assertGreaterEqual(e, .5+q-1e-9)
            self.assertLessEqual(a, .5-q+1e-9)
        self.assertEqual(cp.state[0], 0.)
        self.assertIsNotNone(cp.log_c)

    @proves("Threshold.critical_boundary_claim006")
    def test_claim006_exact_critical_path(self):
        # Numerical mirror of the combined mathematical statement, not its proof.
        p = Params(1, 1, 3, 4, 1)
        self.assertLess(p.alpha, p.gamma)
        self.assertEqual(critical_force_exact(p), Fraction(1))
        self.assertEqual(threshold_relation(p, 1), 0)
        start = (0.01, 0.6, 0.4)
        tr = simulate(p, start, 1, 100, rtol=1e-11)
        for actual, expected in zip(tr.states[0], start):
            self.assertAlmostEqual(actual, expected, places=14)
        self.assertAlmostEqual(tr.t[-1], 100)
        for t, (c, e, a) in zip(tr.t, tr.states):
            self.assertTrue(0 < c <= 1)
            self.assertTrue(0 <= e <= 1 and 0 <= a <= 1)
            self.assertLessEqual(math.log(c), -t - math.log(100 + 40*t) + 1e-9)
        self.assertLess(tr.final[0], 1e-40)
        self.assertGreater(tr.final[1], 0.5)
        self.assertNotEqual(tr.final, ASIS)

    @proves("Return.corner_box")
    def test_corner_box(self):
        rnd = random.Random(161)
        done = 0
        while done < 40:
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = rnd.uniform(0.01, 2)
            c, e, a = rnd.uniform(0.01, 0.99), rnd.uniform(0.01, 1), rnd.uniform(0, 1)
            if not (p.gamma * e < p.alpha * a * (1 - c) and p.delta * (1 - a) * (1 - e) < p.beta * lam
                    and a + max(e - c, 0) < 1):
                continue
            s0 = (rnd.uniform(c, 1), rnd.uniform(0, e), rnd.uniform(a, 1))
            if not (s0[0] > c and s0[1] < e and s0[2] > a):
                continue
            done += 1
            tr = simulate(p, s0, lam, 100.0)
            for C, E, A in tr.states:
                self.assertTrue(C > c - 1e-9 and E < e + 1e-9 and A > a - 1e-9)


    @proves("Return.no_limit_box")
    def test_no_limit_box(self):
        """Above lambda_c no (c, e, a) with e > 0 meets the three resting inequalities;
        at or below it some do (the Eclipse rests, or let go's upper level)."""
        rnd = random.Random(171)
        for _ in range(300):
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = lambda_c(p) * rnd.uniform(1.001, 3)
            L = p.beta * lam
            self.assertLess(p.delta * p.alpha * p.gamma, L * (p.alpha + p.gamma) ** 2)
            if p.alpha <= p.gamma:
                self.assertLess(p.delta, 4 * L)
            for _ in range(200):
                c, e, a = rnd.uniform(0, 1), rnd.uniform(1e-6, 1), rnd.uniform(0, 1)
                ok = (p.alpha * a * (1 - c) <= p.gamma * e and L <= p.delta * (1 - a) * (1 - e)
                      and 1 - a <= max(e - c, 0))
                self.assertFalse(ok, (p, lam, c, e, a))
        # below lambda_c the Eclipse is such a point, so the condition is needed
        p = Params(4, 1, 1, 8, 1)
        lam = 0.9 * lambda_c(p)
        found = [q for q in eclipse_equilibria(p, lam) if q[1] > 0]
        self.assertTrue(found)

    @proves("Return.e_down", "Return.c_up", "Return.a_up", "Return.global_between")
    def test_global_between(self):
        """alpha > gamma and lambda_c < lam <= delta/(4 beta): every start with C > 0 ends at Asis."""
        rnd = random.Random(181)
        done = 0
        while done < 30:
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            if p.alpha <= 1.2 * p.gamma:
                continue
            lo, hi = lambda_c(p), p.delta / (4 * p.beta)
            lam = lo + rnd.uniform(0.15, 1.0) * (hi - lo)
            s0 = (rnd.uniform(1e-3, 1), rnd.uniform(0, 1), rnd.uniform(0, 1))
            done += 1
            tr = simulate(p, s0, lam, 6000.0)
            self.assertEqual(classify(tr.final, tol=1e-3), "asis", (p, lam, s0))
            for C, E, A in tr.states:
                self.assertTrue(0 < C <= 1 and 0 <= E <= 1 and 0 <= A <= 1)


    def v_starts(self, n, seed):
        rnd = random.Random(seed)
        found = 0
        while found < n:
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = lambda_c(p) * rnd.uniform(0.02, 0.98)
            s = (rnd.uniform(1e-3, 0.5), rnd.uniform(0.3, 1), rnd.uniform(0, 1))
            if not in_no_return(p, s, lam):
                continue
            found += 1
            yield p, lam, s

    @proves("Return.barrier3_weak", "Return.no_return_box", "Return.no_return_decay")
    def test_no_return_box(self):
        """Proposition 3 (b): from a (V) state, or any state below it, the path stays in
        the box {C <= c, E >= e, A <= a0} and C(t) <= C(0) e^(-(gamma e - alpha a0) t)."""
        rnd = random.Random(191)
        for p, lam, (c, e, A) in self.v_starts(40, 191):
            a0 = max(A, 1 - e + c)
            rate = p.gamma * e - p.alpha * a0
            self.assertGreater(rate, 0)
            for s0 in [(c, e, A), (rnd.uniform(1e-4, c), rnd.uniform(e, 1), rnd.uniform(0, A))]:
                tr = simulate(p, s0, lam, 60.0)
                for t, (C, E, A_) in zip(tr.t, tr.states):
                    self.assertLessEqual(C, c * (1 + 1e-9) + 1e-12)
                    self.assertGreaterEqual(E, e * (1 - 1e-9) - 1e-12)
                    self.assertLessEqual(A_, a0 + 1e-9)
                    self.assertLessEqual(C, s0[0] * math.exp(-rate * t) * (1 + 1e-6) + 1e-12)

    @proves("Return.v_needs_low_force", "Return.v_exists")
    def test_v_exists(self):
        """(V) states with C > 0 exist exactly when lam < lambda_c."""
        rnd = random.Random(201)
        for _ in range(300):
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lc = lambda_c(p)
            lam = lc * rnd.uniform(1.0, 3)
            for _ in range(200):
                s = (rnd.uniform(1e-6, 1), rnd.uniform(0, 1), rnd.uniform(0, 1))
                self.assertFalse(in_no_return(p, s, lam))
            # below lambda_c: the proof's own witness is a (V) state
            lam = lc * rnd.uniform(0.02, 0.98)
            s_ = p.alpha + p.gamma
            e0 = p.alpha / s_ if p.gamma < p.alpha else 0.5
            gap = p.delta * e0 * (1 - e0) - p.beta * lam
            self.assertGreater(gap, 0)
            tau = min(gap / (2 * p.delta + 1), (1 - e0) / 4)
            w = (tau, e0 + 2 * tau, 1 - (e0 + 2 * tau) + tau)
            self.assertTrue(in_no_return(p, w, lam), (p, lam, w))

    @proves("Return.no_relapse")
    def test_no_relapse(self):
        rnd = random.Random(211)
        for _ in range(40):
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = lambda_c(p) * rnd.uniform(0.001, 0.99)
            self.assertTrue(in_return_r2(p, ASIS, lam))
            tr = simulate(p, ASIS, lam, 50.0)
            for C, E, A in tr.states:
                self.assertAlmostEqual(C, 1.0, places=12)
                self.assertEqual(E, 0.0)
                self.assertAlmostEqual(A, 1.0, places=12)

    @proves("Return.kamke_C", "Return.kamke_E", "Return.kamke_A", "Return.order_kept", "Return.above_reaches_asis")
    def test_order_kept(self):
        """Kamke: two starts in order (C up, E down, A up) stay in order, at any force,
        and a start above an R2 start reaches Asis."""
        rnd = random.Random(221)
        for _ in range(40):
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = lambda_c(p) * rnd.uniform(0.02, 2)
            x = (rnd.uniform(0, 1), rnd.uniform(0, 1), rnd.uniform(0, 1))
            y = (rnd.uniform(x[0], 1), rnd.uniform(0, x[1]), rnd.uniform(x[2], 1))
            for T in (0.5, 2.0, 8.0, 30.0):
                a, b = simulate(p, x, lam, T).final, simulate(p, y, lam, T).final
                self.assertLessEqual(a[0], b[0] + 1e-8)
                self.assertGreaterEqual(a[1], b[1] - 1e-8)
                self.assertLessEqual(a[2], b[2] + 1e-8)
        done = 0
        while done < 20:
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = lambda_c(p) * rnd.uniform(0.02, 0.98)
            x = (rnd.uniform(0.05, 1), rnd.uniform(0, 1), rnd.uniform(0, 1))
            if not in_return_r2(p, x, lam):
                continue
            y = (rnd.uniform(x[0], 1), rnd.uniform(0, x[1]), rnd.uniform(x[2], 1))
            done += 1
            self.assertEqual(classify(simulate(p, y, lam, 400.0).final, tol=1e-3), "asis")


class Certify(unittest.TestCase):
    """Certify.lean (one step of Algorithm 1) against make_stepper in certify.py."""

    def rand(self, rnd):
        p = Params(*(rnd.uniform(0, 8) for _ in range(5)))
        return p, rnd.uniform(0, 3)

    @staticmethod
    def cube(rnd):
        return (rnd.uniform(1e-3, 1), rnd.uniform(0, 1), rnd.uniform(0, 1))

    @staticmethod
    def gl(p, C, E, A):
        return p.alpha * A * (1 - C) - p.gamma * E

    @proves("Certify.exoC_eq", "Certify.log_rate")
    def test_log_rate(self):
        rnd = random.Random(301)
        for _ in range(20):
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam, s0 = rnd.uniform(0.01, 2), self.cube(rnd)
            a = simulate(p, s0, lam, 0.5).final
            b = simulate(p, s0, lam, 0.5 + 1e-6).final
            self.assertAlmostEqual(rhs(p, a, lam)[0], a[0] * self.gl(p, *a), places=12)
            self.assertAlmostEqual((math.log(b[0]) - math.log(a[0])) / 1e-6, self.gl(p, *a), places=3)

    @proves("Certify.exp_sub_le", "Certify.exp_lip", "Certify.c_lip", "Certify.lip2",
            "Certify.max0_lip")
    def test_small_lipschitz(self):
        rnd = random.Random(302)
        for _ in range(3000):
            x, y = -rnd.expovariate(0.5), -rnd.expovariate(0.5)
            self.assertLessEqual(abs(math.exp(x) - math.exp(y)), abs(x - y) + 1e-15)
            if y <= x:
                self.assertLessEqual(math.exp(x) - math.exp(y), x - y + 1e-15)
            C, C2 = rnd.uniform(1e-6, 1), rnd.uniform(1e-6, 1)
            self.assertLessEqual(abs(C - C2), abs(math.log(C) - math.log(C2)) + 1e-15)
            a, b, a2, b2 = (rnd.uniform(0, 1) for _ in range(4))
            self.assertLessEqual(abs(a * b - a2 * b2), abs(a - a2) + abs(b - b2) + 1e-15)
            u, v = rnd.uniform(-2, 2), rnd.uniform(-2, 2)
            self.assertLessEqual(abs(max(u, 0) - max(v, 0)), abs(u - v) + 1e-15)

    @proves("Certify.rate_bounds", "Certify.lip_l", "Certify.lip_E", "Certify.lip_A")
    def test_bounds_and_lipschitz(self):
        rnd = random.Random(303)
        for _ in range(3000):
            p, lam = self.rand(rnd)
            field, _ = make_stepper(p, lam, 0.01, 0.0)
            bl = p.beta * lam
            F = (p.alpha + p.gamma, bl + p.delta / 4, p.eta)
            L = ((p.alpha, p.gamma, p.alpha), (0.0, bl + p.delta, p.delta / 4), (p.eta,) * 3)
            s, s2 = self.cube(rnd), self.cube(rnd)
            y = (math.log(s[0]), s[1], s[2])
            y2 = (math.log(s2[0]), s2[1], s2[2])
            f, f2 = field(y), field(y2)
            for j in range(3):
                self.assertLessEqual(abs(f[j]), F[j] + 1e-12)
                bound = sum(L[j][k] * abs(y[k] - y2[k]) for k in range(3))
                self.assertLessEqual(abs(f[j] - f2[j]), bound + 1e-12)

    @proves("Certify.lin_bound", "Certify.mvt_le", "Certify.quad_bound")
    def test_calculus_bounds(self):
        rnd = random.Random(304)
        for _ in range(500):
            a, b, h = rnd.uniform(-2, 2), rnd.uniform(-2, 2), rnd.uniform(0, 2)
            # g = a t + b sin t: rate at most |a| + |b|
            g = lambda t: a * t + b * math.sin(t)
            self.assertLessEqual(abs(g(h) - g(0)), (abs(a) + abs(b)) * h + 1e-12)
            # rate -t^2 is never positive
            self.assertLessEqual(-h ** 3 / 3, 0.0)
            # u = (K/2) t^2 cos-like: u' = K t sin-ish stays within K t
            K = abs(a)
            u = lambda t: K * (t - math.sin(t))  # u' = K (1 - cos t) <= K t
            self.assertLessEqual(abs(u(h)), K * h * h / 2 + 1e-12)

    @proves("Certify.one_step")
    def test_one_step(self):
        rnd = random.Random(305)
        for _ in range(60):
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam, s0 = rnd.uniform(0.01, 2), self.cube(rnd)
            h = rnd.choice((1e-3, 1e-2, 5e-2))
            field, remainder = make_stepper(p, lam, h, 0.0)
            y0 = (math.log(s0[0]), s0[1], s0[2])
            f = field(y0)
            d = remainder(f)
            # the remainder is the file's Dl, DE, DA with rho = 0
            bl = p.beta * lam
            Gl = p.alpha * (p.alpha + p.gamma) + p.gamma * (bl + p.delta / 4) + p.alpha * p.eta
            GE = (bl + p.delta) * (bl + p.delta / 4) + p.delta / 4 * p.eta
            GA = p.eta * ((p.alpha + p.gamma) + (bl + p.delta / 4) + p.eta)
            M = (abs(f[0]) + h * Gl, abs(f[1]) + h * GE, abs(f[2]) + h * GA)
            mine = (h * h / 2 * (p.alpha * M[0] + p.gamma * M[1] + p.alpha * M[2]),
                    h * h / 2 * ((bl + p.delta) * M[1] + p.delta / 4 * M[2]),
                    h * h / 2 * p.eta * (M[0] + M[1] + M[2]))
            for a, b in zip(d, mine):
                self.assertAlmostEqual(a, b, delta=1e-15 + 1e-12 * abs(b))
            # an exact step stays within the remainder of the Euler step
            C, E, A = simulate(p, s0, lam, h).final
            y = (math.log(C), E, A)
            for i in range(3):
                self.assertLessEqual(abs(y[i] - y0[i] - h * f[i]), d[i] + 1e-9)



class Soundness(unittest.TestCase):
    """Soundness.lean (Theorem 4 (a)) against step_lo, step_hi and make_stepper in certify.py."""

    @staticmethod
    def cube(rnd):
        return (rnd.uniform(1e-2, 1), rnd.uniform(0, 1), rnd.uniform(0, 1))

    @proves("Soundness.lo_box", "Soundness.hi_box", "Soundness.rem_rho")
    def test_clips_and_rho(self):
        rnd = random.Random(401)
        for _ in range(2000):
            p = Params(*(rnd.uniform(0, 8) for _ in range(5)))
            lam, h, rho = rnd.uniform(0, 3), rnd.uniform(0, 0.2), rnd.uniform(0, 1e-3)
            field, rem = make_stepper(p, lam, h, rho)
            _, rem0 = make_stepper(p, lam, h, 0.0)
            s = self.cube(rnd)
            y = (math.log(s[0]), s[1], s[2])
            f = field(y)
            for a, b in zip(rem(f), rem0(f)):
                self.assertAlmostEqual(a - rho, b, delta=1e-12 * (1 + abs(b)))
            lo, hi = step_lo(y, f, rem(f), h), step_hi(y, f, rem(f), h)
            self.assertLessEqual(lo[1], 1.0)
            self.assertGreaterEqual(lo[2], 0.0)
            self.assertLessEqual(hi[0], 0.0)
            self.assertGreaterEqual(hi[1], 0.0)
            self.assertLessEqual(hi[2], 1.0)

    @proves("Soundness.one_lo", "Soundness.one_hi", "Soundness.enclosure")
    def test_enclosure(self):
        rnd = random.Random(402)
        for _ in range(12):
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam, s0, h = rnd.uniform(0.01, 2), self.cube(rnd), 0.01
            field, rem = make_stepper(p, lam, h, 1e-12)
            lo = hi = (math.log(s0[0]), s0[1], s0[2])
            for n in range(1, 41):
                lo = step_lo(lo, field(lo), rem(field(lo)), h)
                hi = step_hi(hi, field(hi), rem(field(hi)), h)
                C, E, A = simulate(p, s0, lam, n * h).final
                ell = math.log(C)
                self.assertLessEqual(lo[0], ell + 1e-9)
                self.assertLessEqual(ell, hi[0] + 1e-9)
                self.assertLessEqual(hi[1], E + 1e-9)
                self.assertLessEqual(E, lo[1] + 1e-9)
                self.assertLessEqual(lo[2], A + 1e-9)
                self.assertLessEqual(A, hi[2] + 1e-9)


    @proves("Soundness.sizes_for")
    def test_sizes_for(self):
        rnd = random.Random(403)
        for _ in range(2000):
            p = Params(*(rnd.uniform(0.1, 8) for _ in range(5)))
            m2 = rnd.uniform(1e-3, 1)
            lam = p.delta * m2 / p.beta * rnd.uniform(1.001, 3)
            bl = p.beta * lam
            x = 2 * p.eta / (bl - p.delta * m2)
            K2, s2 = 1 + x, p.eta / (2 * (1 + x))
            c, e, m = 0.5, p.alpha / (8 * (p.alpha + p.gamma)), m2 / 2
            K = 2 * p.gamma / (bl - p.delta * m)
            s = min(p.alpha * (1 - m) * c, (bl - p.delta * m) / 2, p.eta)
            self.assertLessEqual(2 * p.eta, K2 * (bl - p.delta * m2) + 1e-9)
            self.assertLessEqual(s2 * K2, p.eta + 1e-12)
            self.assertTrue(0 < e < c < 1 and 0 < m <= 1 and p.delta * m < bl)
            self.assertLess(p.gamma * e, p.alpha * (1 - m) * (1 - c))
            self.assertAlmostEqual(K * (bl - p.delta * m), 2 * p.gamma)
            self.assertTrue(0 < s and 2 * s <= bl - p.delta * m + 1e-12)

    @staticmethod
    def lyap(s, K):
        C, E, A = s
        return (1 - C) + K * E + (1 - A)

    @proves("Soundness.r1_point", "Soundness.r2_point", "Soundness.shifted",
            "Soundness.verdict_r1", "Soundness.verdict_r2", "Soundness.eps_box")
    def test_asis_verdicts(self):
        rnd = random.Random(404)
        seen = 0
        for _ in range(40):
            p = Params(*(rnd.uniform(0.5, 6) for _ in range(5)))
            lam, s0 = rnd.uniform(0.01, 2), self.cube(rnd)
            cert = certify(p, s0, lam, eps=1e-2, h=1e-2, n_max=3000)
            if cert.status != ASIS_STATUS or not math.isfinite(cert.t_box):
                continue
            seen += 1
            # the exact state is in the eps-box when the lower point is
            C, E, A = simulate(p, s0, lam, cert.t_box).final
            self.assertLessEqual(E, 1e-2 + 1e-7)
            self.assertLessEqual(1 - C, 1e-2 + 1e-7)
            self.assertLessEqual(1 - A, 1e-2 + 1e-7)
            # and it goes on to Asis
            C, E, A = simulate(p, s0, lam, cert.t_box + 200).final
            self.assertLess(max(1 - C, E, 1 - A), 1e-3)
        self.assertGreater(seen, 5)

    @proves("Soundness.v_point", "Soundness.verdict_v")
    def test_vanature_verdict(self):
        rnd = random.Random(405)
        seen = 0
        for _ in range(60):
            p = Params(rnd.uniform(0.2, 2), rnd.uniform(5, 30), rnd.uniform(1, 6),
                       rnd.uniform(4, 9), rnd.uniform(0.3, 3))
            lam = rnd.uniform(0.001, 0.05)
            s0 = (rnd.uniform(0.01, 0.3), rnd.uniform(0.5, 1), rnd.uniform(0, 1))
            cert = certify(p, s0, lam, h=1e-2, n_max=3000)
            if cert.status != VANATURE_STATUS:
                continue
            seen += 1
            a = simulate(p, s0, lam, cert.t_cert).final
            b = simulate(p, s0, lam, cert.t_cert + 50).final
            self.assertLessEqual(b[0], a[0] + 1e-9)
            self.assertLess(b[0], 1e-2)
        self.assertGreater(seen, 3)


    @proves("Soundness.first_touch_on", "Soundness.barrier3_on", "Soundness.barrier3_weak_on",
            "Soundness.order_kept_on", "Soundness.order_kept_two", "Soundness.c_pos_cube")
    def test_order_two_forces(self):
        rnd = random.Random(406)
        for _ in range(30):
            p = Params(*(rnd.uniform(0.3, 6) for _ in range(5)))
            l1 = rnd.uniform(0.01, 1.5)
            l2 = l1 + rnd.uniform(0, 1)
            a = self.cube(rnd)
            b = (rnd.uniform(a[0], 1), rnd.uniform(0, a[1]), rnd.uniform(a[2], 1))
            for t in (0.3, 1.0, 3.0):
                x, y = simulate(p, a, l1, t).final, simulate(p, b, l2, t).final
                self.assertGreater(x[0], 0)
                self.assertLessEqual(x[0], y[0] + 1e-8)
                self.assertLessEqual(y[1], x[1] + 1e-8)
                self.assertLessEqual(x[2], y[2] + 1e-8)

    @proves("Soundness.one_lo_t", "Soundness.one_hi_t", "Soundness.loT_box", "Soundness.hiT_box",
            "Soundness.enclosure_t")
    def test_enclosure_t(self):
        rnd = random.Random(407)
        for _ in range(10):
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            force = Sine(rnd.uniform(0.3, 1.5), rnd.uniform(0, 0.3), rnd.uniform(0.5, 4))
            s0, h = self.cube(rnd), 0.01
            lo = hi = (math.log(s0[0]), s0[1], s0[2])
            for n in range(40):
                f_lo, f_hi = force.bounds(n * h, n * h + h)
                field_lo, rem_lo = make_stepper(p, f_lo, h, 1e-12)
                field_hi, rem_hi = make_stepper(p, f_hi, h, 1e-12)
                lo = step_lo(lo, field_lo(lo), rem_lo(field_lo(lo)), h)
                hi = step_hi(hi, field_hi(hi), rem_hi(field_hi(hi)), h)
                C, E, A = simulate(p, s0, force, (n + 1) * h).final
                ell = math.log(C)
                self.assertTrue(lo[0] <= ell + 1e-9 <= hi[0] + 2e-9)
                self.assertTrue(hi[1] <= E + 1e-9 <= lo[1] + 2e-9)
                self.assertTrue(lo[2] <= A + 1e-9 <= hi[2] + 2e-9)

    @proves("Soundness.verdict_asis_t", "Soundness.verdict_floor_t", "Soundness.verdict_v_t",
            "Soundness.eps_box_t")
    def test_verdicts_t(self):
        rnd = random.Random(408)
        asis = van = 0
        for _ in range(40):
            p = Params(rnd.uniform(0.3, 3), rnd.uniform(5, 30), rnd.uniform(0.5, 6),
                       rnd.uniform(3, 9), rnd.uniform(0.3, 3))
            mean = rnd.choice([rnd.uniform(0.002, 0.03), rnd.uniform(0.3, 1.5)])
            force = Sine(mean, mean * rnd.uniform(0, 0.5), rnd.uniform(0.5, 4))
            s0 = self.cube(rnd)
            cert = certify(p, s0, force, eps=1e-2, h=1e-2, n_max=3000)
            if cert.status == ASIS_STATUS:
                asis += 1
                if math.isfinite(cert.t_box):
                    C, E, A = simulate(p, s0, force, cert.t_box).final
                    self.assertLessEqual(max(E, 1 - C, 1 - A), 1e-2 + 1e-7)
                C, E, A = simulate(p, s0, force, cert.t_cert + 400).final
                self.assertLess(max(E, 1 - C, 1 - A), 1e-2)
            elif cert.status == VANATURE_STATUS:
                van += 1
                a = simulate(p, s0, force, cert.t_cert).final
                b = simulate(p, s0, force, cert.t_cert + 50).final
                self.assertLessEqual(b[0], a[0] + 1e-9)
        self.assertGreater(asis, 3)
        self.assertGreater(van, 1)

class PathExists(unittest.TestCase):
    """PathExists.lean: every start in the cube has a path, built from the clamped field."""

    @staticmethod
    def cl(x):
        return max(0.0, min(1.0, x))

    def field(self, p, lam, s):
        """The clamped field flowF."""
        c, e, a = (self.cl(x) for x in s)
        return rhs(p, (c, e, a), lam)

    def rand_params(self, rnd):
        return Params(*(rnd.uniform(0, 8) for _ in range(5))), rnd.uniform(0, 3)

    @proves("PathExists.cl_mem", "PathExists.cl_of_mem", "PathExists.cl_of_neg",
            "PathExists.cl_of_gt", "PathExists.cl_lip", "PathExists.max0_lip")
    def test_clamp(self):
        rnd = random.Random(201)
        for _ in range(2000):
            x, y = rnd.uniform(-3, 4), rnd.uniform(-3, 4)
            self.assertTrue(0 <= self.cl(x) <= 1)
            if 0 <= x <= 1:
                self.assertEqual(self.cl(x), x)
            if x < 0:
                self.assertEqual(self.cl(x), 0)
            if x > 1:
                self.assertEqual(self.cl(x), 1)
            self.assertLessEqual(abs(self.cl(x) - self.cl(y)), abs(x - y) + 1e-15)
            self.assertLessEqual(abs(max(x, 0) - max(y, 0)), abs(x - y) + 1e-15)

    @proves("PathExists.lip2", "PathExists.lip3")
    def test_products(self):
        rnd = random.Random(202)
        for _ in range(2000):
            x, y, z, x2, y2, z2 = (rnd.uniform(0, 1) for _ in range(6))
            self.assertLessEqual(abs(x * y - x2 * y2), abs(x - x2) + abs(y - y2) + 1e-15)
            self.assertLessEqual(abs(x * y * z - x2 * y2 * z2),
                                 abs(x - x2) + abs(y - y2) + abs(z - z2) + 1e-15)

    @proves("PathExists.exo_bounds", "PathExists.flowF_norm_le", "PathExists.flowF_dist_le")
    def test_field_bounds(self):
        rnd = random.Random(203)
        for _ in range(3000):
            p, lam = self.rand_params(rnd)
            s = tuple(rnd.uniform(-2, 3) for _ in range(3))
            s2 = tuple(rnd.uniform(-2, 3) for _ in range(3))
            f, f2 = self.field(p, lam, s), self.field(p, lam, s2)
            bl = p.beta * lam
            L = p.alpha + p.gamma + bl + p.delta + p.eta
            K = 3 * p.alpha + 2 * p.gamma + bl + 3 * p.delta + 3 * p.eta
            self.assertLessEqual(abs(f[0]), p.alpha + p.gamma + 1e-12)
            self.assertLessEqual(abs(f[1]), bl + p.delta + 1e-12)
            self.assertLessEqual(abs(f[2]), p.eta + 1e-12)
            self.assertLessEqual(max(abs(v) for v in f), L + 1e-12)
            d = max(abs(u - v) for u, v in zip(s, s2))
            self.assertLessEqual(max(abs(u - v) for u, v in zip(f, f2)), K * d + 1e-12)

    @proves("PathExists.deriv_fst", "PathExists.deriv_snd", "PathExists.deriv_snd_fst",
            "PathExists.deriv_snd_snd")
    def test_components(self):
        # each coordinate of a run moves at its own rate: a small step matches rhs
        for s0 in ((0.3, 0.6, 0.4), (0.9, 0.1, 0.8), (0.05, 0.95, 0.2)):
            h = 1e-6
            a = simulate(DEFAULTS, s0, 0.2, 1.0).final
            b = simulate(DEFAULTS, s0, 0.2, 1.0 + h).final
            f = rhs(DEFAULTS, a, 0.2)
            for i in range(3):
                self.assertAlmostEqual((b[i] - a[i]) / h, f[i], places=3)

    @proves("PathExists.floor_stays")
    def test_floor(self):
        # a number that never falls while below 0 stays at 0 or above: Euler runs of
        # g' = max(-g, 0) - g * 0 style rates from g(0) >= 0
        rnd = random.Random(204)
        for _ in range(200):
            g, k = rnd.uniform(0, 1), rnd.uniform(0.1, 5)
            for _ in range(400):
                rate = -k * g if g >= 0 else 0.0
                g += 0.01 * rate
                self.assertGreaterEqual(g, -1e-12)

    @proves("PathExists.moving_bounds")
    def test_moving_field_bounds_on_distinct_windows(self):
        # The quadratic force is unbounded on the half-line, but on each
        # compact window both the field and its state Lipschitz constant
        # have finite bounds. These are numerical mirrors, not Lean proofs.
        rnd = random.Random(2604)
        for a, b in ((0., 1.), (1., 4.), (10., 20.)):
            p = Params(1., 2., 3., 4., 1.)
            lam = lambda t: .1 + t * t
            B = p.beta * lam(b)
            L = p.alpha + p.gamma + B + p.delta + p.eta
            K = 3 * p.alpha + 2 * p.gamma + B + 3 * p.delta + 3 * p.eta
            for _ in range(100):
                t = rnd.uniform(a, b)
                x = tuple(rnd.uniform(-2, 3) for _ in range(3))
                y = tuple(rnd.uniform(-2, 3) for _ in range(3))
                fx, fy = self.field(p, lam(t), x), self.field(p, lam(t), y)
                self.assertLessEqual(max(abs(v) for v in fx), L + 1e-12)
                self.assertLessEqual(max(abs(u - v) for u, v in zip(fx, fy)),
                                     K * max(abs(u - v) for u, v in zip(x, y)) + 1e-12)

    @proves("PathExists.clamped_path_moving", "PathExists.path_exists_moving",
            "PathExists.path_unique_on_moving", "PathExists.path_extends_moving")
    def test_moving_paths_and_finite_continuations(self):
        p = Params(1., 1., 3., 4., 1.)
        for force in (lambda t: .1 + .02 * t * t,
                      lambda t: max(0., 2. - abs(t - 2.))):
            for s0 in ((0., 0., 0.), (0., 1., 0.), (1., 1., 1.),
                       (.01, .9, .1), (.5, .5, .4), (1., 0., 1.)):
                with self.subTest(start=s0, force=force):
                    whole = simulate(p, s0, force, 12.)
                    first = simulate(p, s0, force, 5.)
                    end = simulate(p, first.checkpoint, lambda t: force(5. + t), 7.)
                    self.assertEqual(whole.t[-1], 12.)
                    self.assertEqual(end.t[-1], 7.)
                    for state in whole.states + first.states + end.states:
                        self.assertTrue(all(0. <= v <= 1. for v in state))
                    for u, v in zip(end.final, whole.final):
                        self.assertAlmostEqual(u, v, places=7)

    @proves("PathExists.clamped_path", "PathExists.path_exists")
    def test_paths_exist(self):
        rnd = random.Random(205)
        for _ in range(40):
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = rnd.uniform(0.01, 2)
            s0 = (rnd.uniform(0.01, 1), rnd.uniform(0, 1), rnd.uniform(0, 1))
            tr = simulate(p, s0, lam, 20.0)
            for u, v in zip(tr.states[0], s0):
                self.assertAlmostEqual(u, v, places=12)
            for C, E, A in tr.states:
                for v in (C, E, A):
                    self.assertGreaterEqual(v, -1e-9)
                    self.assertLessEqual(v, 1 + 1e-9)
                # in the cube the clamped field is the paper's own
                for u, v in zip(self.field(p, lam, (C, E, A)), rhs(p, (C, E, A), lam)):
                    self.assertAlmostEqual(u, v, places=6)


class Rates(unittest.TestCase):
    """Rates.lean: Hypothesis 1 (b), (c), the late-time rates near Asis, against paths of the
    paper's system run in (ln(1 - C), ln E, A) so both tails stay exact."""

    @staticmethod
    def tail(p, s0, lam, t_end, h=4e-3):
        """RK4 in (ln(1 - C), ln E, A), as paper._tail_log, also keeping A."""
        def f(y):
            u, v, A = y
            C, E = -math.expm1(u), math.exp(v)
            return [-p.alpha * A * C + p.gamma * C * math.exp(v - u),
                    -p.beta * lam + p.delta * (1 - A) * (1 - E),
                    p.eta * (1 - max(E - C, 0.0) - A)]
        y = [math.log(1 - s0[0]), math.log(s0[1]), s0[2]]
        out = [(0.0, *y)]
        t = 0.0
        while t < t_end:
            k1 = f(y)
            k2 = f([a + h / 2 * b for a, b in zip(y, k1)])
            k3 = f([a + h / 2 * b for a, b in zip(y, k2)])
            k4 = f([a + h * b for a, b in zip(y, k3)])
            y = [a + h / 6 * (b + 2 * c + 2 * d + e) for a, b, c, d, e in zip(y, k1, k2, k3, k4)]
            t += h
            out.append((t, *y))
        return out

    def cases(self, n, seed):
        """Paths past lambda_c, shifted to a time T0 when they are near Asis: (p, r, path) with
        path = [(tau, ln(1 - C), ln E, A)] from tau = 0."""
        rnd = random.Random(seed)
        found = 0
        while found < n:
            p = Params(*(rnd.uniform(0.4, 6) for _ in range(5)))
            r = rnd.uniform(0.4, 3.0)
            lam = r / p.beta
            if lam <= lambda_c(p) or abs(p.alpha - r) < 0.3:
                continue
            slow = min(p.alpha, r, p.eta)
            run = self.tail(p, (0.5, 0.5, 0.5), lam, 45 / slow)
            T0 = next(x[0] for x in run if x[0] >= 10 / slow)
            path = [(t - T0, u, v, A) for t, u, v, A in run if t >= T0]
            found += 1
            yield p, r, path

    @proves("Rates.d_exp", "Rates.d_bump")
    def test_rates_of_the_comparisons(self):
        """The two rates the comparisons use, against a centered difference."""
        h = 1e-6
        for c, k, s, u in product((-2.0, -0.3, 0.7), (0.5, 3.0), (0.4, 2.0), (0.0, 1.3, 4.0)):
            g = lambda x: math.exp(c * x)
            self.assertAlmostEqual((g(u + h) - g(u - h)) / (2 * h), math.exp(c * u) * c, places=5)
            b = lambda x: k * (1 - math.exp(-s * x))
            self.assertAlmostEqual((b(u + h) - b(u - h)) / (2 * h), k * s * math.exp(-s * u), places=5)

    @proves("Rates.e_lower", "Rates.e_upper", "Rates.c_floor", "Rates.d_lower_alpha",
            "Rates.d_lower_rate", "Rates.d_upper")
    def test_late_rates(self):
        """Hypothesis 1 (b), (c): every bound of Rates.lean holds along the path with the
        constants built as there, and the late slopes are r = beta lam for E and min(alpha, r)
        for 1 - C."""
        tol = 1e-7
        for p, r, path in self.cases(10, 211):
            _, u0, v0, _ = path[0]
            C0, E0 = -math.expm1(u0), math.exp(v0)
            s = 0.5 * min(p.alpha, r, p.eta)
            M = 1.01 * max(max(1 - A, math.exp(u)) * math.exp(s * t) for t, u, _, A in path)
            kap = p.delta * M / s
            K = E0 * math.exp(kap)
            mu = p.gamma * K / r
            c = C0 * math.exp(-mu)
            nu_lo = p.gamma * c * E0 / (p.alpha - r)
            kap2 = 2 * p.alpha * M / s
            nu_hi = p.gamma * K / (p.alpha - r)
            for t, u, v, A in path:
                C, D = -math.expm1(u), math.exp(u)
                self.assertGreaterEqual(v, v0 - r * t - tol)                       # e_lower
                self.assertLessEqual(v, v0 + kap - r * t + tol)                    # e_upper
                self.assertGreaterEqual(C, c - tol)                                # c_floor
                self.assertGreaterEqual(u, u0 - p.alpha * t - tol)                 # d_lower_alpha
                er, ea = math.exp(-r * t), math.exp(-p.alpha * t)
                self.assertGreaterEqual(D * (1 + tol), nu_lo * (er - ea))          # d_lower_rate
                hi = math.exp(kap2 * (1 - math.exp(-s * t))) * (math.exp(u0) * ea + nu_hi * (er - ea))
                self.assertLessEqual(D, hi * (1 + tol))                            # d_upper
            late = [x for x in path if x[0] > path[-1][0] / 2]
            ts = [x[0] for x in late]
            slope = lambda ys: (len(ts) * sum(a * b for a, b in zip(ts, ys)) - sum(ts) * sum(ys)) / (
                len(ts) * sum(a * a for a in ts) - sum(ts) ** 2)
            self.assertAlmostEqual(-slope([x[2] for x in late]), r, delta=1e-3)
            self.assertAlmostEqual(-slope([x[1] for x in late]), min(p.alpha, r), delta=2e-2)


class Timescales(unittest.TestCase):
    """Timescales.lean: Proposition 4, the parts that can be stated exactly."""

    @proves("Soundness.not_slowed")
    def test_not_slowed(self):
        """Proposition 4: more force never slows the way to the eps-box. From the same start,
        the time to the box under lam >= lambda_c is at most the time under lambda_c."""
        rnd = random.Random(229)
        n = 0
        for p in (Params(3, 1, 1, 4, 1), Params(2.5, 1, 0.6, 3, 1.5), Params(1, 1, 3, 4, 1)):
            lc = lambda_c(p)
            for _ in range(6):
                s0 = (rnd.uniform(0.05, 1), rnd.uniform(0, 1), rnd.uniform(0, 1))
                t_c = time_to_box(p, s0, lc, t_end=20_000.0)
                if not math.isfinite(t_c):
                    continue
                n += 1
                prev = t_c
                for f in (1.001, 1.01, 1.1, 2.0):
                    t = time_to_box(p, s0, lc * f, t_end=20_000.0)
                    self.assertLessEqual(t, prev * (1 + 1e-3) + 1e-3, (p, s0, f))
                    prev = t
        self.assertGreater(n, 8)

    @proves("Timescales.exp_rate")
    def test_exp_rate(self):
        h = 1e-6
        for c, u in product((-2.0, -0.3, 0.7), (0.0, 1.3, 4.0)):
            d = (math.exp(c * (u + h)) - math.exp(c * (u - h))) / (2 * h)
            self.assertAlmostEqual(d, math.exp(c * u) * c, places=5)

    @proves("Timescales.levels_merge")
    def test_levels_merge(self):
        for p, _ in draws(60):
            self.assertAlmostEqual(p.delta * 0.5 * (1 - 0.5), p.delta / 4, places=12)
            E1, E2 = vanature_roots(p, p.delta / (4 * p.beta) * (1 - 1e-12))
            self.assertAlmostEqual(E1, 0.5, places=5)
            self.assertAlmostEqual(E2, 0.5, places=5)

    @proves("Timescales.normal_form")
    def test_normal_form(self):
        rnd = random.Random(221)
        for p, _ in draws(60):
            sig = rnd.uniform(0.01, 0.5)
            lam = (p.delta / 4 + p.delta * sig ** 2) / p.beta
            self.assertAlmostEqual(bottleneck_sigma(p, lam), sig, places=9)
            for E in (0.05, 0.3, 0.5, 0.71, 0.99):
                dE = rhs(p, (0.0, E, 1 - E), lam)[1]
                self.assertAlmostEqual(dE, -p.delta * E * ((E - 0.5) ** 2 + sig ** 2), places=9)

    @staticmethod
    def passage(delta, sig, w):
        """RK4 on the bottleneck equation from 1/2 + w until 1/2 - w, with steps that move E
        by at most 1e-4: the passage time."""
        f = lambda E: -delta * E * ((E - 0.5) ** 2 + sig ** 2)
        E, t = 0.5 + w, 0.0
        while True:
            h = min(1.0, 1e-4 / abs(f(E)))
            k1 = f(E); k2 = f(E + h / 2 * k1); k3 = f(E + h / 2 * k2); k4 = f(E + h * k3)
            nxt = E + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
            if nxt <= 0.5 - w:
                return t + h * (E - (0.5 - w)) / (E - nxt)
            E, t = nxt, t + h

    @proves("Timescales.bottleneck_phase", "Timescales.bottleneck_passage")
    def test_bottleneck_passage(self):
        """The phase falls at rate delta sigma E; the passage time sits inside the bounds,
        and T sigma tends to 2 pi/delta, the exponent -1/2 in lam - lam_c."""
        p = Params(1, 1, 3, 4, 1)
        w = 0.2
        for x in (1e-1, 1e-2, 1e-3, 1e-4):
            lam = lambda_c(p) * (1 + x)
            sig = bottleneck_sigma(p, lam)
            T = self.passage(p.delta, sig, w)
            lo_t, hi_t = bottleneck_passage_bounds(p, lam, w, 0.5 - w, 0.5 + w)
            self.assertLessEqual(lo_t, T * (1 + 1e-6))
            self.assertLessEqual(T, hi_t * (1 + 1e-6))
            # the phase rate, by a centered difference at a point on the way
            E = 0.5 + w / 3
            dE = -p.delta * E * ((E - 0.5) ** 2 + sig ** 2)
            hh = 1e-7
            dph = (math.atan((E + hh * dE - 0.5) / sig) - math.atan((E - hh * dE - 0.5) / sig)) / (2 * hh)
            self.assertAlmostEqual(dph, -p.delta * sig * E, delta=1e-5 * p.delta * sig)
        sig = bottleneck_sigma(p, lambda_c(p) * (1 + 1e-6))
        T = self.passage(p.delta, sig, w)
        self.assertAlmostEqual(T * sig * p.delta / (2 * math.pi), 1, delta=0.01)

    @proves("Timescales.phase_rate", "Timescales.bottleneck_strip", "Timescales.bottleneck_slow_e",
            "Timescales.bottleneck_delay")
    def test_bottleneck_full_path(self):
        """The full path (C, E, A), not only the let-go line: started in the slow strip with a
        small self, it keeps 1 - A > E - d, E falls no faster than the bound, and the crossing
        takes at least bottleneck_delay_bound, which grows like (lam - lam_c)^(-1/2)."""
        p = Params(1, 1, 3, 4, 1)
        w = 0.2
        bounds = []
        for x in (1e-2, 1e-3, 1e-4):
            lam = lambda_c(p) * (1 + x)
            sig = bottleneck_sigma(p, lam)
            c = 1e-3 * sig ** 2
            s0 = (c, 0.5 + w, 0.5 - w)
            tr = simulate(p, s0, lam, 50 / sig)
            k = next(i for i, (_, E, _) in enumerate(tr.states) if E <= 0.5 - w)
            seg = tr.states[:k + 1]
            d = 1.001 * max(C for C, _, _ in seg)
            hi = max(E for _, E, _ in seg)
            for C, E, A in seg:
                self.assertGreater(1 - A, E - d)                                   # strip
                dE = rhs(p, (C, E, A), lam)[1]
                self.assertGreaterEqual(dE, -p.delta * E * ((E - 0.5) ** 2 + sig ** 2 + d) - 1e-12)
            # the phase rate, against a centered difference along the path
            s = math.sqrt(sig ** 2 + d)
            C, E, A = seg[len(seg) // 2]
            dE = rhs(p, (C, E, A), lam)[1]
            hh = 1e-7
            dph = (math.atan((E + hh * dE - 0.5) / s) - math.atan((E - hh * dE - 0.5) / s)) / (2 * hh)
            self.assertAlmostEqual(dph, s * dE / ((E - 0.5) ** 2 + s ** 2), delta=1e-5 * abs(dph) + 1e-12)
            # crossing time (interpolated) against the bound
            t0, t1 = tr.t[k - 1], tr.t[k]
            e0, e1 = tr.states[k - 1][1], tr.states[k][1]
            T = t0 + (t1 - t0) * (e0 - (0.5 - w)) / (e0 - e1)
            bound = bottleneck_delay_bound(p, lam, w, d, hi)
            self.assertGreaterEqual(T, bound * (1 - 1e-6))
            bounds.append((sig, bound, T))
        # the bound and the time both grow like sigma^(-1)
        (s1, b1, T1), (s3, b3, T3) = bounds[0], bounds[-1]
        self.assertAlmostEqual(math.log(b3 / b1) / math.log(s1 / s3), 1, delta=0.1)
        self.assertAlmostEqual(math.log(T3 / T1) / math.log(s1 / s3), 1, delta=0.1)

    @proves("Timescales.strip_up", "Timescales.bottleneck_fast_e", "Timescales.bottleneck_upper")
    def test_bottleneck_upper(self):
        """From above, for the full path: in a window where the strip condition holds, a path that
        enters at the top inside the strip keeps 1 - A - E < kappa Q, E falls at least at
        delta lo r Q, and it leaves the window within bottleneck_upper_bound. With the lower bound
        this pins the delay at order sigma^(-1); the time is about (1 + delta/(4 eta)) times the
        let-go line's."""
        for p, w in ((Params(1, 1, 3, 4, 1), 0.05), (Params(1, 1, 3, 4, 4), 0.1), (Params(0.5, 1, 2, 2, 0.5), 0.05)):
            kappa = smallest_strip(p, w)
            self.assertIsNotNone(kappa)
            r = 1 - (0.5 + w) * kappa
            for x in (1e-3, 1e-4):
                lam = lambda_c(p) * (1 + x)
                sig = bottleneck_sigma(p, lam)
                tr = simulate(p, (1e-3 * sig ** 2, 0.5 + w, 0.5 - w), lam, 400 / sig)
                k = next(i for i, (_, E, _) in enumerate(tr.states) if E < 0.5 - w)
                for C, E, A in tr.states[:k]:
                    Q = (E - 0.5) ** 2 + sig ** 2
                    self.assertLess(1 - A - E, kappa * Q)                              # strip_up
                    dE = rhs(p, (C, E, A), lam)[1]
                    self.assertLessEqual(dE, -p.delta * (0.5 - w) * r * Q + 1e-12)     # fast_e
                T = tr.t[k]
                up = bottleneck_upper_bound(p, lam, w, kappa)
                self.assertLessEqual(T, up)                                            # upper
                low = bottleneck_delay_bound(p, lam, w, 1.001 * max(C for C, _, _ in tr.states[:k + 1]), 0.5 + w)
                self.assertLessEqual(low, T)
                # the true time against the let-go line's, slowed by 1 + delta/(4 eta)
                line = 2 * math.atan(w / sig) / (p.delta * sig * 0.5)
                self.assertAlmostEqual(T / line / (1 + p.delta / (4 * p.eta)), 1, delta=0.15)

    @proves("Timescales.bottleneck_c_rate")
    def test_bottleneck_c_rate(self):
        rnd = random.Random(223)
        n = 0
        while n < 2000:
            p = Params(*(rnd.uniform(0.05, 10) for _ in range(5)))
            if p.alpha > p.gamma:
                continue
            C, E = rnd.uniform(0, 1), rnd.uniform(0.5, 1)
            A = rnd.uniform(0, max(0.0, min(1.0, 1 - E + C)))
            n += 1
            dC = rhs(p, (C, E, A), 0.1)[0]
            self.assertLessEqual(dC, ((p.alpha - p.gamma) / 2 + p.alpha * C) * C + 1e-12)

    @proves("Timescales.e2_level", "Timescales.e2_deriv", "Timescales.mu_deriv")
    def test_vanature_level_and_slope(self):
        for p, _ in draws(80):
            for f in (0.1, 0.5, 0.9):
                lam = f * p.delta / (4 * p.beta)
                E2 = vanature_roots(p, lam)[1]
                self.assertAlmostEqual(p.delta * E2 * (1 - E2), p.beta * lam, places=9)
                h = 1e-7 * lam
                e2p = (vanature_roots(p, lam + h)[1] - vanature_roots(p, lam - h)[1]) / (2 * h)
                q = math.sqrt(1 - 4 * p.beta * lam / p.delta)
                self.assertAlmostEqual(e2p, -p.beta / (p.delta * q), delta=1e-4 * abs(e2p))
                mup = (vanature_rate(p, lam + h) - vanature_rate(p, lam - h)) / (2 * h)
                self.assertAlmostEqual(mup, vanature_slope(p, lam), delta=1e-4 * abs(mup))

    @proves("Timescales.q_threshold", "Timescales.mu_threshold")
    def test_mu_threshold(self):
        """alpha > gamma: mu is 0 at lambda_c and crosses it with slope
        beta (alpha + gamma)^2 / (delta (alpha - gamma)), as the paper says."""
        n = 0
        for p, _ in draws(200):
            if p.alpha <= 1.05 * p.gamma:
                continue
            n += 1
            lc = lambda_c(p)
            q = 1 - 4 * p.beta * lc / p.delta
            self.assertAlmostEqual(q, ((p.alpha - p.gamma) / (p.alpha + p.gamma)) ** 2, places=9)
            self.assertAlmostEqual(vanature_rate(p, lc), 0.0, places=9)
            want = p.beta * (p.alpha + p.gamma) ** 2 / (p.delta * (p.alpha - p.gamma))
            self.assertGreater(want, 0)
            self.assertAlmostEqual(vanature_slope(p, lc), want, delta=1e-9 * want)
        self.assertGreater(n, 50)

    @proves("Timescales.c_rate_box")
    def test_c_rate_box(self):
        rnd = random.Random(227)
        for p, lam in draws(300):
            C, A, E = rnd.uniform(0, 1), rnd.uniform(0, 1), rnd.uniform(0, 1)
            a, e = rnd.uniform(A, 1), rnd.uniform(0, E)
            dC = rhs(p, (C, E, A), lam)[0]
            self.assertLessEqual(dC, (p.alpha * a - p.gamma * e) * C + 1e-12)

    @proves("Timescales.slow_growth", "Timescales.vanature_delay")
    def test_vanature_delay(self):
        """alpha > gamma just above lambda_c: a start at the Vanature point with a small self c
        needs at least ln(c*/c)/m to reach c*, with m from the box the path stays in, and C
        stays below c e^(mt) on the way."""
        p = Params(3, 1, 1, 4, 1)
        for x in (0.1, 0.03):
            lam = lambda_c(p) * (1 + x)
            E2 = vanature_roots(p, lam)[1]
            for c in (1e-4, 1e-6):
                tr = simulate(p, (c, E2, 1 - E2), lam, 4000.0)
                cs = 0.1
                k = next(i for i, (C, _, _) in enumerate(tr.states) if C >= cs)
                seg = tr.states[:k + 1]
                a = max(A for _, _, A in seg)
                e = min(E for _, E, _ in seg)
                m = p.alpha * a - p.gamma * e
                self.assertGreater(m, 0)
                for t, (C, _, _) in zip(tr.t[:k + 1], seg):
                    self.assertLessEqual(C, c * math.exp(m * t) * (1 + 1e-6))
                self.assertGreaterEqual(tr.t[k], growth_delay(c, cs, m) * (1 - 1e-6))


class RelapseKicks(unittest.TestCase):
    """Proposition 3 (c): the smallest relapse kick, pinned between two certified kicks.
    Algorithm 1 is proved sound (Soundness.lean), run with outward rounding, and kicks below
    alpha/(alpha + gamma) are proved to return (Return.kick_absorbed), so the bracket is
    proved for these constants, computer decimals and all."""

    def test_outward_rounding_holds_the_exact_value(self):
        """interval.py: every operation's interval holds the exact (rational) result."""
        from fractions import Fraction
        from objectiva.interval import Iv, iabs, imax, imin
        rnd = random.Random(233)
        for _ in range(3000):
            x, y = rnd.uniform(-5, 5), rnd.uniform(-5, 5)
            X, Y = Iv.of(x), Iv.of(y)
            fx, fy = Fraction(x), Fraction(y)
            for got, want in ((X + Y, fx + fy), (X - Y, fx - fy), (X * Y, fx * fy),
                              (iabs(X), abs(fx)), (imax(X, Y), max(fx, fy)), (imin(X, Y), min(fx, fy))):
                self.assertTrue(Fraction(got.lo) <= want <= Fraction(got.hi))
            if abs(y) > 1e-3:
                q = X / Y
                self.assertTrue(Fraction(q.lo) <= fx / fy <= Fraction(q.hi))

    def test_outward_agrees(self):
        """certify_outward gives the same verdicts as certify, on kicks either side."""
        from objectiva.certify import certify_outward
        p = Params(1, 1, 3, 4, 1)
        lam = 0.05 * lambda_c(p)
        for ek, want in ((0.31, "Asis"), (0.36, "Vanature")):
            self.assertEqual(certify_outward(p, (1.0, ek, 1.0), lam, h=0.002).status, want)
            self.assertEqual(certify(p, (1.0, ek, 1.0), lam, h=0.002).status, want)

    def test_pinned_kicks(self):
        p = Params(1, 1, 3, 4, 1)
        lo, hi = certified_relapse_kick(p, 0.5 * lambda_c(p))
        self.assertLess(hi - lo, 0.02)
        self.assertLess(lo, 0.71)
        self.assertLess(0.70, hi)
        s = smallest_relapse_kick(p, 0.5 * lambda_c(p))
        self.assertTrue(lo <= s <= hi + 1e-3)
        self.assertEqual(certified_relapse_kick(p, 0.9 * lambda_c(p)), (1.0, None))


class Join(unittest.TestCase):
    """lean/Join.lean: the reader, the logic, the equations, Algorithm 1 and the bridge, joined
    the way run_text joins them."""

    TEXTS = ("I will be what I am", "You are what I say to be", "You must be what I am", "God Object, Man Subject",
             "I am kind. I am not kind. We are kind.", "I used to be kind", "I am not not kind",
             "They say I am strong. I am not strong. You must be strong. We are strong.",
             "I am calm. I am calm. We are calm. We are calm.", "I am not brave. I am not brave.")
    TT = {"told_true": 1, "told_false": 0, "imposed": 1, "imposed_modal": 1, "left_behind": 1, "none": 0}
    TF = {"told_true": 0, "told_false": 1, "imposed": 1, "imposed_modal": 2, "left_behind": 2, "none": 0}

    @staticmethod
    def start(tt: int, tf: int, we: int) -> tuple[float, float, float]:
        """Join.start, written out the same way."""
        from objectiva.text import saturate
        C, E = saturate(tt), saturate(tf)
        rest = 1 - max(E - C, 0)
        return C, E, rest + (1 - rest) * saturate(we)

    def readings(self):
        """(cell, tt, tf, we) for each attribute of each text, counted by Words.lean's records."""
        from objectiva.text import text_to_state
        for t in self.TEXTS:
            ts = text_to_state(t)
            for attr, cell in ts.cells.items():
                rs = [r for r in ts.trace if r.attribute == attr and r.pattern != "universal"]
                tt = sum(self.TT[r.record] for r in rs)
                tf = sum(self.TF[r.record] for r in rs)
                we = sum(1 for r in rs if r.source == "collective" and not r.negated)
                yield ts, attr, cell, tt, tf, we

    @proves("Join.sat_zero", "Join.sat_nonneg", "Join.sat_pos", "Join.sat_le_one", "Join.rest_bounds",
            "Join.start_in_cube", "Join.reading_fresh")
    def test_start_is_the_readers(self):
        from objectiva.text import saturate
        self.assertEqual(saturate(0), 0)
        for n in range(1, 100):
            self.assertTrue(0 < saturate(n) <= 1)
        for _, _, cell, tt, tf, we in self.readings():
            for got, want in zip(cell, self.start(tt, tf, we)):
                self.assertAlmostEqual(got, want, places=12)
            self.assertTrue(all(0 <= x <= 1 for x in cell))
        for tt, tf, we in product(range(6), repeat=3):
            C, E, A = self.start(tt, tf, we)
            self.assertTrue(0 <= 1 - max(E - C, 0) <= 1 and 0 <= A <= 1)

    @proves("Join.start_rests", "Join.asis_anchor_start", "Join.eclipse_anchor_start")
    def test_start_rests_and_anchors(self):
        from objectiva.text import text_to_state
        for tt, tf in product(range(8), repeat=2):
            s = self.start(tt, tf, 0)
            self.assertAlmostEqual(rhs(DEFAULTS, s, 0.3)[2], 0, places=12)
        self.assertEqual(text_to_state("I will be what I am").cells["self"], (0.5, 0.0, 1.0))
        self.assertLess(text_to_state("You are what I say to be").cells["self"][2], 1)

    @proves("Join.verdict_ent", "Join.verdict_grows", "Join.knot_iff_entropy")
    def test_verdicts(self):
        def verdict(tt, tf):
            return Verdict(int(tt > 0), int(tf > 0))
        for a, b, c, d in product(range(3), repeat=4):
            self.assertEqual(entangle(verdict(a, b), verdict(c, d)), verdict(a + c, b + d))
            self.assertTrue(verdict(a, b) <= verdict(a + c, b + d))
        for ts, attr, cell, tt, tf, _ in self.readings():
            self.assertEqual(ts.valuation[attr], verdict(tt, tf))
            if tt + tf:
                self.assertEqual(ts.valuation[attr] == B, contradiction_entropy(cell) > 0)

    @proves("Join.same_C", "Join.same_E", "Join.same_A", "Join.reading_has_path")
    def test_every_text_runs(self):
        for _, _, cell, _, _, _ in self.readings():
            for p, lam in list(draws(20, seed=61))[:10]:
                tr = simulate(p, cell, lam, 50)
                for s in tr.states:
                    self.assertTrue(all(-1e-9 <= x <= 1 + 1e-9 for x in s))

    @proves("Join.reading_reaches_asis", "Join.asis_anchor_home", "Join.reading_certified")
    def test_texts_come_home(self):
        from objectiva.text import run_text
        p = DEFAULTS
        lam = 1.5 * lambda_c(p)
        for t in self.TEXTS:
            _, outs = run_text(t, p, lam, t_end=200)
            for o in outs:
                if o.start[0] > 0:
                    self.assertEqual(o.end_state, "asis", (t, o))
                    self.assertEqual(o.certified, ASIS_STATUS, (t, o))

    @proves("Join.bridge_level_real", "Join.bridge_root_iff", "Join.letgo_line_level",
            "Join.letgo_rest_iff_root", "Join.letgo_gone_on_line")
    def test_bridge_is_letgo(self):
        for p, lam in draws(100, seed=62):
            for E in (0.1, 0.3, 0.5, 0.8):
                self.assertAlmostEqual(level(p, lam, complex(E)).real,
                                       p.delta * E * (1 - E) - p.beta * lam, places=9)
                self.assertAlmostEqual(rhs(p, (0.0, E, 1 - E), lam)[1],
                                       E * (p.delta * E * (1 - E) - p.beta * lam), places=9)
            r1, r2 = letgo_levels(p, lam)
            if p.delta > 4 * p.beta * lam:
                for r in (r1, r2):
                    self.assertAlmostEqual(abs(complex(*rhs(p, (0.0, r.real, 1 - r.real), lam)[:2])), 0, places=8)
            elif p.delta < 4 * p.beta * lam:
                self.assertAlmostEqual(r1.real, 0.5, places=12)
                self.assertAlmostEqual(r2.real, 0.5, places=12)
                for E in (0.05, 0.3, 0.5, 0.7, 0.95):
                    self.assertNotAlmostEqual(rhs(p, (0.0, E, 1 - E), lam)[1], 0, places=12)

    @proves("Join.asis_same", "Join.letgo_same", "Join.eclipse_same", "Join.settle_same",
            "Join.regions_same", "Join.certify_same", "Join.asis_rest_same")
    def test_one_set_of_equations(self):
        # every file's copy is the paper's: the engine has one rhs, and Asis rests under it
        for p, lam in draws(50, seed=63):
            self.assertEqual(rhs(p, ASIS, lam), (0.0, 0.0, 0.0))
        texts = {f: (LEAN / f"{f}.lean").read_text(encoding="utf-8")
                 for f in ("Asis", "LetGo", "Eclipse", "Settle", "Regions", "Certify", "Return")}
        lines = {f: sorted(re.findall(r"^def exo[CEA] .*$", t, re.M)) for f, t in texts.items()}
        for f in texts:
            self.assertEqual(lines[f], lines["Return"], f)

    @proves("Join.rivals_off", "Join.we_is_share", "Join.release_rests")
    def test_extensions_off_are_the_paper(self):
        rnd = random.Random(64)
        for _ in range(100):
            p = Params(*(rnd.uniform(0.1, 30) for _ in range(5)))
            lam = rnd.uniform(0, 3)
            cells = [tuple(rnd.random() for _ in range(3)) for _ in range(3)]
            got = rhs_rivals(p, cells, lam, [[1, 2], [0], [0, 1]], kappa=0.0, rho=0.0, links=[[1], [0, 2], [1]], omega=0.0)
            for s, d in zip(cells, got):
                for a, b in zip(d, rhs(p, s, lam)):
                    self.assertAlmostEqual(a, b, places=12)
            s = (0.0, rnd.random(), rnd.random())
            self.assertEqual(rhs(p, s, lam)[0], 0.0)

    @proves("Join.knot_neg_same", "Join.knot_is_both", "Join.knot_withdraw_same")
    def test_knot_is_the_logic(self):
        for v in VERDICTS:
            self.assertEqual(~v, Verdict(v.d, v.a))
            self.assertEqual(withdraw(v), Verdict(v.a, 0))
        self.assertEqual(~B, B)

    @proves("Join.eclipse_not_above", "Join.above_frees_letgo")
    def test_one_threshold(self):
        for p, lam in draws(100, seed=65):
            lc = lambda_c(p)
            if lam > lc * (1 + 1e-9):
                self.assertFalse(eclipse_equilibria(p, lam), (p, lam))
                if p.alpha > p.gamma:
                    for E in vanature_roots(p, lam) or ():
                        if E >= 0.5:
                            self.assertGreaterEqual(p.alpha * (1 - E) - p.gamma * E, -1e-9)


class RHLink(unittest.TestCase):
    """lean/RHLink.lean against bridge.py: Bridge joined to the published Riemann proof.

    Lean checks the proof itself (in the published proof's own build, see lean/colab). Here the
    engine's own zeta and L-function show the same statements on the zeros it can find."""

    @proves("RHLink.zeros_rest_under_mirror", "RHLink.zeros_rest_spelled_out")
    def test_zeros_rest_under_mirror(self):
        for t in FIRST_ZEROS:
            for s in (complex(0.5, t), complex(0.5, -t)):
                self.assertLess(abs(riemann_zeta(s)), 1e-9, s)
                self.assertEqual(mirror(s), s)

    @proves("RHLink.statement_agrees")
    def test_statement_agrees(self):
        # both spellings leave out exactly -2, -4, -6, ... and 1, and ask Re s = 1/2 of the rest
        trivial = {complex(-2 * (n + 1), 0) for n in range(50)}
        for s in [complex(-2 * k, 0) for k in range(1, 8)] + [complex(-3, 0), 1, complex(0.5, 14.1)]:
            left_out = s in trivial or s == 1
            self.assertEqual(left_out, s.real < 0 and s.imag == 0 and s.real % 2 == 0 or s == 1, s)

    @proves("RHLink.dirichlet_zeros_rest")
    def test_dirichlet_zeros_rest(self):
        for t in FIRST_BETA_ZEROS:
            for s in (complex(0.5, t), complex(0.5, -t)):
                self.assertLess(abs(dirichlet_beta(s)), 1e-9, s)
                self.assertEqual(mirror(s), s)
                self.assertGreater(abs(dirichlet_beta(s + 0.05)), 1e-3, s)

    @proves("RHLink.same_line")
    def test_same_line(self):
        past = 0
        for p, lam in draws(200, seed=137):
            if not lam > line_force(p) * (1 + 1e-9):
                continue
            past += 1
            for r in letgo_levels(p, lam):
                for t in FIRST_ZEROS:
                    self.assertEqual(r.real, complex(0.5, t).real)
        self.assertGreater(past, 10)

    def test_colab_copies_are_current(self):
        # the notebook that checks RHLink.lean carries copies of the Lean files: they must match
        import importlib.util, json, sys
        sys.dont_write_bytecode, keep = True, sys.dont_write_bytecode
        spec = importlib.util.spec_from_file_location("make_notebook", LEAN / "colab" / "make_notebook.py")
        mk = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mk)
        sys.dont_write_bytecode = keep
        nb = json.loads((LEAN / "colab" / "check_rh_link.ipynb").read_text(encoding="utf-8"))
        copies = mk.embedded(nb)
        self.assertEqual(sorted(copies), sorted(mk.FILES))
        for name, body in copies.items():
            self.assertEqual(body.strip(), (LEAN / name).read_text(encoding="utf-8").strip(),
                             f"{name} changed: run python lean/colab/make_notebook.py")
        self.assertEqual(nb, json.loads(json.dumps(mk.notebook())), "run python lean/colab/make_notebook.py")


class Cycles(unittest.TestCase):
    """Cycles.lean: no loops (limit cycles). Every engine path comes to rest."""

    def rests(self, p, x, lam, t_end=2000.0):
        tr = simulate(p, x, lam, t_end)
        return max(abs(v) for v in rhs(p, tr.final, lam)), tr.final

    @proves("Cycles.loop_unordered")
    def test_loop_unordered(self):
        """A loop cannot hold two points in order, and the engine finds no loop: from
        random starts, at forces on both sides of lambda_c, every path comes to rest."""
        rnd = random.Random(611)
        for _ in range(60):
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = lambda_c(p) * rnd.uniform(0.02, 2)
            x = (rnd.uniform(0.01, 1), rnd.uniform(0.01, 1), rnd.uniform(0, 1))
            d, _ = self.rests(p, x, lam)
            self.assertLess(d, 1e-6, (p, lam, x))

    @proves("Cycles.letgo_face_no_loop")
    def test_letgo_face_no_loop(self):
        """On the let-go face (C = 0) every path comes to rest, at any force."""
        rnd = random.Random(612)
        for _ in range(30):
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = lambda_c(p) * rnd.uniform(0.02, 2)
            x = (0.0, rnd.uniform(0.01, 1), rnd.uniform(0, 1))
            d, final = self.rests(p, x, lam)
            self.assertEqual(final[0], 0.0)
            self.assertLess(d, 1e-6, (p, lam, x))

    @proves("Cycles.no_loop_above")
    def test_no_loop_above(self):
        """Above lambda_c a path with C > 0 reaches Asis, so the only loop is Asis itself."""
        rnd = random.Random(613)
        for _ in range(30):
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = lambda_c(p) * rnd.uniform(1.05, 3)
            x = (rnd.uniform(0.01, 1), rnd.uniform(0, 1), rnd.uniform(0, 1))
            self.assertEqual(classify(simulate(p, x, lam, 2000.0).final, tol=1e-3), "asis", (p, lam, x))


    @proves("Cycles.loop_still_of_bound", "Cycles.loop_avoids_r2", "Cycles.loop_avoids_no_return")
    def test_loops_avoid(self):
        """Below lambda_c, starts in the closed region R2 reach Asis, and starts in a state of
        no return (C <= c, E >= e, A <= a0 with alpha a0 < gamma e) lose their self, so a loop
        visits neither."""
        rnd = random.Random(614)
        r2 = nr = 0
        while r2 < 25 or nr < 25:
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = lambda_c(p) * rnd.uniform(0.05, 0.99)
            bl = p.beta * lam
            x = (rnd.uniform(0.01, 1), rnd.uniform(0, 1), rnd.uniform(0, 1))
            C, E, A = x
            if (r2 < 25 and C > E and p.alpha * A * (1 - E) > p.gamma * E
                    and bl >= p.delta * (1 - A) * (1 - E)):
                r2 += 1
                self.assertEqual(classify(simulate(p, x, lam, 2000.0).final, tol=1e-3), "asis",
                                 (p, lam, x))
            e, a0 = rnd.uniform(0, 1), rnd.uniform(0, 1)
            c = a0 - 1 + e
            if (nr < 25 and 0 < c and p.alpha * a0 < p.gamma * e
                    and bl <= p.delta * (1 - a0) * (1 - e)):
                nr += 1
                y = (rnd.uniform(0.01, 1) * c, rnd.uniform(e, 1), rnd.uniform(0, a0))
                self.assertLess(simulate(p, y, lam, 2000.0).final[0], 1e-6, (p, lam, y))


class Confinite(unittest.TestCase):
    """lean/Confinite.lean against restore, rhs_restored and simulate_restored in dynamics.py."""

    def nets(self, n=150, seed=61):
        """Random networks: shares m (both ways, at least 0) and a restoration strength."""
        rnd = random.Random(seed)
        for _ in range(n):
            k = rnd.randint(2, 6)
            m = [[0.0] * k for _ in range(k)]
            for i in range(k):
                for j in range(i + 1, k):
                    if rnd.random() < 0.6:
                        m[i][j] = m[j][i] = rnd.uniform(0, 1)
            yield rnd, k, m, rnd.uniform(0, 5)

    def states(self, rnd, k):
        return [(rnd.uniform(0, 1), rnd.uniform(0, 1), rnd.uniform(0, 1)) for _ in range(k)]

    @proves("Confinite.restore_is_share", "Confinite.restore_equal", "Confinite.net_asis_rest")
    def test_restore_rests(self):
        for rnd, k, m, kr in self.nets():
            # restoration is WeLink's sharing, acting on holds (links of strength 1)
            links = [[j for j in range(k) if j != i and rnd.random() < 0.5] for i in range(k)]
            for i in range(k):
                for j in links[i]:
                    if i not in links[j]:
                        links[j].append(i)
            w = [[1.0 if j in links[i] else 0.0 for j in range(k)] for i in range(k)]
            ss = self.states(rnd, k)
            on_a = [(0.0, 0.0, s[0]) for s in ss]
            for i in range(k):
                self.assertAlmostEqual(restore(ss, w, kr, i), we_share(on_a, links, kr, i), places=12)
            c = rnd.uniform(0, 1)
            equal = [(c, rnd.uniform(0, 1), rnd.uniform(0, 1)) for _ in range(k)]
            for i in range(k):
                self.assertEqual(restore(equal, m, kr, i), 0.0)
        p = DEFAULTS
        for _, k, m, kr in self.nets(20):
            for d in rhs_restored(p, [ASIS] * k, 0.3, m, kr):
                for x in d:
                    self.assertAlmostEqual(x, 0.0, places=12)
            for tr in simulate_restored(p, [ASIS] * k, 0.3, 5.0, m, kr):
                self.assertEqual(tr.final, ASIS)

    @proves("Confinite.restore_total", "Confinite.restore_energy")
    def test_sharing_not_a_source(self):
        for rnd, k, m, kr in self.nets():
            ss = self.states(rnd, k)
            pulls = [restore(ss, m, kr, i) for i in range(k)]
            self.assertAlmostEqual(sum(pulls), 0.0, places=10)
            self.assertGreaterEqual(sum((1 - s[0]) * r for s, r in zip(ss, pulls)), -1e-12)

    @proves("Confinite.net_expand_C", "Confinite.net_linear_energy", "Confinite.net_two_charpoly",
            "Confinite.net_two_stable")
    def test_near_asis(self):
        for rnd, k, m, kr in self.nets():
            p = Params(rnd.uniform(0.05, 40), 27.0, rnd.uniform(0.05, 40), 7.0, 1.0)
            v = [rnd.uniform(-1, 1) for _ in range(k)]
            ss = [(1 - x, 0.0, 1.0) for x in v]
            d = rhs_restored(p, ss, 0.3, m, kr)
            for i in range(k):
                pull = sum(m[i][j] * (v[j] - v[i]) for j in range(k))
                self.assertAlmostEqual(d[i][0], p.alpha * v[i] - kr * pull - p.alpha * v[i] ** 2, places=9)
            lin = sum(v[i] * (-p.alpha * v[i] + kr * sum(m[i][j] * (v[j] - v[i]) for j in range(k)))
                      for i in range(k))
            self.assertLessEqual(lin, -p.alpha * sum(x * x for x in v) + 1e-9)
        # two respectives at Asis: the holds' rates, by small nudges of the engine
        rnd = random.Random(63)
        for _ in range(100):
            alpha, kr, mu = rnd.uniform(0.05, 20), rnd.uniform(0, 5), rnd.uniform(0, 1)
            p = Params(alpha, 27.0, 1.0, 7.0, 1.0)
            m = [[0.0, mu], [mu, 0.0]]
            h = 1e-6
            J = []
            for k in range(2):
                nudged = [list(ASIS), list(ASIS)]
                nudged[k][0] -= h
                d = rhs_restored(p, [tuple(x) for x in nudged], 0.3, m, kr)
                J.append([d[0][0] / -h, d[1][0] / -h])
            J = [[J[0][0], J[1][0]], [J[0][1], J[1][1]]]
            tr = J[0][0] + J[1][1]
            det = J[0][0] * J[1][1] - J[0][1] * J[1][0]
            disc = math.sqrt(max(tr * tr - 4 * det, 0))
            roots = sorted(((tr - disc) / 2, (tr + disc) / 2))
            self.assertAlmostEqual(roots[0], -alpha - 2 * kr * mu, places=4)
            self.assertAlmostEqual(roots[1], -alpha, places=4)
            self.assertTrue(all(r < 0 for r in roots))

    @proves("Confinite.restore_cooperative", "Confinite.netC_cooperative", "Confinite.rivals_compete",
            "Confinite.rivals_break_order")
    def test_order(self):
        p = DEFAULTS
        for rnd, k, m, kr in self.nets():
            lo = self.states(rnd, k)
            hi = [(min(1.0, C + rnd.uniform(0, 0.5)), E, A) for C, E, A in lo]
            i = rnd.randrange(k)
            hi[i] = lo[i]
            # restoration keeps the order: higher holds elsewhere never lower mine
            self.assertLessEqual(restore(lo, m, kr, i), restore(hi, m, kr, i) + 1e-12)
            self.assertLessEqual(rhs_restored(p, lo, 0.3, m, kr)[i][0],
                                 rhs_restored(p, hi, 0.3, m, kr)[i][0] + 1e-12)
            # rivals break it: higher rival holds lower mine, strictly when one really is higher
            rivals = [[j for j in range(k) if j != a] for a in range(k)]
            r_lo = rhs_rivals(p, lo, 0.3, rivals, kappa=2.0, rho=0.0)[i][0]
            r_hi = rhs_rivals(p, hi, 0.3, rivals, kappa=2.0, rho=0.0)[i][0]
            self.assertLessEqual(r_hi, r_lo + 1e-12)
            if lo[i][0] > 0 and lo[i][2] > 0 and any(hi[j][0] > lo[j][0] for j in rivals[i]):
                self.assertLess(r_hi, r_lo)

    @proves("Confinite.lost_stay_lost", "Confinite.revived")
    def test_total_loss_and_revival(self):
        p = DEFAULTS
        for rnd, k, m, kr in self.nets():
            # a lost group with no links out stays at rest
            group = set(rnd.sample(range(k), rnd.randint(1, k)))
            cut = [[0.0 if (i in group) != (j in group) else m[i][j] for j in range(k)] for i in range(k)]
            ss = [(0.0, rnd.uniform(0, 1), rnd.uniform(0, 1)) if i in group else
                  (rnd.uniform(0.01, 1), rnd.uniform(0, 1), rnd.uniform(0, 1)) for i in range(k)]
            d = rhs_restored(p, ss, 0.3, cut, kr)
            for i in group:
                self.assertEqual(d[i][0], 0.0)
            # a lost respective linked to a living one comes back at once
            if kr > 0:
                ss = [(0.0, 0.5, 0.5)] + [(rnd.uniform(0.01, 1), 0.5, 0.5) for _ in range(k - 1)]
                linked = [row[:] for row in m]
                linked[0][1] = linked[1][0] = 0.5
                self.assertGreater(rhs_restored(p, ss, 0.3, linked, kr)[0][0], 0.0)
        # and on a run: the cut-off group stays lost, the linked one is revived
        m = [[0, 0, 0], [0, 0, 1], [0, 1, 0]]
        tr = simulate_restored(p, [(0.0, 0.2, 0.9), (0.0, 0.2, 0.9), (0.9, 0.0, 1.0)], 0.3, 20.0, m, 1.0)
        self.assertEqual(tr[0].final[0], 0.0)
        self.assertGreater(tr[1].final[0], 0.99)

    def runs(self, n=40, seed=67):
        """Random networks under a force with βλ > δ/4, from starts with every hold alive."""
        rnd = random.Random(seed)
        for rnd2, k, m, kr in self.nets(n, seed):
            p = Params(*(rnd.uniform(0.2, 10) for _ in range(5)))
            lam = p.delta / (4 * p.beta) * rnd.uniform(1.05, 3)
            ss = [(rnd.uniform(0.01, 1), rnd.uniform(0, 1), rnd.uniform(0, 1)) for _ in range(k)]
            yield p, lam, m, kr, ss, simulate_restored(p, ss, lam, 60.0, m, kr)

    @proves("Confinite.first_exitN", "Confinite.net_alive", "Confinite.ea_walls", "Confinite.net_walls",
            "Confinite.net_c_le_one")
    def test_network_stays_in_the_cube(self):
        for p, lam, m, kr, ss, trs in self.runs():
            for tr in trs:
                for C, E, A in tr.states:
                    self.assertGreater(C, 0.0)
                    self.assertTrue(0 <= E <= 1 and 0 <= A <= 1 and C <= 1)
        # also below the threshold, where holds can fall: still alive and in the cube
        rnd = random.Random(69)
        for _, k, m, kr in self.nets(30, 71):
            ss = [(rnd.uniform(0.01, 1), rnd.uniform(0, 1), rnd.uniform(0, 1)) for _ in range(k)]
            for tr in simulate_restored(DEFAULTS, ss, 0.001, 40.0, m, kr):
                self.assertTrue(all(C > 0 and C <= 1 for C, _, _ in tr.states))

    @proves("Confinite.first_exitN_upto", "Confinite.net_nonneg", "Confinite.net_walls0",
            "Confinite.stay_pos_after", "Confinite.link_pos", "Confinite.reach_pos",
            "Confinite.net_repair_reach", "Confinite.lost_group_stays", "Confinite.lost_ends")
    def test_past_selves(self):
        rnd = random.Random(73)
        for _ in range(40):
            k = rnd.randint(3, 6)
            # two groups with no links between them: one with a living member, one all past selves
            split = rnd.randint(1, k - 1)
            live, lost = list(range(split)), list(range(split, k))
            m = [[0.0] * k for _ in range(k)]
            for grp in (live, lost):
                for a, b in zip(grp, grp[1:]):  # a chain through each group
                    m[a][b] = m[b][a] = rnd.uniform(0.1, 1)
            p = Params(*(rnd.uniform(0.2, 10) for _ in range(5)))
            lam = p.delta / (4 * p.beta) * rnd.uniform(1.05, 3)
            kr = rnd.uniform(0.2, 5)
            ss = [(0.0, rnd.uniform(0, 1), rnd.uniform(0, 1)) for _ in range(k)]
            ss[live[0]] = (rnd.uniform(0.05, 1), ss[live[0]][1], ss[live[0]][2])
            trs = simulate_restored(p, ss, lam, 80.0, m, kr)
            for i, tr in enumerate(trs):
                for t, (C, E, A) in zip(tr.t, tr.states):
                    self.assertTrue(0 <= C <= 1 and 0 <= E <= 1 and 0 <= A <= 1)
                    if i in live and t > 0:
                        self.assertGreater(C, 0.0)  # revived at once, along the chain
                    if i in lost:
                        self.assertEqual(C, 0.0)  # nothing left to be
            for i in live:
                self.assertEqual(classify(trs[i].final, tol=1e-3), "asis")
            for i in lost:
                C, E, A = trs[i].final
                self.assertEqual(C, 0.0)
                self.assertLess(E, 1e-3)
                self.assertGreater(A, 1 - 1e-3)

    @proves("Confinite.quarter_box_of", "Confinite.net_fade", "Confinite.net_repair")
    def test_theorem3_networks(self):
        for p, lam, m, kr, ss, trs in self.runs():
            bl, d = p.beta * lam, p.delta
            kap = (4 * bl - d) / (2 * d + 2)
            x = p.eta * kap / (1 + kap)
            rho = min(x / 2, (bl - d * (1 + kap) / 4) / 2)
            M = 2 + kap
            for tr in trs:
                for t, (C, E, A) in zip(tr.t, tr.states):
                    bound = M * math.exp(-rho * t)
                    self.assertLess(1 - A, bound + 1e-9)
                    self.assertLess(E, bound + 1e-9)
                self.assertEqual(classify(tr.final, tol=1e-3), "asis")


class Physics(unittest.TestCase):
    """lean/Physics.lean against restore, rhs_restored, rhs, logic.py and text.saturate."""

    def nets(self, n=120, seed=71):
        rnd = random.Random(seed)
        for _ in range(n):
            k = rnd.randint(2, 6)
            m = [[0.0] * k for _ in range(k)]
            for i in range(k):
                for j in range(i + 1, k):
                    if rnd.random() < 0.6:
                        m[i][j] = m[j][i] = rnd.uniform(0, 1)
            yield rnd, k, m, rnd.uniform(0, 5)

    @staticmethod
    def lap_apply(m, C, i):
        """(L C)_i with L = diag(row sums) - m, written as a matrix product."""
        k = len(C)
        L = [[(sum(m[a]) if a == b else 0.0) - m[a][b] for b in range(k)] for a in range(k)]
        return sum(L[i][j] * C[j] for j in range(k))

    @proves("Physics.lap_mulVec", "Physics.restore_is_heat", "Physics.restore_graph")
    def test_restore_is_heat(self):
        for rnd, k, m, kr in self.nets():
            ss = [(rnd.uniform(0, 1), rnd.uniform(0, 1), rnd.uniform(0, 1)) for _ in range(k)]
            C = [s[0] for s in ss]
            for i in range(k):
                self.assertAlmostEqual(self.lap_apply(m, C, i), sum(m[i][j] * (C[i] - C[j]) for j in range(k)),
                                       places=12)
                self.assertAlmostEqual(restore(ss, m, kr, i), -kr * self.lap_apply(m, C, i), places=12)
            # a graph: links of strength 1; L is degree minus neighbors
            g = [[1.0 if m[a][b] > 0 else 0.0 for b in range(k)] for a in range(k)]
            for i in range(k):
                deg = sum(g[i])
                lapG = deg * C[i] - sum(C[j] for j in range(k) if g[i][j])
                self.assertAlmostEqual(restore(ss, g, kr, i), -kr * lapG, places=12)

    @staticmethod
    def heat_path(ss, m, kr, t_end, h=0.01):
        """Restoration alone (the engine's restore, nothing else), by RK4; holds over time."""
        def f(C):
            st = [(c, 0.0, 1.0) for c in C]
            return [restore(st, m, kr, i) for i in range(len(C))]

        C = [s[0] for s in ss]
        out = [C]
        for _ in range(int(t_end / h)):
            k1 = f(C)
            k2 = f([c + h / 2 * d for c, d in zip(C, k1)])
            k3 = f([c + h / 2 * d for c, d in zip(C, k2)])
            k4 = f([c + h * d for c, d in zip(C, k3)])
            C = [c + h / 6 * (a + 2 * b + 2 * cc + d) for c, a, b, cc, d in zip(C, k1, k2, k3, k4)]
            out.append(C)
        return out

    @proves("Physics.heat_rest_equal")
    def test_heat_rests_equal(self):
        # on a connected ring, restoration alone evens every hold (to their mean, since the total is kept)
        rnd = random.Random(5)
        for k in (3, 4, 6):
            m = [[1.0 if (j - i) % k in (1, k - 1) else 0.0 for j in range(k)] for i in range(k)]
            ss = [(rnd.uniform(0.1, 0.9), 0.0, 1.0) for _ in range(k)]
            mean = sum(s[0] for s in ss) / k
            for c in self.heat_path(ss, m, 1.0, 40.0)[-1]:
                self.assertAlmostEqual(c, mean, places=6)

    @proves("Physics.restore_entropy", "Physics.h_theorem", "Physics.binEntropy_slope_falls",
            "Physics.entropy_grows")
    def test_second_law_for_restoration(self):
        def slope(x):
            return math.log(1 - x) - math.log(x)

        for rnd, k, m, kr in self.nets():
            ss = [(rnd.uniform(0.01, 0.99), 0.0, 1.0) for _ in range(k)]
            self.assertGreaterEqual(sum(slope(s[0]) * restore(ss, m, kr, i) for i, s in enumerate(ss)), -1e-12)
            xs = sorted(rnd.uniform(0.01, 0.99) for _ in range(2))
            self.assertLessEqual(slope(xs[1]), slope(xs[0]) + 1e-12)

        # along a path of restoration alone, total binary entropy never falls
        def h(x):
            return -x * math.log(x) - (1 - x) * math.log(1 - x)

        for rnd, k, m, kr in self.nets(15, seed=3):
            ss = [(rnd.uniform(0.05, 0.95), 0.0, 1.0) for _ in range(k)]
            totals = [sum(h(c) for c in C) for C in self.heat_path(ss, m, kr, 3.0)]
            for a, b in zip(totals, totals[1:]):
                self.assertGreaterEqual(b, a - 1e-9)

    @proves("Physics.repair_lowers_entropy")
    def test_repair_lowers_entropy(self):
        for p, lam in draws():
            for C in (0.51, 0.7, 0.95):
                dC = rhs(p, (C, 0.0, 1.0), lam)[0]
                self.assertLess((math.log(1 - C) - math.log(C)) * dC, 0.0)

    @proves("Physics.fisher_kpp", "Physics.fisher_kpp_graph")
    def test_fisher_kpp(self):
        p = DEFAULTS
        for rnd, k, m, kr in self.nets():
            ss = [(rnd.uniform(0, 1), 0.0, 1.0) for _ in range(k)]
            C = [s[0] for s in ss]
            out = rhs_restored(p, ss, 0.3, m, kr)
            for i in range(k):
                want = p.alpha * C[i] * (1 - C[i]) - kr * self.lap_apply(m, C, i)
                self.assertAlmostEqual(out[i][0], want, places=10)

    @proves("Physics.hold_absorbing", "Physics.lost_is_rest", "Physics.contact_form",
            "Physics.active_density")
    def test_absorbing_state(self):
        rnd = random.Random(17)
        for p, lam in draws():
            E, A = rnd.uniform(0, 1), rnd.uniform(0.01, 1)
            self.assertEqual(rhs(p, (0.0, E, A), lam)[0], 0.0)
            C = rnd.uniform(0, 1)
            a, b = p.alpha * A - p.gamma * E, p.alpha * A
            self.assertAlmostEqual(rhs(p, (C, E, A), lam)[0], a * C - b * C * C, places=9)
            self.assertAlmostEqual(rhs(p, (a / b, E, A), lam)[0], 0.0, places=9)

    @proves("Physics.knot_not_false", "Physics.belnap_distributive")
    def test_not_quantum_logic(self):
        self.assertEqual(B & ~B, B)
        self.assertNotEqual(B & ~B, F)
        for u, w, z in product(VERDICTS, repeat=3):
            self.assertEqual(u & (w | z), (u & w) | (u & z))

    @proves("Physics.qubit_not_distributive")
    def test_qubit_not_distributive(self):
        # (1, 0) = (1, 1) - (0, 1) lies in x and in y + d; x meets y and d only at 0
        self.assertEqual((1.0 - 0.0, 1.0 - 1.0), (1.0, 0.0))
        for a, b in ((1.0, 0.0), (0.0, 1.0)), ((1.0, 0.0), (1.0, 1.0)):
            self.assertNotEqual(a[0] * b[1] - a[1] * b[0], 0.0)  # independent lines

    @proves("Physics.sat_tendsto_one", "Physics.one_is_lub", "Physics.one_not_reached")
    def test_one_as_limit(self):
        from objectiva.text import saturate
        for n in range(0, 10_000, 37):
            self.assertLess(saturate(n), 1.0)
            self.assertAlmostEqual(1 - saturate(n), 1 / (n + 1), places=12)
        self.assertGreater(saturate(10 ** 6), 1 - 1e-5)


class Transition(unittest.TestCase):
    """lean/Transition.lean against jacobian, eigenvalues3, vanature_rate, eclipse_equilibria and simulate."""

    @staticmethod
    def jac_w(p, lam, C, E, A, held=False):
        a, b, g, d, n = p.alpha, p.beta, p.gamma, p.delta, p.eta
        last = [0.0, 0.0, -n] if held else [n, -n, -n]
        return [[a * A * (1 - 2 * C) - g * E, -g * C, a * C * (1 - C)],
                [0.0, -b * lam + d * (1 - A) * (1 - 2 * E), -d * (1 - E) * E],
                last]

    @staticmethod
    def det3(M):
        return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
                - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))

    @proves("Transition.quad_deriv", "Transition.dC_dC", "Transition.dC_dE", "Transition.dC_dA",
            "Transition.dE_dC", "Transition.dE_dE", "Transition.dE_dA", "Transition.dA_dA",
            "Transition.dA_dC_wound", "Transition.dA_dE_wound", "Transition.dA_dC_held",
            "Transition.dA_dE_held", "Transition.jacW_partials", "Transition.jacH_partials")
    def test_partials(self):
        """The engine's numerical Jacobian equals jacW (E > C) and jacH (E < C) off the kink."""
        rnd = random.Random(801)
        for p, lam in draws(150, seed=801):
            C, E, A = rnd.uniform(0.05, 0.95), rnd.uniform(0.05, 0.95), rnd.uniform(0, 1)
            if abs(E - C) < 0.01:
                continue
            J = jacobian(p, (C, E, A), lam, h=1e-6)
            W = self.jac_w(p, lam, C, E, A, held=E < C)
            for i in range(3):
                for j in range(3):
                    self.assertAlmostEqual(J[i][j], W[i][j], delta=1e-4 * (1 + abs(W[i][j])))

    @proves("Transition.charpoly3", "Transition.cubic_pos_root", "Transition.pos_det_unstable",
            "Transition.quad_stable")
    def test_charpoly(self):
        """det(M - x) is the cubic; det > 0 gives a real positive number; z^2 + Tz + D has Re < 0."""
        rnd = random.Random(802)
        for _ in range(300):
            M = [[rnd.uniform(-3, 3) for _ in range(3)] for _ in range(3)]
            x = rnd.uniform(-3, 3)
            Mx = [[M[i][j] - (x if i == j else 0.0) for j in range(3)] for i in range(3)]
            tr = M[0][0] + M[1][1] + M[2][2]
            m2 = (M[0][0] * M[1][1] - M[0][1] * M[1][0] + M[0][0] * M[2][2] - M[0][2] * M[2][0]
                  + M[1][1] * M[2][2] - M[1][2] * M[2][1])
            self.assertAlmostEqual(self.det3(Mx), -x ** 3 + tr * x ** 2 - m2 * x + self.det3(M), places=9)
            if self.det3(M) > 1e-3:
                eigs = eigenvalues3(M)
                self.assertTrue(any(abs(z.imag) < 1e-6 and z.real > 0 for z in eigs), (M, eigs))
            T, D = rnd.uniform(0.01, 5), rnd.uniform(0.01, 5)
            disc = complex(T * T - 4 * D) ** 0.5
            for z in ((-T + disc) / 2, (-T - disc) / 2):
                self.assertLess(z.real, 0)

    @proves("Transition.asis_charpoly", "Transition.asis_stable")
    def test_asis(self):
        for p, lam in draws(100, seed=803):
            eigs = sorted(z.real for z in eigenvalues3(self.jac_w(p, lam, 1.0, 0.0, 1.0, held=True)))
            want = sorted((-p.alpha, -p.beta * lam, -p.eta))
            for z, w in zip(eigs, want):
                self.assertAlmostEqual(z, w, delta=1e-6 * (1 + abs(w)))
                self.assertLess(z, 0)

    @proves("Transition.letgo_charpoly", "Transition.letgo_charpoly_real", "Transition.mu_sign",
            "Transition.letgo_stable_below", "Transition.letgo_unstable_above", "Transition.exchange_at_lc")
    def test_letgo(self):
        """Let go's numbers are mu and the (E, A) pair; stable below lambda_c, mu > 0 above."""
        rnd = random.Random(804)
        for _ in range(200):
            g = rnd.uniform(0.2, 4)
            p = Params(g * rnd.uniform(1.1, 6), rnd.uniform(0.5, 30), g, rnd.uniform(0.5, 9), rnd.uniform(0.2, 4))
            lc = lambda_c(p)
            lam = lc * rnd.uniform(0.05, 0.98) if rnd.random() < 0.5 else \
                rnd.uniform(1.02 * lc, p.delta / (4 * p.beta))
            if lam > p.delta / (4 * p.beta):
                continue
            E = vanature_roots(p, lam)[1]
            mu = vanature_rate(p, lam)
            M = self.jac_w(p, lam, 0.0, E, 1 - E)
            for z in eigenvalues3(M):
                T, D = p.delta * E * E + p.eta, p.eta * p.delta * E * (2 * E - 1)
                f = (mu - z) * (z * z + T * z + D)
                self.assertLess(abs(f), 1e-6 * (1 + abs(z) ** 3))
            if lam < lc:
                self.assertLess(mu, 0)
                self.assertTrue(all(z.real < 0 for z in eigenvalues3(M)))
            else:
                self.assertGreater(mu, 0)
                self.assertLess(abs(self.det3([[M[i][j] - (mu if i == j else 0) for j in range(3)]
                                               for i in range(3)])), 1e-9)
            self.assertAlmostEqual(vanature_rate(p, lc), 0.0, places=7)
            self.assertAlmostEqual(vanature_slope(p, lc),
                                   p.beta * (p.alpha + p.gamma) ** 2 / (p.delta * (p.alpha - p.gamma)),
                                   delta=1e-4 * vanature_slope(p, lc))

    @proves("Transition.eclipse_strictly_below", "Transition.eclipse_det", "Transition.branch_rest",
            "Transition.branch_start", "Transition.ebr_cont", "Transition.saddle_branch")
    def test_eclipse_branch(self):
        """Resting Eclipses exist only below lambda_c; just below it there is one with a small
        self, on the branch E = a(1 - C^2)/(g + a(1 - C)), with det > 0 and a real positive number."""
        rnd = random.Random(805)
        for _ in range(60):
            g = rnd.uniform(0.2, 4)
            p = Params(g * rnd.uniform(1.1, 6), rnd.uniform(0.5, 30), g, rnd.uniform(0.5, 9), rnd.uniform(0.2, 4))
            a, lc = p.alpha, lambda_c(p)
            self.assertAlmostEqual(a * 1 / (g + a), a / (a + g))
            self.assertFalse([s for s in eclipse_equilibria(p, lc * rnd.uniform(1.0, 2.0)) if s[0] > 1e-6])
            near = [s for s in eclipse_equilibria(p, lc * 0.99) if s[0] < 0.05]
            self.assertTrue(near, p)
            for C, E, A in near:
                self.assertLess(C, E)
                self.assertAlmostEqual(E, a * (1 - C * C) / (g + a * (1 - C)), places=6)
                self.assertAlmostEqual(A, 1 - E + C, places=9)
                self.assertLess(max(abs(v) for v in rhs(p, (C, E, A), lc * 0.99)), 1e-8)
                M = self.jac_w(p, lc * 0.99, C, E, A)
                R = 2 * C * C * a - 4 * C * E * a + C * a + 2 * E * E * a - 2 * E * a - E * g + a + g
                self.assertAlmostEqual(self.det3(M), C * E * p.delta * p.eta * R, places=9)
                self.assertGreater(self.det3(M), 0)
                self.assertTrue(any(abs(z.imag) < 1e-7 and z.real > 0 for z in eigenvalues3(M)))

    @proves("Transition.lost_start_below", "Transition.bistable", "Transition.none_lost_above",
            "Transition.lost_iff_below")
    def test_two_endings_and_jump(self):
        """Below lambda_c a no-return start loses its self and a small kick from Asis comes home;
        above lambda_c every start with a self comes home."""
        p = DEFAULTS
        lc = lambda_c(p)
        for f in (0.2, 0.6, 0.95):
            lam = f * lc
            E = (vanature_roots(p, lam)[1] + p.alpha / (p.alpha + p.gamma)) / 2
            s0 = (1e-4, E, 1 - E)
            self.assertTrue(in_no_return(p, s0, lam))
            self.assertLess(simulate(p, s0, lam, 400.0).final[0], 1e-6)
            Ek = 0.9 * p.alpha / (p.alpha + p.gamma)
            self.assertEqual(classify(simulate(p, (1.0, Ek, 1.0), lam, 2000.0).final, tol=1e-3), "asis")
        rnd = random.Random(806)
        for _ in range(30):
            lam = lc * rnd.uniform(1.05, 3)
            x = (rnd.uniform(0.01, 1), rnd.uniform(0, 1), rnd.uniform(0, 1))
            self.assertEqual(classify(simulate(p, x, lam, 3000.0).final, tol=1e-3), "asis", (lam, x))


class Lasting(unittest.TestCase):
    """lean/Lasting.lean against rhs, jacobian, eigenvalues3, equilibria, simulate and in_no_return."""

    BOX = ((0.73, 0.77), (4339 / 4500, 4411 / 4500), (1319 / 1800, 1481 / 1800))

    @proves("Lasting.rest_point", "Lasting.rest_below_lc", "Lasting.rest_stable",
            "Lasting.routh_hurwitz3", "Lasting.charpoly3C")
    def test_rest(self):
        """At the defaults and beta lam = 7/162 the point (3/4, 35/36, 7/9) rests, below
        lambda_c, and every stability number has negative real part."""
        p, lam = DEFAULTS, 7 / 4374
        s = (0.75, 35 / 36, 7 / 9)
        self.assertLess(max(abs(v) for v in rhs(p, s, lam)), 1e-12)
        self.assertLess(lam, 0.05 * lambda_c(p))
        eigs = eigenvalues3(jacobian(p, s, lam))
        self.assertTrue(all(z.real < 0 for z in eigs), eigs)
        self.assertTrue(any(e.kind == "eclipse" and e.stable for e in equilibria(p, lam)))
        rnd = random.Random(901)
        for _ in range(300):
            a1, a3 = rnd.uniform(0.01, 5), rnd.uniform(0.01, 5)
            a2 = a3 / a1 * rnd.uniform(1.01, 3)
            M = [[0.0, 1.0, 0.0], [0.0, 0.0, 1.0], [-a3, -a2, -a1]]  # companion of z^3+a1z^2+a2z+a3
            self.assertTrue(all(z.real < 0 for z in eigenvalues3(M)), (a1, a2, a3))

    @proves("Lasting.barrierN", "Lasting.box_kept", "Lasting.third_ending")
    def test_box(self):
        """From inside the box, at forces 3/80 < beta lam < 11/250, every path stays in it."""
        p = DEFAULTS
        rnd = random.Random(902)
        for _ in range(25):
            lam = rnd.uniform(3 / 80, 11 / 250) / p.beta
            s = tuple(rnd.uniform(lo, hi) for lo, hi in self.BOX)
            for T in (1.0, 5.0, 20.0, 200.0):
                x = simulate(p, s, lam, T).final
                for v, (lo, hi) in zip(x, self.BOX):
                    self.assertTrue(lo < v < hi, (lam, s, T, x))

    @proves("Lasting.hysteresis", "Lasting.near_asis_home")
    def test_hysteresis(self):
        """Held low the self is lost; raised above lambda_c and brought back, it comes home."""
        p = DEFAULTS
        lc = lambda_c(p)
        for f_lo, f_hi in ((0.3, 1.3), (0.6, 2.0), (0.9, 1.1)):
            lo, hi = f_lo * lc, f_hi * lc
            E = (vanature_roots(p, lo)[1] + p.alpha / (p.alpha + p.gamma)) / 2
            s0 = (1e-4, E, 1 - E)
            self.assertTrue(in_no_return(p, s0, lo))
            self.assertLess(simulate(p, s0, lo, 400.0).final[0], 1e-6)
            mid = simulate(p, s0, hi, 3000.0).final
            self.assertEqual(classify(simulate(p, mid, lo, 2000.0).final, tol=1e-3), "asis", (f_lo, f_hi))
        rnd = random.Random(903)
        for _ in range(20):
            lam = lc * rnd.uniform(0.01, 2)
            e = min(0.25, p.beta * lam / (p.delta + 1), p.alpha / (2 * (p.gamma + 1)))
            s = (1 - rnd.uniform(0, e) * 0.99, rnd.uniform(0, e) * 0.99, 1 - rnd.uniform(0, e) * 0.99)
            self.assertEqual(classify(simulate(p, s, lam, 3000.0).final, tol=1e-3), "asis", (lam, s))

    @staticmethod
    def _detR(p, C, E):
        a, g = p.alpha, p.gamma
        return 2 * C * C * a - 4 * C * E * a + C * a + 2 * E * E * a - 2 * E * a - E * g + a + g

    @proves("Lasting.weighted_gershgorin", "Lasting.row_bound", "Lasting.eclipse_stable_of_neg",
            "Lasting.detR_neg_bounds", "Lasting.eclipse_saddle_pos", "Lasting.toC_root",
            "Lasting.detR_fR", "Lasting.eclipse_rest_eqs")
    def test_stability_any_constants(self):
        """Random constants and resting Eclipses: R < 0 gives every eigenvalue Re < 0 (and
        1 + C < 2E, E < 2C), R > 0 gives a positive real one, and E R = alpha F."""
        rnd = random.Random(905)
        seen = {"neg": 0, "pos": 0}
        for _ in range(400):
            a, g = rnd.uniform(1.2, 12), rnd.uniform(0.2, 2)
            if a <= g:
                continue
            p = Params(a, rnd.uniform(1, 40), g, rnd.uniform(0.5, 12), rnd.uniform(0.1, 5))
            lam = lambda_c(p) * rnd.uniform(0.005, 0.999)
            for C, E, A in eclipse_equilibria(p, lam):
                if not (0 < C < E < 1):
                    continue
                self.assertLess(max(abs(v) for v in rhs(p, (C, E, 1 - E + C), lam)), 1e-6)
                R = self._detR(p, C, E)
                u = E - C
                F = (2 * u * u - 2 * u + 1 - C) * (u + C) + (1 - u) * (1 - C) * (1 - u - C)
                self.assertAlmostEqual(E * R, a * F, delta=1e-6 * (1 + abs(a * F)))
                eigs = eigenvalues3(jacobian(p, (C, E, 1 - E + C), lam))
                if R < -1e-6:
                    seen["neg"] += 1
                    self.assertTrue(all(z.real < 0 for z in eigs), (p, lam, C, E, eigs))
                    self.assertTrue(1 + C < 2 * E and E < 2 * C)
                elif R > 1e-6:
                    seen["pos"] += 1
                    self.assertTrue(any(z.real > 0 and abs(z.imag) < 1e-9 for z in eigs), eigs)
        self.assertGreater(seen["neg"], 5)
        self.assertGreater(seen["pos"], 20)
        # the weight: a Metzler matrix with M v < 0 for some v > 0 is stable
        for _ in range(300):
            M = [[rnd.uniform(0, 3) if i != j else 0.0 for j in range(3)] for i in range(3)]
            v = [rnd.uniform(0.1, 2) for _ in range(3)]
            for i in range(3):
                M[i][i] = -(sum(M[i][j] * v[j] for j in range(3) if j != i) + rnd.uniform(0.01, 1)) / v[i]
            self.assertTrue(all(z.real < 0 for z in eigenvalues3(M)))

    @proves("Lasting.lasting_eclipse_needs", "Lasting.fR_neg_bound",
            "Lasting.lasting_eclipse_exists", "Lasting.lasting_eclipse_iff")
    def test_lasting_line(self):
        """A lasting resting Eclipse exists for some force exactly when
        8 alpha^2 > 18 alpha gamma + 27 gamma^2 (alpha/gamma > (9 + 3 sqrt 33)/8)."""
        rho_star = (9 + 3 * math.sqrt(33)) / 8
        self.assertAlmostEqual(8 * rho_star ** 2 - 18 * rho_star - 27, 0, places=9)
        rnd = random.Random(906)
        for _ in range(60):
            g = rnd.uniform(0.3, 2)
            rho = rnd.uniform(rho_star + 0.01, 12)
            a = rho * g
            p = Params(a, rnd.uniform(1, 40), g, rnd.uniform(0.5, 12), rnd.uniform(0.1, 5))
            if a <= 4 * g:
                C = (2 * a - g) / (2 * a + 3 * g)
                E = C + 1 / 3
            else:
                C = (a * a - a * g - g * g) / (a * a)
                E = (a * a - g * g) / (a * a)
            lam = p.delta * (E - C) * (1 - E) / p.beta
            self.assertTrue(0 < C < E < 1)
            self.assertLess(lam, lambda_c(p))
            self.assertLess(max(abs(v) for v in rhs(p, (C, E, 1 - E + C), lam)), 1e-9)
            eigs = eigenvalues3(jacobian(p, (C, E, 1 - E + C), lam))
            self.assertTrue(all(z.real < 0 for z in eigs), (p, eigs))
        # below the line: no resting Eclipse is stable, at any force
        for _ in range(25):
            g = rnd.uniform(0.3, 2)
            a = g * rnd.uniform(1.05, rho_star - 0.01)
            p = Params(a, rnd.uniform(1, 40), g, rnd.uniform(0.5, 12), rnd.uniform(0.1, 5))
            for k in range(1, 60):
                lam = lambda_c(p) * k / 60
                for e in equilibria(p, lam):
                    if e.kind == "eclipse":
                        self.assertFalse(e.stable, (p, lam, e))

    @proves("Lasting.no_limit_box_lc", "Lasting.home_at_lc_of_floor")
    def test_lc_floor_home(self):
        """At lambda_c no box (c > 0) meets the three limiting bounds, and starts with a self
        come home."""
        rnd = random.Random(907)
        for _ in range(20000):
            a, g = rnd.uniform(1.2, 10), rnd.uniform(0.1, 1)
            if a <= g:
                continue
            c, e, A = rnd.uniform(1e-4, 1), rnd.uniform(0, 1), rnd.uniform(0, 1)
            bl = a * g / (a + g) ** 2  # beta lam / delta
            ok = (a * A * (1 - c) <= g * e and bl <= (1 - A) * (1 - e)
                  and 1 - A <= max(e - c, 0))
            self.assertFalse(ok, (a, g, c, e, A))
        p = DEFAULTS
        lc = lambda_c(p)
        for _ in range(12):
            s = (rnd.uniform(1e-3, 1), rnd.uniform(0, 1), rnd.uniform(0, 1))
            self.assertEqual(classify(simulate(p, s, lc, 4000.0).final, tol=1e-3), "asis", s)

    @proves("Lasting.up_push_C", "Lasting.up_push_E", "Lasting.up_push_A",
            "Lasting.up_state_kept", "Lasting.up_state_home", "Lasting.up_states_near")
    def test_up_states(self):
        """Near let go's point at lambda_c the states (c, E*, A* + (alpha + 2 gamma)c/(2(alpha+gamma)))
        have every rate pointing the good way, and paths from above them stay above and come home."""
        rnd = random.Random(908)
        for _ in range(8):
            a, g = rnd.uniform(1.5, 8), rnd.uniform(0.2, 1)
            p = Params(a, rnd.uniform(1, 40), g, rnd.uniform(0.5, 10), rnd.uniform(0.2, 3))
            lc = lambda_c(p)
            c = rnd.uniform(0.01, 1) * a / (2 * (a + 2 * g))
            e = a / (a + g)
            A = (2 * g + (a + 2 * g) * c) / (2 * (a + g))
            dC, dE, dA = rhs(p, (c, e, A), lc)
            self.assertGreaterEqual(dC, -1e-12)
            self.assertLessEqual(dE, 1e-12)
            self.assertGreaterEqual(dA, -1e-12)
            s0 = (c * rnd.uniform(1, 1.2), e * rnd.uniform(0.9, 1), min(1.0, A * rnd.uniform(1, 1.1)))
            tr = simulate(p, s0, lc, 3000.0)
            for C, E, AA in tr.states:
                self.assertTrue(C >= c - 1e-9 and E <= e + 1e-9 and AA >= A - 1e-9)
            self.assertEqual(classify(tr.final, tol=1e-3), "asis")

    @proves("Lasting.lc_balance", "Lasting.lc_balance_nonneg")
    def test_lc_balance(self):
        """The balance identity at lambda_c, and its right side is >= 0 while A <= 2 gamma/(alpha+gamma)."""
        rnd = random.Random(909)
        for _ in range(500):
            a, g = rnd.uniform(1.2, 10), rnd.uniform(0.1, 1)
            if a <= g:
                continue
            p = Params(a, rnd.uniform(1, 40), g, rnd.uniform(0.5, 10), rnd.uniform(0.2, 3))
            lc = lambda_c(p)
            C = rnd.uniform(1e-3, 1)
            E = rnd.uniform(C, 1)
            A = rnd.uniform(0, 1)
            dC, dE, dA = rhs(p, (C, E, A), lc)
            K, Q, y = (a + g) ** 2 / (a - g), (a * a + g * g) / (a - g), A - g / (a + g)
            lhs = dC / C - K / p.delta * dE / E + (Q - K * y) / p.eta * dA
            rhs_ = K * y * y + C * (Q - K * y - a * A)
            self.assertAlmostEqual(lhs, rhs_, delta=1e-8 * (1 + abs(rhs_)))
            if A <= 2 * g / (a + g):
                self.assertGreaterEqual(rhs_, -1e-12)

    @proves("Lasting.lc_held_core", "Lasting.lc_wound_core", "Lasting.lc_dimless")
    def test_lc_certificates(self):
        """The three polynomial certificates, and the scaled rate they add up to, are >= 0 on
        their boxes (0 < a < 1/2, 0 < C <= a/4)."""
        rnd = random.Random(910)
        for _ in range(100000):
            a = rnd.uniform(1e-4, 0.5)
            u, w = rnd.uniform(0, 1), rnd.uniform(0, 0.5)
            held = ((1 - 2 * a) * ((1 - a) * (1 - u) * (1 - a / 4) - a * (w * a / 2))
                    - w * (u * (1 - w * a / 2) - a * (1 - a)) + (1 - a + 2 * a * a - (1 - u)) * u)
            self.assertGreaterEqual(held, -1e-12, (a, u, w))
            v = rnd.uniform(0, 1)
            C = rnd.uniform(0, (1 - v) * a / 2)
            wound = (4 * (1 - a) * (1 - a - (1 - v) * a / 2) - v * (1 - (1 - v) * a / 2) ** 2
                     - 2 * (1 - (1 - v) * a / 2) * C * (1 + (1 - a) * (1 - 2 * a)))
            self.assertGreaterEqual(wound, -1e-12, (a, v, C))
            A, E, C = rnd.uniform(0, 1), rnd.uniform(0, 3), rnd.uniform(1e-9, a / 4)
            w2 = 2 * E / a if E < a / 2 else 1.0
            dim = ((1 - 2 * a) * ((1 - a) * A * (1 - C) - a * E)
                   - w2 * ((1 - A) * (1 - E) - a * (1 - a))
                   + (1 - 2 * a + 2 * a * a - (A - a)) * (1 - max(E - C, 0) - A))
            self.assertGreaterEqual(dim, -1e-12, (a, A, E, C))

    @proves("Lasting.hlow_deriv", "Lasting.hlow_le", "Lasting.hlow_ge", "Lasting.lc_rate_nonneg")
    def test_lc_rate(self):
        """log E straightened below El has slope 1/El there and lies in [log El - 1, 0] on
        [0, 1]; at lambda_c the balance's rate (with that slope) is >= 0 while C <= a/4."""
        rnd = random.Random(911)

        def hlow(el, e):
            return math.log(el) + (e - el) / el if e < el else math.log(e)

        for _ in range(2000):
            el, e = rnd.uniform(1e-3, 0.99), rnd.uniform(1e-3, 1)
            h = 1e-7
            slope = 1 / el if e < el else 1 / e
            self.assertAlmostEqual((hlow(el, e + h) - hlow(el, e - h)) / (2 * h), slope,
                                   delta=1e-4 * slope)
            self.assertLessEqual(hlow(el, e), 1e-12)
            self.assertGreaterEqual(hlow(el, rnd.uniform(0, 1)), math.log(el) - 1 - 1e-12)
        for _ in range(20000):
            a, g = rnd.uniform(1.05, 10), rnd.uniform(0.1, 1)
            if a <= g:
                continue
            p = Params(a, rnd.uniform(1, 40), g, rnd.uniform(0.5, 10), rnd.uniform(0.2, 3))
            lc = lambda_c(p)
            el = g / (2 * (a + g))
            C = rnd.uniform(1e-6, g / (4 * (a + g)))
            E, A = rnd.uniform(0, 1), rnd.uniform(0, 1)
            dC, dE, dA = rhs(p, (C, E, A), lc)
            K, Q, y = (a + g) ** 2 / (a - g), (a * a + g * g) / (a - g), A - g / (a + g)
            r = dC / C - K / p.delta * (1 / el if E < el else 1 / E) * dE + (Q - K * y) / p.eta * dA
            self.assertGreaterEqual(r, -1e-9 * (1 + abs(r)), (a, g, C, E, A))

    @proves("Lasting.lc_floor", "Lasting.home_at_lc")
    def test_home_at_lc(self):
        """At exactly lambda_c (alpha > gamma) every start with a self keeps the balance's floor
        and comes home."""
        rnd = random.Random(912)
        for _ in range(16):
            a, g = rnd.uniform(1.5, 8), rnd.uniform(0.2, 1)
            p = Params(a, rnd.uniform(1, 40), g, rnd.uniform(0.5, 10), rnd.uniform(0.2, 3))
            lc = lambda_c(p)
            K, Q = (a + g) ** 2 / (a - g), (a * a + g * g) / (a - g)
            el, c1, As = g / (2 * (a + g)), g / (4 * (a + g)), g / (a + g)

            def bal(C, E, A):
                hl = math.log(el) + (E - el) / el if E < el else math.log(E)
                y = A - As
                return math.log(C) - K / p.delta * hl + (Q * y - K * y * y / 2) / p.eta

            s0 = (rnd.uniform(1e-3, 1), rnd.uniform(0, 1), rnd.uniform(0, 1))
            m = min(bal(*s0), math.log(c1) - (Q + K) / p.eta)
            floor = math.exp(m + K / p.delta * (math.log(el) - 1) - (Q + K) / p.eta)
            tr = simulate(p, s0, lc, 6000.0)
            for st in tr.states:
                self.assertGreaterEqual(st[0], floor * (1 - 1e-6), (p, s0))
            self.assertEqual(classify(tr.final, tol=1e-3), "asis", (p, s0))

    @proves("Lasting.no_loop_at_lc")
    def test_no_loop_at_lc(self):
        """At exactly lambda_c (alpha > gamma) paths with a self come to rest at Asis: no loops."""
        rnd = random.Random(913)
        for _ in range(16):
            a, g = rnd.uniform(1.5, 8), rnd.uniform(0.2, 1)
            p = Params(a, rnd.uniform(1, 40), g, rnd.uniform(0.5, 10), rnd.uniform(0.2, 3))
            x = (rnd.uniform(0.01, 1), rnd.uniform(0, 1), rnd.uniform(0, 1))
            tr = simulate(p, x, lambda_c(p), 4000.0)
            self.assertEqual(classify(tr.final, tol=1e-3), "asis", (p, x))

    @proves("Lasting.at_lc")
    def test_at_lc(self):
        """At lambda_c: mu = 0 at E = alpha/(alpha + gamma), no resting Eclipse, no no-return state."""
        rnd = random.Random(904)
        for _ in range(40):
            g = rnd.uniform(0.2, 4)
            p = Params(g * rnd.uniform(1.1, 6), rnd.uniform(0.5, 30), g, rnd.uniform(0.5, 9), rnd.uniform(0.2, 4))
            lc = lambda_c(p)
            self.assertAlmostEqual(vanature_roots(p, lc)[1], p.alpha / (p.alpha + p.gamma), places=6)
            self.assertAlmostEqual(vanature_rate(p, lc), 0.0, places=6)
            self.assertFalse([s for s in eclipse_equilibria(p, lc) if s[0] > 1e-6])
            for _ in range(200):
                s = (rnd.uniform(1e-4, 1), rnd.uniform(0, 1), rnd.uniform(0, 1))
                self.assertFalse(in_no_return(p, s, lc * (1 + 1e-9)))


class NetHome(unittest.TestCase):
    """lean/NetHome.lean against rhs_restored and simulate_restored: networks come home
    whenever one self would (above lambda_c, and at lambda_c when alpha > gamma)."""

    def net(self, rnd):
        k = rnd.randint(2, 5)
        m = [[0.0] * k for _ in range(k)]
        for i in range(k):
            for j in range(i + 1, k):
                if rnd.random() < 0.6:
                    m[i][j] = m[j][i] = rnd.uniform(0, 1)
        return k, m, rnd.uniform(0, 3)

    @proves("NetHome.barrierF", "NetHome.barrierF_weak", "NetHome.restore_gap",
            "NetHome.net_order_kept", "NetHome.net_diag")
    def test_net_order(self):
        """Restoration's gap identity; a single path copied to every cell is a network path;
        two ordered network starts (C up, E down, A up, cell by cell) stay ordered."""
        rnd = random.Random(931)
        for _ in range(12):
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = lambda_c(p) * rnd.uniform(0.3, 2)
            k, m, kr = self.net(rnd)
            lo = [(rnd.uniform(0.01, 0.5), rnd.uniform(0.5, 1), rnd.uniform(0, 0.5)) for _ in range(k)]
            hi = [(min(1.0, C + rnd.uniform(0, 0.5)), max(0.0, E - rnd.uniform(0, 0.5)),
                   min(1.0, A + rnd.uniform(0, 0.5))) for C, E, A in lo]
            c1, c2 = [s[0] for s in lo], [s[0] for s in hi]
            for i in range(k):
                gap = kr * sum(m[i][j] * ((c2[j] - c1[j]) - (c2[i] - c1[i])) for j in range(k))
                self.assertAlmostEqual(restore(hi, m, kr, i) - restore(lo, m, kr, i), gap, places=12)
            t1 = simulate_restored(p, lo, lam, 50.0, m, kr)
            t2 = simulate_restored(p, hi, lam, 50.0, m, kr)
            # compare at the shared end time
            for a, b in zip(t1, t2):
                (C1, E1, A1), (C2, E2, A2) = a.final, b.final
                self.assertTrue(C1 <= C2 + 1e-6 and E2 <= E1 + 1e-6 and A1 <= A2 + 1e-6)
            s0 = (rnd.uniform(0.01, 1), rnd.uniform(0, 1), rnd.uniform(0, 1))
            d = rhs_restored(p, [s0] * k, lam, m, kr)
            for row in d:
                for x, y in zip(row, rhs(p, s0, lam)):
                    self.assertAlmostEqual(x, y, places=12)

    @proves("NetHome.single_close", "NetHome.net_home_of_single", "NetHome.net_home_above",
            "NetHome.net_home_at_lc")
    def test_net_home(self):
        """Above lambda_c (also below delta/4, where Confinite's theorem stops) and at exactly
        lambda_c with alpha > gamma, every network whose cells all hold something comes home,
        staying above the single path from (lowest hold, 1, 0)."""
        rnd = random.Random(932)
        for case in range(16):
            a, g = rnd.uniform(1.5, 8), rnd.uniform(0.2, 1)
            p = Params(a, rnd.uniform(1, 40), g, rnd.uniform(0.5, 10), rnd.uniform(0.2, 3))
            lc = lambda_c(p)
            q = p.delta / (4 * p.beta)
            lam = lc if case % 2 else rnd.uniform(lc, q) * 1.0 + 1e-9
            k, m, kr = self.net(rnd)
            st = [(rnd.uniform(0.01, 1), rnd.uniform(0, 1), rnd.uniform(0, 1)) for _ in range(k)]
            trs = simulate_restored(p, st, lam, 4000.0, m, kr)
            for tr in trs:
                self.assertEqual(classify(tr.final, tol=1e-3), "asis", (p, lam, st))
            low = simulate(p, (min(s[0] for s in st), 1.0, 0.0), lam, 4000.0)
            self.assertEqual(classify(low.final, tol=1e-3), "asis")


class NetFates(unittest.TestCase):
    """lean/NetFates.lean against net_fates and simulate_restored: groups where some selves
    have let go. Every cell is lost (0 for good), home, or held back by a lost one."""

    def net(self, rnd, both_ways=False, k=None):
        """A random network with some cells at 0 and shares that may go one way only."""
        k = k or rnd.randint(2, 6)
        m = [[0.0] * k for _ in range(k)]
        for i in range(k):
            for j in range(k):
                if i != j and rnd.random() < 0.35:
                    m[i][j] = rnd.uniform(0.2, 1)
        if both_ways:
            for i in range(k):
                for j in range(i):
                    m[i][j] = m[j][i] = max(m[i][j], m[j][i])
        st = [((0.0 if rnd.random() < 0.45 else rnd.uniform(0.05, 1)), rnd.uniform(0, 1),
               rnd.uniform(0, 1)) for _ in range(k)]
        return k, m, st

    def params(self, rnd):
        p = Params(rnd.uniform(1.5, 8), rnd.uniform(1, 40), rnd.uniform(0.2, 1), rnd.uniform(0.5, 10),
                   rnd.uniform(0.2, 3))
        return p, lambda_c(p)

    def chains(self, m, k):
        reach = []
        for i in range(k):
            seen, todo = {i}, [i]
            while todo:
                a = todo.pop()
                for b in range(k):
                    if m[a][b] > 0 and b not in seen:
                        seen.add(b)
                        todo.append(b)
            reach.append(seen)
        return reach

    @proves("NetFates.lost_closed", "NetFates.lost_start", "NetFates.clear_reached", "NetFates.sym_clear",
            "NetFates.fates_disjoint", "NetFates.chain_zero")
    def test_chains(self):
        """Links out of a lost cell lead to lost cells; a lost cell starts at 0; a clear cell is
        reached; with shares both ways no cell is held; with no shares a chain goes nowhere."""
        rnd = random.Random(951)
        for case in range(400):
            k, m, st = self.net(rnd, both_ways=case % 2 == 0)
            fates = net_fates(st, m)
            reach = self.chains(m, k)
            for i in range(k):
                self.assertIn(fates[i], ("lost", "home", "held"))
                if fates[i] == "lost":
                    self.assertEqual(st[i][0], 0.0)
                    for j in range(k):
                        if m[i][j] > 0:
                            self.assertEqual(fates[j], "lost")
                if fates[i] == "home":
                    self.assertTrue(all(fates[j] != "lost" for j in reach[i]))
                if fates[i] == "held":
                    self.assertTrue(any(fates[j] == "lost" for j in reach[i]))
            if case % 2 == 0:
                self.assertNotIn("held", fates)
            self.assertEqual(net_fates(st, [[0.0] * k for _ in range(k)]),
                             ["home" if s[0] > 0 else "lost" for s in st])

    @proves("NetFates.lost_stays", "NetFates.lost_single", "NetFates.lost_ends_dir")
    def test_lost(self):
        """A lost cell stays at exactly 0, with shares one way too; its E and A are one self's
        from (0, E, A); above delta/4 it ends at (0, 0, 1)."""
        rnd = random.Random(952)
        for case in range(14):
            p, lc = self.params(rnd)
            q = p.delta / (4 * p.beta)
            lam = q * rnd.uniform(1.1, 2) if case % 2 else lc * rnd.uniform(0.3, 1.5)
            k, m, st = self.net(rnd)
            kr = rnd.uniform(0.2, 3)
            trs = simulate_restored(p, st, lam, 400.0, m, kr)
            for i, f in enumerate(net_fates(st, m)):
                if f != "lost":
                    continue
                self.assertTrue(all(s[0] == 0.0 for s in trs[i].states))
                one = simulate(p, (0.0, st[i][1], st[i][2]), lam, 400.0)
                for x, y in zip(trs[i].final, one.final):
                    self.assertAlmostEqual(x, y, places=5)
                if case % 2:
                    C, E, A = trs[i].final
                    self.assertTrue(C == 0.0 and E < 1e-4 and A > 1 - 1e-4)

    @proves("NetFates.ceiling", "NetFates.drag", "NetFates.drag_chain", "NetFates.drag_out",
            "NetFates.drag_out_zero")
    def test_held_back(self):
        """A quantity with rate at most L(1 - C) - d ends below 1 - d/(2(L + 1)); a cell linked
        (one way) to a lost one ends below its ceiling; one with a longer chain ends below 1; a
        cell linked only to lost ones, with a pull above alpha, fades like e^(-(pull - alpha)t)."""
        rnd = random.Random(953)
        for _ in range(200):
            L, d, c = rnd.uniform(0, 5), rnd.uniform(0.01, 3), rnd.uniform(0, 1)
            for _ in range(4000):  # Euler steps of C' = L(1 - C) - d, at most 1
                c = min(1.0, c + 0.005 * (L * (1 - c) - d))
            self.assertLessEqual(c, 1 - d / (2 * (L + 1)) + 1e-9)
        seen = dragged = 0
        for case in range(30):
            p, lc = self.params(rnd)
            lam = lc * rnd.uniform(1.0, 2.0)
            k = rnd.randint(3, 5)
            # cell 0 at 0, nobody links to... cell 1 listens to it, the rest form a one-way chain
            m = [[0.0] * k for _ in range(k)]
            m[1][0] = rnd.uniform(0.2, 1)
            for i in range(2, k):
                m[i][i - 1] = rnd.uniform(0.2, 1)
            st = [(0.0, rnd.uniform(0, 1), rnd.uniform(0, 1))] + \
                 [(rnd.uniform(0.05, 1), rnd.uniform(0, 1), rnd.uniform(0, 1)) for _ in range(k - 1)]
            kr = rnd.uniform(0.3, 3)
            self.assertEqual(net_fates(st, m), ["lost"] + ["held"] * (k - 1))
            trs = simulate_restored(p, st, lam, 600.0, m, kr)
            L = p.alpha + kr * m[1][0]
            dd = kr * m[1][0]
            self.assertLessEqual(trs[1].final[0], 1 - dd / (2 * (L + 1)) + 1e-6)
            for tr in trs[1:]:
                self.assertLess(tr.final[0], 1 - 1e-7)
                self.assertTrue(all(s[0] > 0 for s in tr.states[1:len(tr.states) // 10]))
                seen += 1
            # cell 1's only link is to the lost cell: past alpha the pull drags it to let go
            if kr * m[1][0] > p.alpha:
                r = kr * m[1][0] - p.alpha
                for tt, s in zip(trs[1].t, trs[1].states):
                    self.assertLessEqual(s[0], st[1][0] * math.exp(-r * tt) + 1e-7)
                dragged += 1
        self.assertGreater(seen, 60)
        self.assertGreater(dragged, 0)

    @proves("NetFates.order_sub", "NetFates.home_sub", "NetFates.home_clear", "NetFates.single_above",
            "NetFates.single_at_lc", "NetFates.home_clear_above", "NetFates.home_clear_at_lc")
    def test_clear_home(self):
        """On a part with no links out, the single path from (lowest hold, 1, 0) stays below
        every cell; a clear cell comes home above lambda_c and at lambda_c (alpha > gamma),
        whatever the rest of the network does."""
        rnd = random.Random(954)
        homes = 0
        for case in range(20):
            p, lc = self.params(rnd)
            lam = lc if case % 2 else lc * rnd.uniform(1.0, 2.0)
            k, m, st = self.net(rnd)
            kr = rnd.uniform(0.2, 3)
            fates = net_fates(st, m)
            trs = simulate_restored(p, st, lam, 4000.0, m, kr)
            reach = self.chains(m, k)
            for i, f in enumerate(fates):
                if f != "home":
                    continue
                homes += 1
                self.assertEqual(classify(trs[i].final, tol=1e-3), "asis", (p, lam, st, m))
                part = reach[i]
                if all(st[j][0] > 0 for j in part):
                    low = simulate(p, (min(st[j][0] for j in part), 1.0, 0.0), lam, 4000.0)
                    for j in part:
                        self.assertGreaterEqual(trs[j].final[0], low.final[0] - 1e-6)
        self.assertGreater(homes, 10)

    @proves("NetFates.three_fates", "NetFates.three_fates_above", "NetFates.three_fates_at_lc",
            "NetFates.two_fates_above", "NetFates.two_fates_at_lc", "NetFates.all_reached_above",
            "NetFates.all_reached_at_lc")
    def test_fates(self):
        """Every cell ends as net_fates says: lost at 0, home at Asis, held alive below 1; with
        shares both ways only lost and home; with every cell reached, the whole network home."""
        rnd = random.Random(955)
        count = {"lost": 0, "home": 0, "held": 0}
        for case in range(24):
            p, lc = self.params(rnd)
            lam = lc if case % 3 == 0 else lc * rnd.uniform(1.0, 2.0)
            k, m, st = self.net(rnd, both_ways=case % 4 == 1)
            if case % 4 == 3:
                st[0] = (rnd.uniform(0.05, 1), st[0][1], st[0][2])
                for i in range(1, k):
                    m[i][0] = max(m[i][0], 0.3)
            kr = rnd.uniform(0.2, 3)
            fates = net_fates(st, m)
            if case % 4 == 1:
                self.assertNotIn("held", fates)
            if case % 4 == 3:
                self.assertEqual(fates, ["home"] * k)
            trs = simulate_restored(p, st, lam, 4000.0, m, kr)
            for f, tr in zip(fates, trs):
                count[f] += 1
                C = tr.final[0]
                if f == "lost":
                    self.assertEqual(C, 0.0)
                elif f == "home":
                    self.assertEqual(classify(tr.final, tol=1e-3), "asis")
                else:
                    self.assertLess(C, 1 - 1e-7)
                    self.assertTrue(all(s[0] > 0 for s in tr.states[1:len(tr.states) // 10]))
        self.assertTrue(all(v > 0 for v in count.values()), count)

    @proves("NetFates.no_restore", "NetFates.no_restore_above", "NetFates.no_restore_at_lc")
    def test_no_restore(self):
        """With kappa_r = 0 the shares do nothing: a cell that holds something comes home, one
        at 0 stays at 0."""
        rnd = random.Random(956)
        for case in range(10):
            p, lc = self.params(rnd)
            lam = lc if case % 2 else lc * rnd.uniform(1.0, 2.0)
            k, m, st = self.net(rnd)
            a = rhs_restored(p, st, lam, m, 0.0)
            b = rhs_restored(p, st, lam, [[0.0] * k for _ in range(k)], 1.0)
            self.assertEqual(a, b)
            fates = net_fates(st, m, kappa_r=0.0)
            trs = simulate_restored(p, st, lam, 4000.0, m, 0.0)
            for s, f, tr in zip(st, fates, trs):
                self.assertEqual(f, "home" if s[0] > 0 else "lost")
                if s[0] > 0:
                    self.assertEqual(classify(tr.final, tol=1e-3), "asis")
                else:
                    self.assertEqual(tr.final[0], 0.0)


class Objective(unittest.TestCase):
    """lean/Objective.lean against redundancy, available, knowing and judge in objective.py."""

    def nets(self, n=300, seed=73):
        """Random networks (shares not always both ways) with a reading at every respective."""
        rnd = random.Random(seed)
        for _ in range(n):
            k = rnd.randint(1, 8)
            m = [[(rnd.uniform(0.01, 1) if i != j and rnd.random() < 0.45 else 0.0) for j in range(k)]
                 for i in range(k)]
            r = [rnd.choice(VERDICTS) for _ in range(k)]
            yield rnd, k, m, rnd.randrange(k), r

    def brute(self, m, s, test, k):
        """The largest set of independent witnesses passing `test`, by trying every set."""
        best = 0
        for size in range(k + 1):
            for S in itertools.combinations(range(k), size):
                if all(i != s and m[s][i] > 0 and test(i) for i in S) and \
                        not any(i != j and m[i][j] > 0 for i in S for j in S):
                    best = size
        return best

    @proves("Objective.witnesses_sub", "Objective.witnesses_empty", "Objective.objective_zero",
            "Objective.objective_mono", "Objective.objective_iff")
    def test_graded(self):
        for rnd, k, m, s, r in self.nets():
            for v in VERDICTS:
                R, who = ob.redundancy(m, s, r, v)
                self.assertEqual(R, self.brute(m, s, lambda i: v <= r[i], k))
                self.assertEqual(R, len(who))
                self.assertTrue(ob.are_witnesses(m, s, r, v, who))
                self.assertTrue(ob.are_witnesses(m, s, r, v, []))
                for size in range(len(who) + 1):  # every part of a witness set is one
                    for part in itertools.combinations(who, size):
                        self.assertTrue(ob.are_witnesses(m, s, r, v, part))
                for t in range(k + 2):  # objective at t exactly when t <= redundancy
                    self.assertEqual(ob.is_objective(m, s, r, v, t), t <= R)

    @proves("Objective.witnesses_le_links", "Objective.isolated", "Objective.witnesses_available",
            "Objective.redundancy_le_available")
    def test_bounded(self):
        for rnd, k, m, s, r in self.nets():
            links = sum(1 for j in range(k) if m[s][j] > 0)
            avail, who = ob.available(m, s, r)
            self.assertEqual(avail, self.brute(m, s, lambda i: True, k))
            for v in VERDICTS:
                R, _ = ob.redundancy(m, s, r, v)
                self.assertLessEqual(R, links)
                self.assertLessEqual(R, avail)
            for i in range(k):
                m[s][i] = 0.0
            for v in VERDICTS:
                self.assertEqual(ob.redundancy(m, s, r, v)[0], 0)
                self.assertEqual(ob.knowing(m, s, r, v), "none")

    @proves("Objective.echo_counts_once")
    def test_echo(self):
        rnd = random.Random(5)
        for _ in range(100):
            k = rnd.randint(2, 9)
            # an echo chamber: everyone but the source is linked to everyone else
            m = [[(1.0 if i != j else 0.0) for j in range(k)] for i in range(k)]
            r = [T] * k
            self.assertEqual(ob.redundancy(m, 0, r, T)[0], 1)
            self.assertEqual(ob.knowing(m, 0, r, T), "individual knowing")
            # the same voices, unlinked from one another: each counts
            star = [[(1.0 if (i == 0) != (j == 0) else 0.0) for j in range(k)] for i in range(k)]
            self.assertEqual(ob.redundancy(star, 0, r, T)[0], k - 1)

    @proves("Objective.carries_ent", "Objective.witnesses_ent", "Objective.objective_survives")
    def test_nothing_erases(self):
        for u, w, v in product(VERDICTS, repeat=3):
            if v <= u:
                self.assertTrue(v <= entangle(u, w))
        for rnd, k, m, s, r in self.nets():
            later = [entangle(x, rnd.choice(VERDICTS)) for x in r]  # e.g. a later "no"
            for v in VERDICTS:
                R, who = ob.redundancy(m, s, r, v)
                self.assertTrue(ob.are_witnesses(m, s, later, v, who))
                self.assertGreaterEqual(ob.redundancy(m, s, later, v)[0], R)

    @proves("Objective.objective_robust")
    def test_robust(self):
        for rnd, k, m, s, r in self.nets():
            D = [i for i in range(k) if rnd.random() < 0.4]
            for v in VERDICTS:
                R, _ = ob.redundancy(m, s, r, v)
                left, who = ob.redundancy(m, s, r, v, without=D)
                self.assertFalse(set(who) & set(D))
                self.assertGreaterEqual(left, R - len(D))

    @proves("Objective.settled_carries", "Objective.knot_carries_both", "Objective.settled_unique",
            "Objective.settled_one")
    def test_settled(self):
        self.assertTrue(ob.carries(B, T) and ob.carries(B, F))
        for rnd, k, m, s, r in self.nets():
            for v in VERDICTS:
                u, who = ob.redundancy(m, s, r, v, exact=True)
                self.assertTrue(ob.are_witnesses(m, s, r, v, who))  # settled witnesses carry v
                self.assertLessEqual(u, ob.redundancy(m, s, r, v)[0])
                for w in VERDICTS:
                    if w != v:
                        self.assertLessEqual(u + ob.redundancy(m, s, r, w, exact=True)[0], k - 1)
            for t in range(1, k + 1):
                if k - 1 < 2 * t:
                    j = ob.judge(m, s, r, t)
                    self.assertFalse(j["t"]["uncontested"] >= t and j["f"]["uncontested"] >= t)


class Shrink(unittest.TestCase):
    """Shrink.lean: below lambda_c, at the app's constants, the flow shrinks small areas."""

    P = Params(5.0, 1.0, 1.0, 7.0, 1.0)
    LC = 35 / 36

    @staticmethod
    def psi_dot(p, lam, C, E, A):
        fC, fE, fA = rhs(p, (C, E, A), lam)
        gC = -141 / 32 - 829 / 32 * A + 17 / 4 * E + 251 / 8 * C
        gE = -33 / 2 + 79 / 16 * A + 301 / 16 * E + 17 / 4 * C
        gA = -255 / 32 + 321 / 16 * A + 79 / 16 * E - 829 / 32 * C
        # the log terms of psi, -47/32 log C - 5/4 log E, move at the rates of log_c_rate and log_e_rate
        return (gC * fC + gE * fE + gA * fA - 47 / 32 * (5 * A * (1 - C) - E)
                - 5 / 4 * (-lam + 7 * (1 - A) * (1 - E)))

    @staticmethod
    def compound_rows(J, w=(1.0, 2.0, 1.0)):
        """The second additive compound of J, each row's diagonal plus its weighted off-diagonals."""
        M = [[J[0][0] + J[1][1], J[1][2], -J[0][2]],
             [J[2][1], J[0][0] + J[2][2], J[0][1]],
             [-J[2][0], J[1][0], J[1][1] + J[2][2]]]
        return [M[i][i] + sum(abs(M[i][j]) * w[j] / w[i] for j in range(3) if j != i) for i in range(3)]

    @proves("Shrink.area_shrinks")
    def test_area_shrinks(self):
        """With the engine's own Jacobian, each weighted row of its second compound plus the
        Dulac rate is at most -1/1000, at random points of the cube (off the kink E = C) and
        forces from lambda_c/10 to lambda_c."""
        rnd = random.Random(1208)
        self.assertAlmostEqual(lambda_c(self.P), self.LC)
        n = 0
        while n < 4000:
            C = rnd.choice([rnd.uniform(1e-4, 1), 10 ** rnd.uniform(-4, -1)])
            E, A = rnd.uniform(0, 1), rnd.uniform(0, 1)
            if abs(E - C) < 1e-3 or C + 1e-6 > 1 or E < 1e-6 or E + 1e-6 > 1:
                continue
            lam = self.LC * rnd.uniform(0.1, 1)
            J = jacobian(self.P, (C, E, A), lam, h=1e-7)
            d = self.psi_dot(self.P, lam, C, E, A)
            for r in self.compound_rows(J):
                self.assertLessEqual(r + d, -1e-3 + 1e-5, (C, E, A, lam))
            n += 1

    @proves("Shrink.log_c_rate", "Shrink.log_e_rate")
    def test_log_rates(self):
        """The C and E equations are C and E times the rates the log terms of psi use."""
        rnd = random.Random(1209)
        for _ in range(200):
            C, E, A, lam = rnd.random(), rnd.random(), rnd.random(), rnd.uniform(0, 2)
            fC, fE, _ = rhs(self.P, (C, E, A), lam)
            self.assertAlmostEqual(fC, C * (5 * A * (1 - C) - E))
            self.assertAlmostEqual(fE, E * (-lam + 7 * (1 - A) * (1 - E)))

    @proves("Shrink.between")
    def test_between(self):
        """A straight line in lambda that is at most -eps at both ends is at most -eps between."""
        rnd = random.Random(1210)
        for _ in range(200):
            a, b, eps = -rnd.uniform(0.001, 3), -rnd.uniform(0.001, 3), 0.001
            a, b = min(a, -eps), min(b, -eps)
            t = rnd.random()
            self.assertLessEqual((1 - t) * a + t * b, -eps + 1e-12)


class Heading(unittest.TestCase):
    """Heading.lean: a loop's heading (the direction it moves in) is never in Kamke's order."""

    @staticmethod
    def mix(v):
        c, e, a = v
        return max(min(c, e), min(-e, -c), min(c, -a), min(a, -c), min(-e, -a), min(a, e))

    @staticmethod
    def rk4(p, x, lam, dt, n):
        out = [x]
        for _ in range(n):
            k1 = rhs(p, x, lam)
            k2 = rhs(p, tuple(x[i] + dt / 2 * k1[i] for i in range(3)), lam)
            k3 = rhs(p, tuple(x[i] + dt / 2 * k2[i] for i in range(3)), lam)
            k4 = rhs(p, tuple(x[i] + dt * k3[i] for i in range(3)), lam)
            x = tuple(x[i] + dt / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) for i in range(3))
            out.append(x)
        return out

    @staticmethod
    def kl(p):
        return 2 * p.alpha + p.gamma + 2 * p.delta + p.eta

    @proves("Heading.order_slack")
    def test_order_slack(self):
        """Two engine paths that start in order up to a slack rho stay in order up to
        rho e^(Lt), L = 2 alpha + gamma + 2 delta + eta."""
        rnd = random.Random(1301)
        for _ in range(40):
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = lambda_c(p) * rnd.uniform(0.05, 2)
            x2 = (rnd.uniform(0.05, 0.95), rnd.uniform(0.05, 0.95), rnd.uniform(0.05, 0.95))
            rho = rnd.uniform(0, 0.05)
            x1 = (x2[0] + rnd.uniform(-rho, 0.05), x2[1] - rnd.uniform(-rho, 0.05), x2[2] + rnd.uniform(-rho, 0.05))
            x1 = tuple(min(max(v, 0.0), 1.0) for v in x1)
            x1, x2 = x2, x1  # x1 below x2 up to rho
            for t in (0.1, 0.5, 1.0):
                a, b = simulate(p, x1, lam, t).final, simulate(p, x2, lam, t).final
                slack = rho * math.exp(self.kl(p) * t) + 1e-7
                self.assertLessEqual(a[0], b[0] + slack)
                self.assertLessEqual(b[1], a[1] + slack)
                self.assertLessEqual(a[2], b[2] + slack)

    @proves("Heading.heading_up_still", "Heading.heading_down_still", "Heading.heading_mixed")
    def test_heading_kept(self):
        """The heart of the proof: once a path's heading is in the order (C not falling, E not
        rising, A not falling), or in the reverse order, it stays so from then on. On a loop
        that makes every coordinate monotone, so the loop stands still."""
        rnd = random.Random(1302)
        seen = 0
        for _ in range(60):
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = lambda_c(p) * rnd.uniform(0.05, 2)
            x = (rnd.uniform(0.01, 1), rnd.uniform(0.01, 1), rnd.uniform(0, 1))
            path = self.rk4(p, x, lam, 0.002, 3000)
            heads = [rhs(p, y, lam) for y in path]
            for sign in (1, -1):
                start = next((i for i, v in enumerate(heads)
                              if sign * v[0] > 1e-6 and -sign * v[1] > 1e-6 and sign * v[2] > 1e-6), None)
                if start is None:
                    continue
                seen += 1
                for v in heads[start:]:
                    self.assertGreaterEqual(sign * v[0], -1e-9)
                    self.assertGreaterEqual(-sign * v[1], -1e-9)
                    self.assertGreaterEqual(sign * v[2], -1e-9)
        self.assertGreater(seen, 20)

    @proves("Heading.mix_pos", "Heading.mix_smul", "Heading.mix_sub", "Heading.wedge_ge")
    def test_mix(self):
        """mix is above 0 exactly for mixed headings, scales with h >= 0, moves by at most the
        largest change of a rate, and bounds the parallelogram with any vector of the order cone."""
        rnd = random.Random(1303)
        for _ in range(3000):
            v = [rnd.uniform(-1, 1) for _ in range(3)]
            in_k = v[0] >= 0 and v[1] <= 0 and v[2] >= 0
            in_mk = v[0] <= 0 and v[1] >= 0 and v[2] <= 0
            self.assertEqual(self.mix(v) > 0, not in_k and not in_mk)
            h = rnd.uniform(0, 3)
            self.assertAlmostEqual(self.mix([h * x for x in v]), h * self.mix(v))
            d = rnd.uniform(0, 0.2)
            w = [x + rnd.uniform(-d, d) for x in v]
            self.assertGreaterEqual(self.mix(w), self.mix(v) - d - 1e-12)
            k = (rnd.uniform(0, 1), -rnd.uniform(0, 1), rnd.uniform(0, 1))
            m = max(self.mix(v), 0.0)
            wedge = max(abs(v[0] * k[1] - v[1] * k[0]), abs(v[0] * k[2] - v[2] * k[0]),
                        abs(v[1] * k[2] - v[2] * k[1]))
            self.assertLessEqual(m * max(abs(x) for x in k), wedge + 1e-12)

    @proves("Heading.rate_le_F", "Heading.rates_lip", "Heading.speed")
    def test_rate_bounds(self):
        """On the cube each rate is at most F = alpha + gamma + beta lam + delta + eta, rates are
        Lipschitz with K = 3 alpha + 2 gamma + beta lam + 3 delta + 3 eta, and paths move at most F
        per unit of time in each coordinate."""
        rnd = random.Random(1304)
        for _ in range(2000):
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = rnd.uniform(0, 2)
            F = p.alpha + p.gamma + p.beta * lam + p.delta + p.eta
            K = 3 * p.alpha + 2 * p.gamma + p.beta * lam + 3 * p.delta + 3 * p.eta
            x = [rnd.random() for _ in range(3)]
            y = [rnd.random() for _ in range(3)]
            fx, fy = rhs(p, tuple(x), lam), rhs(p, tuple(y), lam)
            M = max(abs(x[i] - y[i]) for i in range(3))
            for i in range(3):
                self.assertLessEqual(abs(fx[i]), F + 1e-12)
                self.assertLessEqual(abs(fx[i] - fy[i]), K * M + 1e-12)
        for _ in range(20):
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = rnd.uniform(0, 2)
            F = p.alpha + p.gamma + p.beta * lam + p.delta + p.eta
            x = (rnd.uniform(0.01, 1), rnd.uniform(0.01, 1), rnd.uniform(0, 1))
            for t in (0.05, 0.3):
                y = simulate(p, x, lam, t).final
                for i in range(3):
                    self.assertLessEqual(abs(y[i] - x[i]), F * t + 1e-9)

    @proves("Heading.chord_close", "Heading.heading_margin", "Heading.chord_margin", "Heading.loop_cont")
    def test_chords(self):
        """A short chord p(t + h) - p(t) is within K F h^2 of h times the heading, so its mix is
        within K F h^2 of h times the heading's mix."""
        rnd = random.Random(1305)
        for _ in range(40):
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = lambda_c(p) * rnd.uniform(0.05, 2)
            F = p.alpha + p.gamma + p.beta * lam + p.delta + p.eta
            K = 3 * p.alpha + 2 * p.gamma + p.beta * lam + 3 * p.delta + 3 * p.eta
            x = (rnd.uniform(0.01, 1), rnd.uniform(0.01, 1), rnd.uniform(0, 1))
            v = rhs(p, x, lam)
            for h in (1e-3, 1e-2, 0.05):
                y = simulate(p, x, lam, h).final
                chord = [y[i] - x[i] for i in range(3)]
                for i in range(3):
                    self.assertLessEqual(abs(chord[i] - h * v[i]), K * F * h * h + 1e-9)
                self.assertGreaterEqual(self.mix(chord), h * self.mix(v) - K * F * h * h - 1e-9)


class Kink(unittest.TestCase):
    """Kink.lean: a loop spends almost no time on the plane E = C, where the A equation bends."""

    P = Params(5.0, 1.0, 1.0, 7.0, 1.0)

    @staticmethod
    def g(p, s, lam):
        fC, fE, _ = rhs(p, s, lam)
        return fE - fC

    def gd(self, p, s, lam):
        C, E, A = s
        fC, fE, fA = rhs(p, s, lam)
        return ((-5 * A * (1 - 2 * C) + E) * fC + (-lam + 7 * (1 - A) * (1 - 2 * E) + C) * fE
                + (-7 * (1 - E) * E - 5 * C * (1 - C)) * fA)

    @staticmethod
    def q(lam, x):
        return (42 * lam - 114) * x ** 2 + (5 * lam ** 2 - 28 * lam + 167) * x - (12 * lam + 60)

    @proves("Kink.phi_deriv", "Kink.g_deriv")
    def test_rates(self):
        """Along engine paths, E - C moves at rate g and g moves at rate g-dot (off the kink)."""
        rnd = random.Random(1401)
        h = 1e-5
        for _ in range(200):
            lam = rnd.uniform(0, 1)
            s = (rnd.uniform(0.05, 0.95), rnd.uniform(0.05, 0.95), rnd.uniform(0.05, 0.95))
            if abs(s[1] - s[0]) < 0.05:
                continue
            a = simulate(self.P, s, lam, h).final
            phi0, phi1 = s[1] - s[0], a[1] - a[0]
            self.assertAlmostEqual((phi1 - phi0) / h, self.g(self.P, s, lam), delta=1e-3)
            self.assertAlmostEqual((self.g(self.P, a, lam) - self.g(self.P, s, lam)) / h,
                                   self.gd(self.P, s, lam), delta=1e-2)

    @proves("Kink.on_curve", "Kink.qK_roots_finite")
    def test_on_curve(self):
        """On the plane C = E = x, g = 0 fixes A by 12 A (x - 1) = lam + 6x - 7, and then g-dot = 0
        exactly at the (at most two) roots of the quadratic qK."""
        rnd = random.Random(1402)
        for _ in range(300):
            lam = rnd.uniform(0, 1)
            x = rnd.uniform(0.01, 0.99)
            A = (lam + 6 * x - 7) / (12 * (x - 1))
            s = (x, x, A)
            self.assertAlmostEqual(self.g(self.P, s, lam), 0.0, places=9)
            # g-dot on the curve is a multiple of qK (nonzero factor for 0 < x < 1)
            ratio = self.gd(self.P, s, lam) / self.q(lam, x) if abs(self.q(lam, x)) > 1e-6 else None
            if ratio is not None:
                self.assertNotAlmostEqual(ratio, 0.0, places=9)
            a, b, c = 42 * lam - 114, 5 * lam ** 2 - 28 * lam + 167, -(12 * lam + 60)
            self.assertNotEqual(a, 0.0)
            disc = b * b - 4 * a * c
            if disc >= 0:
                for r in ((-b + math.sqrt(disc)) / (2 * a), (-b - math.sqrt(disc)) / (2 * a)):
                    if 0.01 < r < 0.99:
                        Ar = (lam + 6 * r - 7) / (12 * (r - 1))
                        self.assertAlmostEqual(self.gd(self.P, (r, r, Ar), lam), 0.0, places=7)

    @proves("Kink.kink_countable", "Kink.kink_time_small")
    def test_kink_time(self):
        """Engine paths cross the plane E = C at isolated times, and the time they spend with
        |E - C| <= r shrinks toward 0 with r."""
        rnd = random.Random(1403)
        for _ in range(20):
            lam = rnd.uniform(0.1, 0.97)
            s = (rnd.uniform(0.05, 1), rnd.uniform(0.05, 1), rnd.uniform(0, 1))
            dt = 0.002
            path = Heading.rk4(self.P, s, lam, dt, 4000)
            phi = [y[1] - y[0] for y in path]
            crossings = sum(1 for i in range(len(phi) - 1) if phi[i] * phi[i + 1] < 0)
            self.assertLess(crossings, 50)
            times = [dt * sum(1 for v in phi if abs(v) <= r) for r in (0.1, 0.01, 0.001)]
            self.assertGreaterEqual(times[0], times[1])
            self.assertGreaterEqual(times[1], times[2])
            self.assertLess(times[2], 0.5)


class Wedge(unittest.TestCase):
    """Wedge.lean: Groenwall for the largest of several quantities, and the rate budget per period."""

    @proves("Wedge.max_gronwall", "Wedge.max_gronwall_on")
    def test_max_gronwall(self):
        """For w' = B w, at the largest |w_i| we have w_i w_i' <= r w_i^2 with r the largest row of
        B (diagonal plus sizes of the rest), and indeed |w_i(t)| <= max|w(0)| e^(r t)."""
        rnd = random.Random(1501)
        for _ in range(200):
            n = rnd.randint(1, 4)
            B = [[rnd.uniform(-2, 1) for _ in range(n)] for _ in range(n)]
            r = max(B[i][i] + sum(abs(B[i][j]) for j in range(n) if j != i) for i in range(n))
            w = [rnd.uniform(-1, 1) for _ in range(n)]
            K = max(abs(x) for x in w)
            dt, t = 1e-3, 0.0
            for _ in range(1500):
                k1 = [sum(B[i][j] * w[j] for j in range(n)) for i in range(n)]
                k2 = [sum(B[i][j] * (w[j] + dt / 2 * k1[j]) for j in range(n)) for i in range(n)]
                k3 = [sum(B[i][j] * (w[j] + dt / 2 * k2[j]) for j in range(n)) for i in range(n)]
                k4 = [sum(B[i][j] * (w[j] + dt * k3[j]) for j in range(n)) for i in range(n)]
                w = [w[i] + dt / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) for i in range(n)]
                t += dt
                self.assertLessEqual(max(abs(x) for x in w), K * math.exp(r * t) + 1e-9)

    @proves("Wedge.loop_cube")
    def test_loop_cube(self):
        """Engine paths from the cube stay in the cube."""
        rnd = random.Random(1503)
        for _ in range(30):
            p = Params(*(rnd.uniform(0.3, 8) for _ in range(5)))
            lam = lambda_c(p) * rnd.uniform(0.05, 2)
            x = (rnd.random(), rnd.random(), rnd.random())
            for y in simulate(p, x, lam, 50.0).states:
                for v in y:
                    self.assertGreaterEqual(v, -1e-9)
                    self.assertLessEqual(v, 1 + 1e-9)

    @proves("Wedge.integral_periods", "Wedge.rate_budget", "Wedge.integral_le_period")
    def test_rate_budget(self):
        """A periodic rate integrates to n times its period's integral; and the budget rate
        -eps0 + (R + eps0) chi, with chi = 1 near the zeros of a periodic phi and 0 away from them,
        integrates to at most -eps0 P / 2 once the time with |phi| <= r' is below
        eps0 P / (2 (R + eps0))."""
        rnd = random.Random(1502)
        for _ in range(50):
            P = rnd.uniform(0.5, 5)
            a, b = rnd.uniform(0.2, 1), rnd.uniform(-0.5, 0.5)
            phi = lambda t: a * math.sin(2 * math.pi * t / P) + b
            R, eps0 = rnd.uniform(0, 5), rnd.uniform(0.01, 1)
            N = 4000
            ts = [P * (k + 0.5) / N for k in range(N)]
            delta = eps0 * P / (2 * (R + eps0))
            r1 = next(r for r in (0.1 * 0.7 ** k for k in range(80))
                      if P / N * sum(1 for t in ts if abs(phi(t)) <= r) < delta * 0.9)
            chi = lambda t: max(0.0, min(1.0, 2 - 2 * abs(phi(t)) / r1))
            rho = lambda t: -eps0 + (R + eps0) * chi(t)
            one = P / N * sum(rho(t) for t in ts)
            self.assertLessEqual(one, -eps0 * P / 2 + 1e-6)
            three = 3 * P / (3 * N) * sum(rho(3 * P * (k + 0.5) / (3 * N)) for k in range(3 * N))
            self.assertAlmostEqual(three, 3 * one, delta=1e-6)
            # from 0 to any time the rate gains at most R P (it never exceeds R)
            for T in (0.3 * P, 1.7 * P, 4.2 * P):
                M = int(T / P * N)
                part = T / M * sum(rho(T * (k + 0.5) / M) for k in range(M))
                self.assertLessEqual(part, R * P + 1e-6)


class Faces(unittest.TestCase):
    """Faces.lean: how the faces of u ∧ d move, up to a second-order error (app constants)."""

    lam = 0.5

    @staticmethod
    def fC(c, e, a):
        return 5 * a * c * (1 - c) - e * c

    @staticmethod
    def fE(lam, e, a):
        return -lam * e + 7 * (1 - a) * (1 - e) * e

    @staticmethod
    def fA(c, e, a):
        return 1 - max(e - c, 0) - a

    def sample(self, rnd, side):
        """p, u, d with p, p + u, p + d in the cube and on one side of E = C."""
        while True:
            p = [rnd.random() for _ in range(3)]
            scale = rnd.choice([1.0, 0.1, 0.01])
            u = [rnd.uniform(-scale, scale) for _ in range(3)]
            d = [rnd.uniform(-scale, scale) for _ in range(3)]
            pts = [p, [x + y for x, y in zip(p, u)], [x + y for x, y in zip(p, d)]]
            if not all(0 <= x <= 1 for pt in pts for x in pt):
                continue
            if all((pt[1] <= pt[0]) if side == 0 else (pt[0] <= pt[1]) for pt in pts):
                return p, u, d

    def faces_and_rates(self, lam, p, u, d):
        c, e, a = p
        ph = [x + y for x, y in zip(p, u)]
        q = [x + y for x, y in zip(p, d)]
        mu = [self.fC(*ph) - self.fC(*p), self.fE(lam, ph[1], ph[2]) - self.fE(lam, e, a),
              self.fA(*ph) - self.fA(*p)]
        md = [self.fC(*q) - self.fC(*p), self.fE(lam, q[1], q[2]) - self.fE(lam, e, a),
              self.fA(*q) - self.fA(*p)]
        w = [u[0] * d[1] - u[1] * d[0], u[0] * d[2] - u[2] * d[0], u[1] * d[2] - u[2] * d[1]]
        r = [mu[0] * d[1] + u[0] * md[1] - mu[1] * d[0] - u[1] * md[0],
             mu[0] * d[2] + u[0] * md[2] - mu[2] * d[0] - u[2] * md[0],
             mu[1] * d[2] + u[1] * md[2] - mu[2] * d[1] - u[2] * md[1]]
        return q, w, r

    @staticmethod
    def jac(lam, q):
        C, E, A = q
        return (5 * A * (1 - 2 * C) - E, 5 * C * (1 - C), -lam + 7 * (1 - A) * (1 - 2 * E),
                -7 * (1 - E) * E)

    @proves("Faces.err_uC", "Faces.err_uE", "Faces.err_dC", "Faces.err_dE")
    def test_errors(self):
        """Each rate change less its linear part at q is within the stated second-order bound."""
        rnd = random.Random(1601)
        for _ in range(3000):
            side = rnd.randint(0, 1)
            p, u, d = self.sample(rnd, side)
            lam = rnd.uniform(0, 1)
            q = [x + y for x, y in zip(p, d)]
            j11, j13, j22, j23 = self.jac(lam, q)
            U, D = max(map(abs, u)), max(map(abs, d))
            ph = [x + y for x, y in zip(p, u)]
            euC = self.fC(*ph) - self.fC(*p) - (j11 * u[0] - q[0] * u[1] + j13 * u[2])
            euE = self.fE(lam, ph[1], ph[2]) - self.fE(lam, p[1], p[2]) - (j22 * u[1] + j23 * u[2])
            edC = self.fC(*q) - self.fC(*p) - (j11 * d[0] - q[0] * d[1] + j13 * d[2])
            edE = self.fE(lam, q[1], q[2]) - self.fE(lam, p[1], p[2]) - (j22 * d[1] + j23 * d[2])
            self.assertLessEqual(abs(euC), 26 * U * U + 57 * U * D + 1e-12)
            self.assertLessEqual(abs(euE), 42 * U * U + 91 * U * D + 1e-12)
            self.assertLessEqual(abs(edC), 31 * D * D + 1e-12)
            self.assertLessEqual(abs(edE), 49 * D * D + 1e-12)

    @proves("Faces.exoA_side", "Faces.face_rates")
    def test_face_rates(self):
        """The faces move by the second compound at q, up to 250 (U + D) U D; and the error
        really is second order (it shrinks like the cube of the scale)."""
        rnd = random.Random(1602)
        for _ in range(3000):
            side = rnd.randint(0, 1)
            p, u, d = self.sample(rnd, side)
            lam = rnd.uniform(0, 1)
            pt = [x + y for x, y in zip(p, u)]
            self.assertAlmostEqual(self.fA(*pt), 1 - side * (pt[1] - pt[0]) - pt[2], places=12)
            q, w, r = self.faces_and_rates(lam, p, u, d)
            j11, j13, j22, j23 = self.jac(lam, q)
            comp = [(j11 + j22) * w[0] + j23 * w[1] - j13 * w[2],
                    -side * w[0] + (j11 - 1) * w[1] - q[0] * w[2],
                    -side * w[0] + (j22 - 1) * w[2]]
            U, D = max(map(abs, u)), max(map(abs, d))
            for i in range(3):
                self.assertLessEqual(abs(r[i] - comp[i]), 250 * (U + D) * U * D + 1e-12)

    @proves("Faces.push_core")
    def test_push_core(self):
        """vi (g vi + B vi + a vj + b vk + R) <= (g + B + |a| + |b|) vi^2 + |R||vi| when vi is largest."""
        rnd = random.Random(1603)
        for _ in range(5000):
            vi = rnd.uniform(-2, 2)
            vj, vk = rnd.uniform(-abs(vi), abs(vi)), rnd.uniform(-abs(vi), abs(vi))
            g, B, a, b, R = (rnd.uniform(-3, 3) for _ in range(5))
            lhs = vi * (g * vi + B * vi + a * vj + b * vk + R)
            self.assertLessEqual(lhs, (g + B + abs(a) + abs(b)) * vi ** 2 + abs(R) * abs(vi) + 1e-12)

    @proves("Faces.face_push1", "Faces.face_push2", "Faces.face_push3", "Faces.rows_shrink")
    def test_face_push(self):
        """At the largest weighted face (weights W (1, 1/2, 1)), v v' <= (row + g) v^2 + the error;
        with g the Dulac rate at q and lam in [lamc/10, lamc] each row + g <= -1/1000."""
        rnd = random.Random(1604)
        lamc = 35 / 36
        for _ in range(3000):
            side = rnd.randint(0, 1)
            p, u, d = self.sample(rnd, side)
            lam = rnd.uniform(lamc / 10, lamc)
            q, w, r = self.faces_and_rates(lam, p, u, d)
            C, E, A = q
            W, g = rnd.uniform(0.1, 3), rnd.uniform(-3, 3)
            v = [W * w[0], W * w[1] / 2, W * w[2]]
            vd = [W * (g * w[0] + r[0]), W * (g * w[1] + r[1]) / 2, W * (g * w[2] + r[2])]
            rows = [(5 * A * (1 - 2 * C) - E) + (-lam + 7 * (1 - A) * (1 - 2 * E)) + 14 * (1 - E) * E
                    + 5 * C * (1 - C),
                    (5 * A * (1 - 2 * C) - E) - 1 + side / 2 + C / 2,
                    (-lam + 7 * (1 - A) * (1 - 2 * E)) - 1 + side]
            i = max(range(3), key=lambda k: abs(v[k]))
            U, D = max(map(abs, u)), max(map(abs, d))
            self.assertLessEqual(v[i] * vd[i], (rows[i] + g) * v[i] ** 2
                                 + 250 * (U + D) * U * D * W * abs(v[i]) + 1e-12)
        # rows_shrink: the rows plus the Dulac rate, sampled on the cube.
        def psidot(lam, C, E, A):
            pC = -141 / 32 - 829 / 32 * A + 17 / 4 * E + 251 / 8 * C
            pE = -33 / 2 + 79 / 16 * A + 301 / 16 * E + 17 / 4 * C
            pA = -255 / 32 + 321 / 16 * A + 79 / 16 * E - 829 / 32 * C
            return (pC * self.fC(C, E, A) + pE * self.fE(lam, E, A) + pA * self.fA(C, E, A)
                    - 47 / 32 * (5 * A * (1 - C) - E) - 5 / 4 * (-lam + 7 * (1 - A) * (1 - E)))
        for _ in range(20000):
            C, E, A = rnd.random(), rnd.random(), rnd.random()
            lam = rnd.uniform(lamc / 10, lamc)
            s = 0 if E <= C else 1
            rows = [(5 * A * (1 - 2 * C) - E) + (-lam + 7 * (1 - A) * (1 - 2 * E)) + 14 * (1 - E) * E
                    + 5 * C * (1 - C),
                    (5 * A * (1 - 2 * C) - E) - 1 + s / 2 + C / 2,
                    (-lam + 7 * (1 - A) * (1 - 2 * E)) - 1 + s]
            for row in rows:
                self.assertLessEqual(row + psidot(lam, C, E, A), -1 / 1000 + 1e-12)


class NoLoop(unittest.TestCase):
    """NoLoop.lean: no loops below lambda_c at the app's constants (alpha 5, beta 1, gamma 1,
    delta 7, eta 1), from the shrinking faces of a small parallelogram."""

    P = Params(5, 1, 1, 7, 1)
    lamc = 35 / 36

    @staticmethod
    def psiQ(C, E, A):
        return (-141 / 32 * C - 33 / 2 * E - 255 / 32 * A + 251 / 16 * C ** 2 + 301 / 32 * E ** 2
                + 321 / 32 * A ** 2 + 17 / 4 * C * E - 829 / 32 * C * A + 79 / 16 * E * A)

    def psi(self, s):
        C, E, A = s
        return self.psiQ(C, E, A) - 47 / 32 * math.log(C) - 5 / 4 * math.log(E)

    def psidot(self, lam, s):
        C, E, A = s
        fC, fE, fA = rhs(self.P, s, lam)
        pC = -141 / 32 - 829 / 32 * A + 17 / 4 * E + 251 / 8 * C
        pE = -33 / 2 + 79 / 16 * A + 301 / 16 * E + 17 / 4 * C
        pA = -255 / 32 + 321 / 16 * A + 79 / 16 * E - 829 / 32 * C
        return (pC * fC + pE * fE + pA * fA - 47 / 32 * (5 * A * (1 - C) - E)
                - 5 / 4 * (-lam + 7 * (1 - A) * (1 - E)))

    @proves("NoLoop.psi_deriv", "NoLoop.psiQ_ge", "NoLoop.psiQ_le", "NoLoop.psiDot_le")
    def test_psi(self):
        """psi moves at psiDot (finite differences of the flow); on the cube |psiQ| <= 100 and
        |psiDot| <= 3000."""
        rnd = random.Random(1701)
        for _ in range(300):
            s = (rnd.uniform(0.05, 1), rnd.uniform(0.05, 1), rnd.random())
            lam = rnd.uniform(0, 1)
            k = 1e-6
            f = rhs(self.P, s, lam)
            s2 = tuple(x + k * y for x, y in zip(s, f))
            s1 = tuple(x - k * y for x, y in zip(s, f))
            num = (self.psi(s2) - self.psi(s1)) / (2 * k)
            self.assertAlmostEqual(num, self.psidot(lam, s), delta=1e-4 * (1 + abs(num)))
        for _ in range(20000):
            s = (rnd.random(), rnd.random(), rnd.random())
            self.assertLessEqual(abs(self.psiQ(*s)), 100)
            self.assertLessEqual(abs(self.psidot(rnd.uniform(0, 1), s)), 3000)

    @staticmethod
    def mix(v):
        vC, vE, vA = v
        return max(min(vC, vE), min(-vE, -vC), min(vC, -vA), min(vA, -vC), min(-vE, -vA), min(vA, vE))

    @staticmethod
    def vF(W, u, d):
        return [W * (u[0] * d[1] - u[1] * d[0]), W * (u[0] * d[2] - u[2] * d[0]) / 2,
                W * (u[1] * d[2] - u[2] * d[1])]

    @proves("NoLoop.mix_le", "NoLoop.face_low", "NoLoop.vF_shift", "NoLoop.vF_small")
    def test_face_low(self):
        """mix <= the largest part; with d in the order cone the largest weighted face is at least
        m W |d| / 2; u ^ d and u ^ (d - u) agree; faces start at most 2 W U^2."""
        rnd = random.Random(1702)
        for _ in range(5000):
            u = [rnd.uniform(-1, 1) for _ in range(3)]
            m = self.mix(u)
            self.assertLessEqual(m, max(map(abs, u)) + 1e-12)
            d = [rnd.uniform(0, 1), rnd.uniform(-1, 0), rnd.uniform(0, 1)]
            W = rnd.uniform(0.1, 3)
            v = self.vF(W, u, d)
            if m >= 0:
                self.assertLessEqual(m * max(map(abs, d)) * W, 2 * max(map(abs, v)) + 1e-12)
            v2 = self.vF(W, u, [x - y for x, y in zip(d, u)])
            for a, b in zip(v, v2):
                self.assertAlmostEqual(a, b, places=12)
            U = max(max(map(abs, u)), max(map(abs, d)))
            self.assertLessEqual(max(map(abs, v)), W * 2 * U * U + 1e-12)

    @proves("NoLoop.vF_deriv", "NoLoop.push_good", "NoLoop.push_bad", "NoLoop.push_any")
    def test_push(self):
        """Along three engine paths p, p(. + h), q the weighted faces move at vR (finite
        differences); and at the largest face v v' <= rho v^2 with rho >= -1/2000 away from the
        kink (here it is below -1/2000) and a fixed R near it."""
        rnd = random.Random(1703)
        for _ in range(40):
            lam = rnd.uniform(self.lamc / 10, self.lamc)
            x = (rnd.uniform(0.2, 1), rnd.uniform(0.2, 1), rnd.random())
            h = 0.01
            tr = simulate(self.P, x, lam, 2.0 + h)
            p0 = tr.states[0]
            ph = simulate(self.P, x, lam, h).final
            q0 = (max(p0[0], ph[0]), min(p0[1], ph[1]), max(p0[2], ph[2]))
            def state(s0, t):
                return simulate(self.P, s0, lam, t).final if t > 0 else s0
            for t in (0.3, 1.0, 1.7):
                p, pp, q = state(x, t), state(ph, t), state(q0, t)
                k = 1e-6
                def v_step(sg):
                    st = [tuple(a + sg * k * b for a, b in zip(z, rhs(self.P, z, lam)))
                          for z in (p, pp, q)]
                    u = [a - b for a, b in zip(st[1], st[0])]
                    d = [a - b for a, b in zip(st[2], st[0])]
                    return self.vF(math.exp(self.psi(st[2])), u, d)
                vp, vm = v_step(1), v_step(-1)
                u = [a - b for a, b in zip(pp, p)]
                d = [a - b for a, b in zip(q, p)]
                v = self.vF(math.exp(self.psi(q)), u, d)
                g = self.psidot(lam, q)
                fp, fpp, fq = rhs(self.P, p, lam), rhs(self.P, pp, lam), rhs(self.P, q, lam)
                mu = [a - b for a, b in zip(fpp, fp)]
                md = [a - b for a, b in zip(fq, fp)]
                u = [a - b for a, b in zip(pp, p)]
                d = [a - b for a, b in zip(q, p)]
                W = math.exp(self.psi(q))
                r = [mu[0] * d[1] + u[0] * md[1] - mu[1] * d[0] - u[1] * md[0],
                     mu[0] * d[2] + u[0] * md[2] - mu[2] * d[0] - u[2] * md[0],
                     mu[1] * d[2] + u[1] * md[2] - mu[2] * d[1] - u[2] * md[1]]
                w = [u[0] * d[1] - u[1] * d[0], u[0] * d[2] - u[2] * d[0], u[1] * d[2] - u[2] * d[1]]
                vR = [W * (g * w[0] + r[0]), W * (g * w[1] + r[1]) / 2, W * (g * w[2] + r[2])]
                for i in range(3):
                    num = (vp[i] - vm[i]) / (2 * k)
                    self.assertAlmostEqual(num, vR[i], delta=1e-5 * (abs(vR[i]) + max(map(abs, v))) + 1e-15)
                i = max(range(3), key=lambda j: abs(v[j]))
                if v[i] != 0:
                    rate = v[i] * vR[i] / v[i] ** 2
                    # near the kink at most R; with a tiny parallelogram, away from it about the
                    # row plus the Dulac rate, which Shrink bounds by -1/1000
                    if abs(p[1] - p[0]) > 0.05:
                        self.assertLessEqual(rate, -1 / 2000)
                    else:
                        self.assertLessEqual(rate, 3000 + 16 * 42 * 15 / 0.001)

    @proves("NoLoop.shift_after", "NoLoop.periodic_min_pos", "NoLoop.loop_E_pos")
    def test_loop_facts(self):
        """A periodic function repeats its values after any time and stays above its positive
        minimum; engine paths with E > 0 keep E > 0."""
        rnd = random.Random(1704)
        for _ in range(100):
            P = rnd.uniform(0.5, 4)
            f = lambda t: 2 + math.sin(2 * math.pi * t / P)
            x, b = rnd.uniform(-10, 10), rnd.uniform(-10, 10)
            n = math.ceil(max(0.0, (b - x) / P))
            self.assertGreaterEqual(x + n * P, b)
            self.assertAlmostEqual(f(x + n * P), f(x), places=9)
            self.assertGreaterEqual(min(f(P * k / 1000) for k in range(1000)), 1 - 1e-9)
        for _ in range(20):
            lam = rnd.uniform(self.lamc / 10, self.lamc)
            x = (rnd.uniform(0.05, 1), rnd.uniform(0.01, 1), rnd.random())
            for s in simulate(self.P, x, lam, 30.0).states:
                self.assertGreater(s[1], 0)

    @proves("NoLoop.no_loop_below")
    def test_no_loop_below(self):
        """At the app's constants and lambda_c/10 <= lambda <= lambda_c, engine paths with a self
        come to rest: none settles into a loop."""
        rnd = random.Random(1705)
        for _ in range(24):
            lam = rnd.uniform(self.lamc / 10, self.lamc)
            x = (rnd.uniform(0.01, 1), rnd.uniform(0, 1), rnd.uniform(0, 1))
            tr = simulate(self.P, x, lam, 3000.0)
            f = rhs(self.P, tr.final, lam)
            self.assertLess(max(map(abs, f)), 1e-5, (lam, x))


class ShrinkWeak(unittest.TestCase):
    """ShrinkWeak.lean: at weak forces (0 <= lambda <= lambda_c/10), with face weights (1, 2, 3/2)
    and its own Dulac weight, the flow still shrinks small areas."""

    P = Params(5.0, 1.0, 1.0, 7.0, 1.0)
    LC = 35 / 36

    @staticmethod
    def psi_dot(p, lam, C, E, A):
        fC, fE, fA = rhs(p, (C, E, A), lam)
        gC = -57 / 4 - 129 / 8 * A + 67 / 8 * E + 27 * C
        gE = -15 - 3 / 4 * A + 17 * E + 67 / 8 * C
        gA = -3 / 2 + 31 / 2 * A - 3 / 4 * E - 129 / 8 * C
        # the log terms of psi, -9/8 log C - 11/4 log E, move at the rates of log_c_rate and log_e_rate
        return (gC * fC + gE * fE + gA * fA - 9 / 8 * (5 * A * (1 - C) - E)
                - 11 / 4 * (-lam + 7 * (1 - A) * (1 - E)))

    @proves("ShrinkWeak.area_shrinks")
    def test_area_shrinks(self):
        """With the engine's own Jacobian, each row of its second compound weighted (1, 2, 3/2)
        plus the Dulac rate is at most -1/1000, at random points of the cube (off the kink E = C)
        and forces from 0 to lambda_c/10; with Shrink's weights (1, 2, 1) the E-A row fails next
        to the lasting Eclipse at lambda = 0."""
        rnd = random.Random(1211)
        n = 0
        while n < 4000:
            C = rnd.choice([rnd.uniform(1e-4, 1), 10 ** rnd.uniform(-4, -1)])
            E, A = rnd.uniform(0, 1), rnd.uniform(0, 1)
            if abs(E - C) < 1e-3 or C + 1e-6 > 1 or E < 1e-6 or E + 1e-6 > 1:
                continue
            lam = self.LC / 10 * rnd.random()
            J = jacobian(self.P, (C, E, A), lam, h=1e-7)
            d = self.psi_dot(self.P, lam, C, E, A)
            for r in Shrink.compound_rows(J, w=(1.0, 2.0, 1.5)):
                self.assertLessEqual(r + d, -1e-3 + 1e-5, (C, E, A, lam))
            n += 1
        # next to the lasting Eclipse (5/6, 5/6, 1) at lambda = 0, on the side C < E, any Dulac
        # rate is about 0 (it rests there) and Shrink's E-A row is about 0 too
        x = (5 / 6 - 1e-4, 5 / 6, 1 - 1e-4)
        J = jacobian(self.P, x, 0.0, h=1e-7)
        self.assertGreater(Shrink.compound_rows(J)[2], -1e-2)
        self.assertLess(Shrink.compound_rows(J, w=(1.0, 2.0, 1.5))[2], -0.3)


class NoLoopWeak(unittest.TestCase):
    """NoLoopWeak.lean: no loops at weak forces (0 < lambda <= lambda_c/10) at the app's constants,
    by NoLoop's argument with face weights (1, 1/2, 2/3) and ShrinkWeak's Dulac weight."""

    P = Params(5, 1, 1, 7, 1)
    lamc = 35 / 36

    @staticmethod
    def psiQ(C, E, A):
        return (-57 / 4 * C - 15 * E - 3 / 2 * A + 27 / 2 * C ** 2 + 17 / 2 * E ** 2
                + 31 / 4 * A ** 2 + 67 / 8 * C * E - 129 / 8 * C * A - 3 / 4 * E * A)

    def psi(self, s):
        C, E, A = s
        return self.psiQ(C, E, A) - 9 / 8 * math.log(C) - 11 / 4 * math.log(E)

    def psidot(self, lam, s):
        return ShrinkWeak.psi_dot(self.P, lam, *s)

    @staticmethod
    def vF(W, u, d):
        return [W * (u[0] * d[1] - u[1] * d[0]), W * (u[0] * d[2] - u[2] * d[0]) / 2,
                W * (u[1] * d[2] - u[2] * d[1]) * 2 / 3]

    @proves("NoLoopWeak.psi_deriv", "NoLoopWeak.psiQ_ge", "NoLoopWeak.psiQ_le",
            "NoLoopWeak.psiDot_le")
    def test_psi(self):
        """psi moves at psiDot (finite differences of the flow); on the cube |psiQ| <= 100 and
        |psiDot| <= 3000."""
        rnd = random.Random(1711)
        for _ in range(300):
            s = (rnd.uniform(0.05, 1), rnd.uniform(0.05, 1), rnd.random())
            lam = rnd.uniform(0, 1)
            k = 1e-6
            f = rhs(self.P, s, lam)
            s2 = tuple(x + k * y for x, y in zip(s, f))
            s1 = tuple(x - k * y for x, y in zip(s, f))
            num = (self.psi(s2) - self.psi(s1)) / (2 * k)
            self.assertAlmostEqual(num, self.psidot(lam, s), delta=1e-4 * (1 + abs(num)))
        for _ in range(20000):
            s = (rnd.random(), rnd.random(), rnd.random())
            self.assertLessEqual(abs(self.psiQ(*s)), 100)
            self.assertLessEqual(abs(self.psidot(rnd.uniform(0, 1), s)), 3000)

    @proves("NoLoopWeak.face_low", "NoLoopWeak.vF_shift", "NoLoopWeak.vF_small")
    def test_face_low(self):
        """With d in the order cone the largest weighted face is at least m W |d| / 2; u ^ d and
        u ^ (d - u) agree; faces start at most 2 W U^2."""
        rnd = random.Random(1712)
        for _ in range(5000):
            u = [rnd.uniform(-1, 1) for _ in range(3)]
            m = NoLoop.mix(u)
            d = [rnd.uniform(0, 1), rnd.uniform(-1, 0), rnd.uniform(0, 1)]
            W = rnd.uniform(0.1, 3)
            v = self.vF(W, u, d)
            if m >= 0:
                self.assertLessEqual(m * max(map(abs, d)) * W, 2 * max(map(abs, v)) + 1e-12)
            v2 = self.vF(W, u, [x - y for x, y in zip(d, u)])
            for a, b in zip(v, v2):
                self.assertAlmostEqual(a, b, places=12)
            U = max(max(map(abs, u)), max(map(abs, d)))
            self.assertLessEqual(max(map(abs, v)), W * 2 * U * U + 1e-12)

    @proves("NoLoopWeak.wpush1", "NoLoopWeak.wpush2", "NoLoopWeak.wpush3",
            "NoLoopWeak.wrows_shrink")
    def test_wpush(self):
        """Each weighted face's linear part moves at most at its row (with weights 1, 1/2, 2/3)
        when it is the largest, and every row plus the Dulac rate is at most -1/1000."""
        rnd = random.Random(1713)
        n = 0
        while n < 3000:
            C, E, A = rnd.uniform(0.01, 1), rnd.uniform(0.01, 1), rnd.random()
            if abs(E - C) < 1e-3:
                continue
            s = 1.0 if C < E else 0.0
            lam = self.lamc / 10 * rnd.random()
            j11, j13 = 5 * A * (1 - 2 * C) - E, 5 * C * (1 - C)
            j22, j23 = -lam + 7 * (1 - A) * (1 - 2 * E), -7 * (1 - E) * E
            rows = [j11 + j22 + 2 * (-j23) + 1.5 * j13, j11 - 1 + s / 2 + 0.75 * C,
                    j22 - 1 + 2 * s / 3]
            d = self.psidot(lam, (C, E, A))
            for r in rows:
                self.assertLessEqual(r + d, -1e-3 + 1e-9)
            w = [rnd.uniform(-1, 1) for _ in range(3)]
            v = [w[0], w[1] / 2, w[2] * 2 / 3]
            lin = [(j11 + j22) * w[0] + j23 * w[1] - j13 * w[2],
                   -s * w[0] + (j11 - 1) * w[1] - C * w[2],
                   -s * w[0] + (j22 - 1) * w[2]]
            vr = [lin[0], lin[1] / 2, lin[2] * 2 / 3]
            i = max(range(3), key=lambda j: abs(v[j]))
            self.assertLessEqual(v[i] * vr[i], rows[i] * v[i] ** 2 + 1e-12)
            n += 1

    @proves("NoLoopWeak.vF_deriv", "NoLoopWeak.push_good", "NoLoopWeak.push_bad",
            "NoLoopWeak.push_any")
    def test_push(self):
        """Along three engine paths p, p(. + h), q at weak forces, the largest weighted face
        shrinks at rate at least 1/2000 away from the kink and grows at most at a fixed R near it."""
        rnd = random.Random(1714)
        for _ in range(40):
            lam = rnd.uniform(0.001, self.lamc / 10)
            x = (rnd.uniform(0.2, 1), rnd.uniform(0.2, 1), rnd.random())
            h = 0.01
            ph = simulate(self.P, x, lam, h).final
            q0 = (max(x[0], ph[0]), min(x[1], ph[1]), max(x[2], ph[2]))
            def state(s0, t):
                return simulate(self.P, s0, lam, t).final if t > 0 else s0
            for t in (0.3, 1.0, 1.7):
                p, pp, q = state(x, t), state(ph, t), state(q0, t)
                k = 1e-6
                def v_step(sg):
                    st = [tuple(a + sg * k * b for a, b in zip(z, rhs(self.P, z, lam)))
                          for z in (p, pp, q)]
                    u = [a - b for a, b in zip(st[1], st[0])]
                    d = [a - b for a, b in zip(st[2], st[0])]
                    return self.vF(math.exp(self.psi(st[2])), u, d)
                vp, vm = v_step(1), v_step(-1)
                u = [a - b for a, b in zip(pp, p)]
                d = [a - b for a, b in zip(q, p)]
                W = math.exp(self.psi(q))
                v = self.vF(W, u, d)
                g = self.psidot(lam, q)
                fp, fpp, fq = rhs(self.P, p, lam), rhs(self.P, pp, lam), rhs(self.P, q, lam)
                mu = [a - b for a, b in zip(fpp, fp)]
                md = [a - b for a, b in zip(fq, fp)]
                r = [mu[0] * d[1] + u[0] * md[1] - mu[1] * d[0] - u[1] * md[0],
                     mu[0] * d[2] + u[0] * md[2] - mu[2] * d[0] - u[2] * md[0],
                     mu[1] * d[2] + u[1] * md[2] - mu[2] * d[1] - u[2] * md[1]]
                w = [u[0] * d[1] - u[1] * d[0], u[0] * d[2] - u[2] * d[0], u[1] * d[2] - u[2] * d[1]]
                vR = [W * (g * w[0] + r[0]), W * (g * w[1] + r[1]) / 2,
                      W * (g * w[2] + r[2]) * 2 / 3]
                for i in range(3):
                    num = (vp[i] - vm[i]) / (2 * k)
                    self.assertAlmostEqual(num, vR[i], delta=1e-5 * (abs(vR[i]) + max(map(abs, v))) + 1e-15)
                i = max(range(3), key=lambda j: abs(v[j]))
                if v[i] != 0:
                    rate = v[i] * vR[i] / v[i] ** 2
                    if abs(p[1] - p[0]) > 0.05:
                        self.assertLessEqual(rate, -1 / 2000)
                    else:
                        self.assertLessEqual(rate, 3000 + 16 * 42 * 15 / 0.001)

    @proves("NoLoopWeak.no_loop_weak")
    def test_no_loop_weak(self):
        """At the app's constants and 0 < lambda <= lambda_c/10, engine paths with a self come to
        rest: none settles into a loop."""
        rnd = random.Random(1715)
        for _ in range(24):
            lam = rnd.uniform(0.002, self.lamc / 10)
            x = (rnd.uniform(0.01, 1), rnd.uniform(0.01, 1), rnd.uniform(0, 1))
            tr = simulate(self.P, x, lam, 3000.0)
            f = rhs(self.P, tr.final, lam)
            self.assertLess(max(map(abs, f)), 1e-5, (lam, x))


class Claim001(unittest.TestCase):
    """Fixed-profile Theorem 2 and the finite-time knot example."""

    @proves("Claim001.fixed_profile_realization")
    def test_fixed_profile_realization(self):
        # A finite exact probability space, including a positive profile
        # at a null point. Pointwise and essential support are different.
        Fq = Fraction
        weights = (Fq(1, 4), Fq(1, 2), Fq(1, 4), Fq(0))
        phi = (Fq(0), Fq(1), Fq(2), Fq(5))
        mass = lambda f: sum(w * v for w, v in zip(weights, f))
        support = lambda f: {i for i, v in enumerate(f) if v > 0}
        self.assertEqual(sum(weights), 1)
        self.assertEqual(mass(phi), 1)
        self.assertEqual(support(phi), {1, 2, 3})
        self.assertEqual(sum(weights[i] for i in support(phi)), Fq(3, 4))
        for r in (Fq(-3), Fq(0), Fq(1, 10**400), Fq(1, 3), Fq(1), Fq(9)):
            cr = tuple(r * v for v in phi)
            self.assertEqual(mass(cr), r)
            if r > 0:
                self.assertEqual(support(cr), support(phi))
            elif r == 0:
                self.assertEqual(support(cr), set())
            for z in (Fq(-1), Fq(0), Fq(1, 3), Fq(1), Fq(8)):
                ez = tuple(z * v for v in phi)
                self.assertEqual(mass(tuple(abs(x-y) for x, y in zip(cr, ez))), abs(r-z))
        # Same L1 equivalence class, different pointwise support at a null point.
        other = phi[:-1] + (Fq(0),)
        self.assertEqual(mass(tuple(abs(x-y) for x, y in zip(phi, other))), 0)
        self.assertNotEqual(support(phi), support(other))

    @proves("Claim001.external_decay_halfline")
    def test_external_decay_halfline(self):
        # Exact logistic special case, C=e^t/(3+e^t), E=0, A=1.
        # Evaluate at t=log(z), so the coordinate and derivative are rational.
        p = Params(1, 1, 1, 1, 1)
        for z in (Fraction(1), Fraction(2), Fraction(10), Fraction(10**20)):
            c = z / (3 + z)
            self.assertEqual(rhs(p, (c, 0, 1), Fraction(7)),
                             (3*z/(3+z)**2, 0, 0))
            self.assertGreater(c, 0)
        def forward_force(t):
            if t < 0:
                raise AssertionError("negative-time force is not given")
            return math.sqrt(t)
        tr = simulate(p, (.25, 0, 1), forward_force, 16)
        for t, (c, e, a) in zip(tr.t, tr.states):
            self.assertAlmostEqual(c, 1/(1+3*math.exp(-t)), delta=1e-8)
            self.assertGreater(c, 0)
            self.assertEqual(e, 0)
            self.assertEqual(a, 1)
        # This numerical sample is not a proof of the half-line theorem.

    @proves("Claim001.external_decay_claim001")
    def test_external_decay_claim001(self):
        # On a normalized finite fixed profile, positive scalar samples have
        # unchanged internal support even below the floating-point display floor.
        # The finite-time positivity of E preserves its support until the limit.
        # The exact L1 identity and verdict bridge are mathematical mirrors.
        Fq = Fraction
        phi = (Fq(0), Fq(1), Fq(2), Fq(5))
        weights = (Fq(1, 4), Fq(1, 2), Fq(1, 4), Fq(0))
        S = {1, 2, 3}
        support = lambda f: {i for i, v in enumerate(f) if v > 0}
        mass = lambda f: sum(w*v for w, v in zip(weights, f))
        for n in (1, 10, 10**12, 10**400):
            eps = Fq(1, n+1)
            c, e = 1-eps, eps
            ci = tuple(c*v for v in phi)
            ex = tuple(e*v for v in phi)
            self.assertEqual(support(ci), S)
            self.assertEqual(support(ex), S)
            self.assertEqual(mass(tuple(abs(x-y) for x, y in zip(ci, phi))), eps)
            self.assertEqual(mass(ex), eps)
            self.assertEqual(knot_operator(support(ci), support(ex)).knot_set(), S)
        tiny = tuple(Fq(1, 10**400)*v for v in phi)
        self.assertEqual(support(tiny), S)
        self.assertTrue(all(float(x) == 0.0 for x in tiny))
        limiting_external = (Fq(0),)*len(phi)
        verdict = knot_operator(support(phi), support(limiting_external))
        self.assertEqual(verdict.told_true(), S)
        self.assertEqual(verdict.told_false(), set())
        self.assertEqual(verdict.knot_set(), set())
        self.assertEqual([verdict[i] for i in range(len(phi))], [N, T, T, T])

    @proves("Claim001.knots_persist_until_limit")
    def test_knots_persist_until_limit(self):
        # Exact differential comparison on sampled rational cube points.
        p = Params(1, 1, 1, 1, 1)
        grid = tuple(Fraction(i, 8) for i in range(9))
        for e in grid:
            for a in grid:
                ed = rhs(p, (Fraction(1, 2), e, a), Fraction(2))[1]
                self.assertLessEqual(-2*e, ed)
                self.assertLessEqual(ed, -e)
        # Numerical illustration, not the universal finite-time proof.
        tr = simulate(p, (1, 1, 1), 2, 20)
        for c, e, a in tr.states:
            self.assertGreater(c, 0)
            self.assertGreater(e, 0)
            self.assertEqual(knot_operator({0}, {0})[0], B)
        self.assertAlmostEqual(tr.final[0], 1, delta=1e-6)
        self.assertLess(tr.final[1], 1e-6)
        self.assertAlmostEqual(tr.final[2], 1, delta=1e-6)
        self.assertEqual(knot_operator({0}, set())[0], T)


class Claim002(unittest.TestCase):
    """Theorem 3, all four assertions; numerical mirrors are not proofs."""

    @proves("Claim002.forward_exists")
    def test_forward_exists(self):
        p = Params(3, 1, 1, 4, 1)
        # The force is supplied only on the forward half-line.
        def force(t):
            if t < 0:
                raise AssertionError("negative-time force is not supplied")
            return 2 + math.sin(t)**2
        for start in ((0, 0, 0), (1, 1, 1), (.2, .7, .4)):
            tr = simulate(p, start, force, 5)
            self.assertEqual(tuple(tr.states[0]), start)
            self.assertTrue(all(0 <= x <= 1 for row in tr.states for x in row))

    @proves("Claim002.asis_local_exp")
    def test_asis_local_exp(self):
        for p, lam in ((Params(3, 1, 1, 4, 1), .5),
                       (Params(1, 2, 3, 2, .5), .25),
                       (Params(1, 1, 1, 1, 1), 2)):
            self.assertEqual(rhs(p, (1, 0, 1), lam), (0, 0, 0))
            # Constants from the exact proof, evaluated here in binary64.
            m = min(.5, p.beta*lam/(2*p.delta))
            u = min(.25, p.alpha/(8*p.gamma))
            g = p.beta*lam - p.delta*m
            k = 2*p.gamma/g
            lo, hi = min(1, k), max(1, k)
            rate = min(p.alpha*(1-m)/2, g/2, p.eta)
            r = min(.5, u, m)
            self.assertGreater(rate, 0)
            self.assertGreater(r, 0)
            self.assertGreater(g, 0)
            for scale in (1, .01):
                start = (1-r*scale/4, r*scale/5, 1-r*scale/6)
                initial_error = abs(start[0]-1)+abs(start[1])+abs(start[2]-1)
                self.assertLess(initial_error, r)
                tr = simulate(p, start, lam, 25)
                for t, (c,e,a) in zip(tr.t, tr.states):
                    err = abs(c-1)+abs(e)+abs(a-1)
                    bound = hi/lo*initial_error*math.exp(-rate*t)
                    self.assertLessEqual(err, bound + 2e-9)

    @proves("Claim002.above_critical_inequalities")
    def test_above_critical_inequalities(self):
        # Exact represented parameter arithmetic, all three coupling regimes.
        F = Fraction
        for alpha, gamma in ((3,1), (1,1), (1,3), (11,4), (4,11)):
            for beta, delta in ((1,4), (7,13), (5,1331)):
                p = Params(alpha,beta,gamma,delta,1)
                threshold = (F(delta,beta)*alpha*gamma/(alpha+gamma)**2
                             if gamma < alpha else F(delta,4*beta))
                self.assertEqual(critical_force_exact(p), threshold)
                lam = threshold + F(1,10**40)
                self.assertGreater(beta*lam, 0)
                self.assertLess(delta*alpha*gamma, beta*lam*(alpha+gamma)**2)
                if alpha <= gamma:
                    self.assertLess(delta, 4*beta*lam)

    @proves("Claim002.supercritical_return")
    def test_supercritical_return(self):
        for p, lam in ((Params(3,1,1,4,1), .875),
                       (Params(1,1,1,4,1), 1.5),
                       (Params(1,1,3,4,1), 1.5)):
            self.assertEqual(threshold_relation(p, lam), 1)
            for start in ((.45,.6,.4), (.8,.1,.9)):
                tr = simulate(p, start, lam, 250)
                for x,y in zip(tr.final,(1,0,1)):
                    self.assertAlmostEqual(x,y,delta=1e-7)

    @proves("Claim002.moving_force_return")
    def test_moving_force_return(self):
        p = Params(1,1,3,4,1)
        def force(t):
            if t < 0:
                raise AssertionError("negative-time force is not supplied")
            return 1.5 + math.sin(t)**2
        self.assertGreater(p.beta*1.5, p.delta/4)
        for start in ((.1,.8,.3), (.8,.1,.9)):
            tr = simulate(p, start, force, 160)
            for x,y in zip(tr.final,(1,0,1)):
                self.assertAlmostEqual(x,y,delta=1e-7)


    @proves("Claim002.upper_root")
    def test_upper_root(self):
        # Rational roots arbitrarily near the fold or transverse boundary.
        F = Fraction
        for alpha, gamma in ((3,1),(1,1),(1,3),(11,4),(4,11)):
            beta, delta = 7, 13
            boundary = max(F(1,2), F(alpha,alpha+gamma))
            for n in (1, 4, 12, 40):
                v = boundary+(1-boundary)/10**n
                lam = F(delta,beta)*v*(1-v)
                p = Params(alpha,beta,gamma,delta,1)
                self.assertLess(lam,critical_force_exact(p))
                self.assertGreater(v,F(1,2))
                self.assertLess(v,1)
                self.assertEqual(delta*v*(1-v),beta*lam)
                self.assertLess(alpha*(1-v),gamma*v)
                self.assertLess(1-v,v)

    @staticmethod
    def _vanature_constants(p,v):
        b = 1/(2*(1-v))
        d = min(1,(b-1)/2)
        mu = p.gamma*v-p.alpha*(1-v)
        Rmax = min(v/4,(v-Fraction(1,2))/(2*b),mu/(2*(p.alpha*b+p.gamma)))
        rate = min(mu/4,p.delta*v*(v-Fraction(1,2))/8,p.eta*(b-1-d)/(2*b))
        return b,d,Rmax,rate

    @proves("Claim002.vanature_local_exp")
    def test_vanature_local_exp(self):
        # Exact rational inward walls; ordinary numerical trajectories are
        # supplementary, not a rigorous enclosure of integration error.
        F = Fraction
        for alpha,gamma,v in ((3,1,F(4,5)),(1,1,F(7,10)),(1,3,F(3,5)),
                              (3,1,F(3,4)+F(1,10**12)),
                              (1,1,F(1,2)+F(1,10**12))):
            p = Params(alpha,1,gamma,4,1)
            lam = 4*v*(1-v)
            # Keep this wall oracle in rational arithmetic.
            b = 1/(2*(1-v))
            d = min(F(1),(b-1)/2)
            mu = gamma*v-alpha*(1-v)
            R = min(v/4,(v-F(1,2))/(2*b),mu/(2*(alpha*b+gamma)))
            rate = min(mu/4,4*v*(v-F(1,2))/8,(b-1-d)/(2*b))
            self.assertGreater(R*rate,0)
            for q in (R,R/10,R/10**6):
                for c in (F(0),d*q):
                    for x in (-q,q):
                        for y in (-b*q,b*q):
                            e,a = v+x,1-v+y
                            self.assertLess(c,e)
                            self.assertTrue(all(0<=z<=1 for z in (c,e,a)))
                            dc = alpha*a*c*(1-c)-gamma*e*c
                            de = -lam*e+4*(1-a)*(1-e)*e
                            da = 1-max(e-c,0)-a
                            if c == d*q:
                                self.assertGreater(-d*rate*q-dc,0)
                            self.assertGreater(-2*rate*q*q-2*x*de,0)
                            self.assertGreater(-2*rate*(b*q)**2-2*y*da,0)
            if R < F(1,10**9):
                continue  # exact wall test above covers near-degenerate cases
            vf = float(v)
            radius = float(d*R)
            M = float((d+1+b)/d)
            for scale in (1,.01):
                start = (radius*scale/4,vf+radius*scale/5,1-vf-radius*scale/6)
                initial = abs(start[0])+abs(start[1]-vf)+abs(start[2]-(1-vf))
                self.assertLess(initial,radius)
                tr = simulate(p,start,float(lam),25)
                for t,(c,e,a) in zip(tr.t,tr.states):
                    err = abs(c)+abs(e-vf)+abs(a-(1-vf))
                    self.assertLessEqual(err,M*initial*math.exp(-float(rate)*t)+2e-9)

    @proves("Claim002.subcritical_distinct_outcomes", "Claim002.claim002_theorem3")
    def test_subcritical_distinct_outcomes(self):
        # At identical force and positive-C starts, both attracting outcomes
        # occur. The composed theorem also includes the earlier three parts,
        # exercised by their separate mirrors in this class.
        for alpha,gamma,v in ((3,1,.85),(1,1,.7),(1,3,.7)):
            p = Params(alpha,1,gamma,4,1)
            lam = 4*v*(1-v)
            self.assertEqual(threshold_relation(p,lam),-1)
            b,d,R,rate = self._vanature_constants(p,v)
            c = min(d*R/2,.5)
            self.assertGreater(c,0)
            for start,target in (((1,0,1),(1,0,1)),((c,v,1-v),(0,v,1-v))):
                tr = simulate(p,start,lam,300)
                for x,y in zip(tr.final,target):
                    self.assertAlmostEqual(x,y,delta=2e-7)


    @proves("Claim002Interior.interior_pair")
    def test_interior_pair(self):
        # Rational arithmetic for the strict inequalities, including arbitrarily
        # near-critical rational upper roots. Numerical runs only illustrate
        # selected moderate cases; they do not establish a trajectory theorem.
        F = Fraction
        for alpha, gamma in ((3,1), (1,1), (1,3), (11,4), (4,11)):
            beta, delta, eta = 1, 4, 1
            params = Params(alpha,beta,gamma,delta,eta)
            v_boundary = max(F(1,2), F(alpha,alpha+gamma))
            for n in (1, 4, 12, 40):
                v = v_boundary + (1-v_boundary)/10**n
                lam = F(delta,beta)*v*(1-v)
                self.assertLess(lam,critical_force_exact(params))
                r_as = min(F(1,2),F(1,4),F(alpha,8*gamma),beta*lam/(2*delta))
                b = 1/(2*(1-v))
                d = min(F(1),(b-1)/2)
                mu = gamma*v-alpha*(1-v)
                r_v = d*min(v/4,(v-F(1,2))/(2*b),mu/(2*(alpha*b+gamma)))
                p = min(F(1,4),r_as/6,r_v/2)
                self.assertGreater(p,0)
                self.assertLess(p,F(1,2))
                self.assertLess(3*p,r_as)
                self.assertLess(p,r_v)
                starts = ((1-p,p,1-p),(p,v,1-v))
                targets = ((1,0,1),(0,v,1-v))
                for start,target in zip(starts,targets):
                    self.assertTrue(all(0 < z < 1 for z in start))
                    self.assertNotEqual(start,target)
                self.assertNotEqual(*targets)
        for alpha,gamma,v in ((3,1,.85),(1,1,.7),(1,3,.7)):
            params = Params(alpha,1,gamma,4,1)
            lam = 4*v*(1-v)
            r_as = min(.5,.25,alpha/(8*gamma),lam/8)
            _,d,R,_ = self._vanature_constants(params,v)
            p = min(.25,r_as/6,d*R/2)
            for start,target in (((1-p,p,1-p),(1,0,1)),((p,v,1-v),(0,v,1-v))):
                self.assertTrue(all(0 < z < 1 for z in start))
                self.assertNotEqual(start,target)
                tr = simulate(params,start,lam,300)
                for x,y in zip(tr.final,target):
                    self.assertAlmostEqual(x,y,delta=2e-7)


class Threshold(unittest.TestCase):
    """Threshold.lean: the threshold curve. A start (C, E, A) comes home exactly when C is above
    thr(E, A); thr rises with E, falls with A, is 0 at and above lambda_c and above 0 somewhere
    below it, and lies between the R2 and no-return bounds."""

    P = DEFAULTS
    lamc = lambda_c(DEFAULTS)

    @proves("Threshold.path_of", "Threshold.stays_cube")
    def test_paths_stay_in_cube(self):
        rnd = random.Random(2101)
        for _ in range(20):
            x = (rnd.random(), rnd.random(), rnd.random())
            tr = simulate(self.P, x, rnd.uniform(0.01, 2) * self.lamc, 200.0)
            for s in tr.states:
                for v in s:
                    self.assertGreaterEqual(v, -1e-9)
                    self.assertLessEqual(v, 1 + 1e-9)

    @proves("Threshold.zero_stays", "Threshold.not_home_zero")
    def test_no_self_stays_gone(self):
        for e, a in ((0.1, 0.9), (0.5, 0.5), (0.9, 0.1)):
            tr = simulate(self.P, (0.0, e, a), 2 * self.lamc, 500.0)
            self.assertTrue(all(s[0] == 0.0 for s in tr.states))
            self.assertFalse(comes_home(self.P, (0.0, e, a), 2 * self.lamc))

    @proves("Threshold.home_up")
    def test_home_up(self):
        rnd = random.Random(2102)
        lam = self.lamc / 2
        for _ in range(30):
            x = (rnd.random(), rnd.random(), rnd.random())
            if not comes_home(self.P, x, lam):
                continue
            y = (rnd.uniform(x[0], 1), rnd.uniform(0, x[1]), rnd.uniform(x[2], 1))
            self.assertTrue(comes_home(self.P, y, lam), (x, y))

    @proves("Threshold.tendsto_of_exp")
    def test_tendsto_of_exp(self):
        # |f(t + T) - L| <= B e^(-s t): the gap is below any eps from T + ln(B/eps)/s on
        B, s, T, L = 3.0, 0.5, 2.0, 1.0
        f = lambda t: L + B * math.exp(-s * (t - T)) * math.cos(t)
        for eps in (0.1, 1e-3, 1e-6):
            t0 = T + math.log(B / eps) / s
            self.assertTrue(all(abs(f(t0 + k) - L) <= eps * (1 + 1e-12) for k in range(1, 50)))

    @proves("Threshold.home_of_W", "Threshold.late_home")
    def test_r2_starts_come_home(self):
        rnd = random.Random(2103)
        n = 0
        for _ in range(400):
            x = (rnd.random(), rnd.random(), rnd.random())
            lam = rnd.uniform(0.01, 2) * self.lamc
            C, E, A = x
            if (C > E and self.P.alpha * A * (1 - E) > self.P.gamma * E
                    and self.P.beta * lam >= self.P.delta * (1 - A) * (1 - E)):
                n += 1
                self.assertTrue(comes_home(self.P, x, lam), (x, lam))
        self.assertGreater(n, 10)

    @proves("Threshold.paths_close")
    def test_paths_close(self):
        p = self.P
        rnd = random.Random(2104)
        for _ in range(10):
            lam = rnd.uniform(0.1, 2) * self.lamc
            L = 3 * p.alpha + 2 * p.gamma + p.beta * lam + 3 * p.delta + 3 * p.eta
            x = (rnd.uniform(0.05, 1), rnd.uniform(0.05, 1), rnd.random())
            y = tuple(min(1.0, max(0.01, v + rnd.uniform(-1e-3, 1e-3))) for v in x)
            d0 = max(abs(u - v) for u, v in zip(x, y))
            for t in (0.1, 0.5, 1.0):
                a = simulate(p, x, lam, t).final
                b = simulate(p, y, lam, t).final
                self.assertLessEqual(max(abs(u - v) for u, v in zip(a, b)), d0 * math.exp(L * t) + 1e-9)

    @proves("Threshold.home_open", "Threshold.home_iff", "Threshold.home_above",
            "Threshold.not_home_below")
    def test_home_iff(self):
        lam = self.lamc / 2
        for e, a in ((0.5, 0.0), (0.8, 0.3), (0.95, 0.6)):
            th = home_threshold(self.P, lam, e, a)
            self.assertGreater(th, 0)
            for c in (th * 1.02, min(1.0, th + 0.05), 1.0):
                self.assertTrue(comes_home(self.P, (c, e, a), lam))
            for c in (0.0, th * 0.98, th / 2):
                self.assertFalse(comes_home(self.P, (c, e, a), lam))

    @proves("Threshold.thr_set_bdd", "Threshold.thr_mem", "Threshold.thr_mono_e",
            "Threshold.thr_anti_a")
    def test_thr_monotone(self):
        for f in (0.5, 0.9):
            lam = f * self.lamc
            grid = [[home_threshold(self.P, lam, e, a, iters=16) for a in (0.0, 0.3, 0.6, 0.9)]
                    for e in (0.5, 0.8, 0.95)]
            for row in grid:
                for v in row:
                    self.assertTrue(0 <= v <= 1)
                for v, w in zip(row, row[1:]):
                    self.assertLessEqual(w, v + 1e-4)
            for r1, r2 in zip(grid, grid[1:]):
                for v, w in zip(r1, r2):
                    self.assertLessEqual(v, w + 1e-4)

    @proves("Threshold.thr_zero_of_all", "Threshold.thr_zero_above")
    def test_zero_above(self):
        for f in (1.2, 2.0):
            for e, a in ((0.5, 0.0), (0.95, 0.6), (0.99, 0.0)):
                self.assertLess(home_threshold(self.P, f * self.lamc, e, a, iters=14), 1e-3)

    @proves("Threshold.thr_zero_at_lc")
    def test_zero_at_lc(self):
        # at exactly lambda_c the return is slow (no rate), so look at the self rising for good
        for e, a in ((0.5, 0.0), (0.95, 0.6)):
            tr = simulate(self.P, (0.05, e, a), self.lamc, 4000.0)
            self.assertGreater(tr.final[0], 0.5)

    @proves("Threshold.not_home_of_low", "Threshold.thr_pos_below", "Threshold.threshold_curve")
    def test_pos_below(self):
        for f in (0.5, 0.9):
            self.assertGreater(home_threshold(self.P, f * self.lamc, 0.95, 0.0, iters=16), 1e-3)

    @proves("Threshold.thr_le_of_r2")
    def test_r2_bound(self):
        p = self.P
        rnd = random.Random(2105)
        n = 0
        while n < 6:
            lam = rnd.uniform(0.3, 1) * self.lamc
            e, a = rnd.random(), rnd.random()
            if p.gamma * e < p.alpha * a * (1 - e) and p.delta * (1 - a) * (1 - e) <= p.beta * lam:
                n += 1
                self.assertLessEqual(home_threshold(p, lam, e, a, iters=14), e + 1e-4)

    @proves("Threshold.le_thr_of_no_return")
    def test_no_return_bound(self):
        p = self.P
        rnd = random.Random(2106)
        n = 0
        for _ in range(4000):
            lam = rnd.uniform(0.02, 1) * self.lamc
            c, e, a = rnd.uniform(0, 0.3), rnd.uniform(0.5, 1), rnd.random()
            a0 = max(a, 1 - e + c)
            if (a0 <= 1 and p.alpha * a0 < p.gamma * e
                    and p.beta * lam <= p.delta * (1 - a0) * (1 - e)):
                n += 1
                self.assertFalse(comes_home(p, (c, e, a), lam))
                if n <= 3:
                    self.assertGreaterEqual(home_threshold(p, lam, e, a, iters=14), c)
        self.assertGreater(n, 3)

    @proves("Threshold.thr_high_lasting")
    def test_high_lasting(self):
        lam = 0.04 / 27
        for e, a in ((0.965, 0.74), (0.97, 0.78), (0.979, 0.82)):
            self.assertGreaterEqual(home_threshold(self.P, lam, e, a, iters=14), 0.77)


class LastingAny(unittest.TestCase):
    """lean/LastingAny.lean against equilibria, eigenvalues3, simulate, rhs and lasting_window."""

    @staticmethod
    def _consts(rnd):
        """Random constants above the line 8a^2 > 18ag + 27g^2."""
        g = rnd.uniform(0.2, 2)
        a = g * rnd.uniform(3.4, 30)
        return Params(a, rnd.uniform(1, 40), g, rnd.uniform(0.5, 12), rnd.uniform(0.1, 5))

    @staticmethod
    def _P(p, u):
        a, g = p.alpha, p.gamma
        return 2 * a * a * u ** 3 - (4 * a * a + 3 * a * g) * u ** 2 + (2 * a * a + 2 * a * g) * u - a * g - g * g

    @staticmethod
    def _lU(p, u):
        a, g = p.alpha, p.gamma
        return p.delta * u * (g - a * u * (1 - u)) / (a * (1 - u) + g)

    @staticmethod
    def _v(p, C, E):
        """The weight of push_vec (and Lasting.eclipse_stable_of_neg)."""
        a, g, d, h = p.alpha, p.gamma, p.delta, p.eta
        P_ = a * (1 - E + C) * C
        q = d * (E - C) * E
        k = d * E * (1 - E)
        gC, aC1 = g * C, a * C * (1 - C)
        return (aC1 * h + aC1 * q + h * gC + h * (q - k) + gC * k, h * (k + (P_ - aC1)) + k * P_,
                h * gC + h * P_ + h * q + P_ * q)

    def _lasting_rests(self, n, seed):
        rnd = random.Random(seed)
        out = []
        while len(out) < n:
            p = self._consts(rnd)
            lo, hi = lasting_window(p)
            lam = lo + (hi - lo) * rnd.uniform(0.1, 0.9)
            for e in equilibria(p, lam):
                if e.kind == "eclipse" and e.stable:
                    out.append((p, lam, e.state))
        return out

    @proves("LastingAny.push_vec", "LastingAny.lasting_faces", "LastingAny.lasting_rest_R")
    def test_push_and_faces(self):
        """At lasting rests of random constants: R < 0, the weight v is positive with all three
        rows below 0, and each face of the box rest +- eps v is pushed inward."""
        for p, lam, (C, E, A) in self._lasting_rests(40, 1101):
            a, g = p.alpha, p.gamma
            self.assertLess(Lasting._detR(p, C, E), 0)
            v1, v2, v3 = self._v(p, C, E)
            self.assertTrue(min(v1, v2, v3) > 0)
            self.assertLess(-(a * (1 - E + C)) * v1 + g * v2 + a * (1 - C) * v3, 0)
            self.assertLess((1 - E) * v3, (E - C) * v2)
            self.assertLess(v1 + v2, v3)
            eps = 1e-4 / max(v1, v2, v3)
            for sC, sE, sA in product((-1, 0, 1), repeat=3):
                x = (C + sC * eps * v1, E + sE * eps * v2, A + sA * eps * v3)
                f = rhs(p, x, lam)
                if sC:
                    self.assertLess(sC * f[0], 0, (p, lam, x))
                if sE:
                    self.assertLess(sE * f[1], 0, (p, lam, x))
                if sA:
                    self.assertLess(sA * f[2], 0, (p, lam, x))

    @proves("LastingAny.box_shrinks", "LastingAny.lasting_attracts", "LastingAny.tendsto_of_exp_bound",
            "LastingAny.third_ending_any")
    def test_attracts(self):
        """Paths from a small box around a lasting rest keep C > c/2 and C < E and settle at it."""
        rnd = random.Random(1102)
        for p, lam, (C, E, A) in self._lasting_rests(12, 1103):
            r = 0.2 * min(C, E - C, 1 - E)
            for _ in range(3):
                s0 = tuple(x + rnd.uniform(-r, r) * 0.05 for x in (C, E, A))
                for T in (5.0, 50.0):
                    x = simulate(p, s0, lam, T).final
                    self.assertGreater(x[0], C / 2)
                    self.assertLess(x[0], x[1])
                x = simulate(p, s0, lam, 3000.0).final
                self.assertLess(max(abs(x[0] - C), abs(x[1] - E), abs(x[2] - A)), 1e-4, (p, lam, s0, x))

    @proves("LastingAny.on_branch", "LastingAny.from_branch", "LastingAny.lastingAt_iff")
    def test_branch(self):
        """Every resting Eclipse is on the branch u = E - C (self cU, force lU, R den = -P), and it
        is lasting exactly when P(u) > 0."""
        rnd = random.Random(1104)
        seen = {True: 0, False: 0}
        for _ in range(150):
            p = Params(rnd.uniform(0.5, 30), rnd.uniform(1, 40), rnd.uniform(0.2, 2),
                       rnd.uniform(0.5, 12), rnd.uniform(0.1, 5))
            lam = lambda_c(p) * rnd.uniform(0.001, 0.999)
            for C, E, A in eclipse_equilibria(p, lam):
                u = E - C
                a, g = p.alpha, p.gamma
                den = a * (1 - u) + g
                self.assertAlmostEqual(C, (a * (1 - u) - g * u) / den, places=9)
                self.assertAlmostEqual(p.beta * lam, self._lU(p, u), delta=1e-9 * (1 + p.delta))
                self.assertAlmostEqual(Lasting._detR(p, C, E) * den, -self._P(p, u),
                                       delta=1e-8 * (1 + a * a))
                if abs(self._P(p, u)) > 1e-6 * a * a:
                    st = all(z.real < 0 for z in eigenvalues3(jacobian(p, (C, E, A), lam)))
                    self.assertEqual(st, self._P(p, u) > 0, (p, lam, u))
                    seen[st] += 1
        self.assertTrue(seen[True] > 0 and seen[False] > 0, seen)

    @proves("LastingAny.cubic_mid", "LastingAny.lU_deriv", "LastingAny.lU_anti", "LastingAny.good_between",
            "LastingAny.good_open", "LastingAny.good_Icc", "LastingAny.eq_ioo")
    def test_branch_shape(self):
        """lU' = -delta P / den^2; P > 0 between two good points; lU falls along the good stretch,
        which is one open interval."""
        rnd = random.Random(1105)
        for _ in range(60):
            p = self._consts(rnd)
            a, g = p.alpha, p.gamma
            for _ in range(5):
                u = rnd.uniform(0.01, 0.95)
                h = 1e-6
                num = (self._lU(p, u + h) - self._lU(p, u - h)) / (2 * h)
                den = a * (1 - u) + g
                self.assertAlmostEqual(num, -p.delta * self._P(p, u) / den ** 2,
                                       delta=1e-4 * (1 + abs(num)))

            def good(u):
                return 0 < u and g * u < a * (1 - u) and a * u * (1 - u) < g and self._P(p, u) > 0
            grid = [k / 4000 for k in range(1, 4000)]
            gs = [u for u in grid if good(u)]
            self.assertTrue(gs)
            # one stretch, no gaps
            self.assertTrue(all(good(u) for u in grid if gs[0] <= u <= gs[-1]))
            vals = [self._lU(p, u) for u in gs]
            self.assertTrue(all(x > y for x, y in zip(vals, vals[1:])))
            self.assertLess(self._P(p, 1.0), 0)
            self.assertGreater(self._P(p, 3.0), 0)

    @proves("LastingAny.lasting_window")
    def test_window(self):
        """A lasting resting Eclipse exists exactly for forces inside the engine's window, and the
        window lies below lambda_c; none exists at any force below the line."""
        rnd = random.Random(1106)
        for _ in range(60):
            p = self._consts(rnd)
            lo, hi = lasting_window(p)
            self.assertTrue(0 <= lo < hi <= lambda_c(p))
            tests = [lo + (hi - lo) * t for t in (0.01, 0.5, 0.99)] + [hi * 1.01, hi * 1.3]
            if lo > 0:
                tests += [lo * 0.99, lo * 0.5]
            for lam in tests:
                st = any(e.kind == "eclipse" and e.stable for e in equilibria(p, lam))
                self.assertEqual(st, lo < lam < hi, (p, lo, hi, lam))
        for _ in range(30):
            g = rnd.uniform(0.2, 2)
            p = Params(g * rnd.uniform(0.3, 3.2), rnd.uniform(1, 40), g, rnd.uniform(0.5, 12), rnd.uniform(0.1, 5))
            self.assertIsNone(lasting_window(p))
            for t in (0.01, 0.1, 0.5, 0.9):
                self.assertFalse(any(e.kind == "eclipse" and e.stable for e in equilibria(p, t * lambda_c(p))))


class Curve(unittest.TestCase):
    """lean/Curve.lean: the threshold curve has no jumps, is made of whole paths, and is 0 with no
    outside word. Against simulate, comes_home and home_threshold."""

    P = DEFAULTS
    lamc = lambda_c(DEFAULTS)

    @proves("Curve.gw_mono", "Curve.gw_pos", "Curve.gw_strict")
    def test_growth_floor(self):
        # f' = -K f + g with g >= 0: f e^(K t) never falls; above 0 once g > 0 somewhere
        K = 1.5
        g = lambda t: max(0.0, t - 1.0)
        f, t, h = 0.0, 0.0, 1e-3
        prev = 0.0
        while t < 4:
            f += h * (-K * f + g(t))
            t += h
            w = f * math.exp(K * t)
            self.assertGreaterEqual(w, prev - 1e-12)
            prev = w
            if t > 1.1:
                self.assertGreater(f, 0)

    @proves("Curve.path_unique", "Curve.home_iff_path", "Curve.shift_path", "Curve.tendsto_shift_iff",
            "Curve.goesHome_shift_iff")
    def test_paths_and_shifts(self):
        rnd = random.Random(3101)
        lam = self.lamc / 2
        for _ in range(5):
            x = (rnd.random(), rnd.random(), rnd.random())
            a = simulate(self.P, x, lam, 3.0).final
            b = simulate(self.P, x, lam, 3.0).final
            self.assertEqual(a, b)
            mid = simulate(self.P, x, lam, 1.0).final
            c = simulate(self.P, mid, lam, 2.0).final
            self.assertLess(max(abs(u - v) for u, v in zip(a, c)), 1e-6)
            self.assertEqual(comes_home(self.P, x, lam), comes_home(self.P, mid, lam))

    @proves("Curve.goes_home_le_at", "Curve.order_paths")
    def test_order(self):
        rnd = random.Random(3102)
        lam = self.lamc / 2
        for _ in range(25):
            x = (rnd.random(), rnd.random(), rnd.random())
            y = (rnd.uniform(x[0], 1), rnd.uniform(0, x[1]), rnd.uniform(x[2], 1))
            for T in (0.5, 2.0):
                a = simulate(self.P, x, lam, T).final
                b = simulate(self.P, y, lam, T).final
                self.assertLessEqual(a[0], b[0] + 1e-9)
                self.assertLessEqual(b[1], a[1] + 1e-9)
                self.assertLessEqual(a[2], b[2] + 1e-9)
            if comes_home(self.P, x, lam):
                self.assertTrue(comes_home(self.P, y, lam))

    @proves("Curve.home_of_under")
    def test_under_comes_home(self):
        rnd = random.Random(3103)
        n = 0
        for _ in range(60):
            lam = rnd.uniform(0.05, 1) * self.lamc
            x = (rnd.uniform(0.05, 1), rnd.uniform(0, 0.5), rnd.random())
            tr = simulate(self.P, x, lam, 300.0)
            if all(s[1] <= s[0] for s in tr.states):
                n += 1
                self.assertTrue(comes_home(self.P, x, lam), (x, lam))
        self.assertGreater(n, 5)

    @proves("Curve.strict_after", "Curve.near_at")
    def test_strict_apart(self):
        lam = self.lamc / 2
        for e, a in ((0.9, 0.3), (0.95, 0.6), (0.6, 0.1)):
            c = 0.01
            low = simulate(self.P, (c, e, a), lam, 5.0)
            self.assertTrue(any(s[1] > s[0] for s in low.states))
            x = low.final
            y = simulate(self.P, (c + 0.005, e, a), lam, 5.0).final
            self.assertLess(x[0], y[0])
            self.assertLess(y[1], x[1])
            self.assertLess(x[2], y[2])

    @proves("Curve.thr_upper", "Curve.thr_lower", "Curve.thr_continuous")
    def test_no_jumps(self):
        # along a line of outside words the jumps between neighbours shrink with the step
        lam = self.lamc / 2
        a = 0.3
        def max_jump(n):
            es = [0.5 + 0.4 * k / n for k in range(n + 1)]
            th = [home_threshold(self.P, lam, e, a, iters=13) for e in es]
            return max(abs(u - v) for u, v in zip(th, th[1:]))
        j3, j9 = max_jump(3), max_jump(9)
        self.assertLess(j9, j3 / 2)

    @proves("Curve.curve_paths", "Curve.threshold_surface")
    def test_on_curve_stays(self):
        lam = self.lamc / 2
        for e, a in ((0.9, 0.3), (0.95, 0.6)):
            c = home_threshold(self.P, lam, e, a, iters=24)
            C, E, A = simulate(self.P, (c, e, a), lam, 1.0).final
            self.assertLess(abs(C - home_threshold(self.P, lam, E, A, iters=20)), 5e-3)

    @proves("Curve.thr_face")
    def test_face_zero(self):
        for f in (0.04, 0.5, 0.9):
            for a in (0.0, 0.5, 1.0):
                self.assertLess(home_threshold(self.P, f * self.lamc, 0.0, a, iters=14), 1e-3)


class Split(unittest.TestCase):
    """lean/Split.lean: the let-go surface lg below the threshold curve. Against letgo_rest,
    lets_go, letgo_threshold, home_threshold, simulate and rhs."""

    P = DEFAULTS
    lamc = lambda_c(DEFAULTS)

    @proves("Split.letgo_iff_path", "Split.goesV_shift_iff", "Split.not_both")
    def test_letgo_paths(self):
        rnd = random.Random(3201)
        lam = self.lamc / 2
        for _ in range(15):
            x = (rnd.random(), rnd.random(), rnd.random())
            mid = simulate(self.P, x, lam, 1.0).final
            self.assertEqual(lets_go(self.P, x, lam), lets_go(self.P, mid, lam))
            self.assertFalse(lets_go(self.P, x, lam) and comes_home(self.P, x, lam))

    @proves("Split.lim_mono", "Split.lim_anti", "Split.deriv_pos_false", "Split.deriv_lim_zero")
    def test_limits(self):
        f = lambda t: 1 - math.exp(-t) / (1 + t)
        df = lambda t: math.exp(-t) * (2 + t) / (1 + t) ** 2
        ts = [k * 0.5 for k in range(200)]
        self.assertTrue(all(f(u) <= f(v) for u, v in zip(ts, ts[1:])))
        self.assertLess(abs(f(ts[-1]) - 1), 1e-9)
        self.assertLess(abs(df(ts[-1])), 1e-9)

    @proves("Split.limit_rest", "Split.face_rest_eq", "Split.v_path")
    def test_rests(self):
        for f in (0.04, 0.5, 0.9):
            lam = f * self.lamc
            V = letgo_rest(self.P, lam)
            self.assertIsNotNone(V)
            self.assertLess(max(abs(x) for x in rhs(self.P, V, lam)), 1e-9)
            end = simulate(self.P, (0.0, 1.0, 0.0), lam, 3000.0).final
            self.assertLess(max(abs(x) for x in rhs(self.P, end, lam)), 1e-8)

    @proves("Split.bottom_climbs", "Split.bottom_goesV")
    def test_bottom(self):
        for f in (0.04, 0.5, 0.9):
            lam = f * self.lamc
            tr = simulate(self.P, (0.0, 1.0, 0.0), lam, 3000.0)
            for s, t in zip(tr.states, tr.states[1:]):
                self.assertLessEqual(t[1], s[1] + 1e-9)
                self.assertGreaterEqual(t[2], s[2] - 1e-9)
            self.assertTrue(lets_go(self.P, (0.0, 1.0, 0.0), lam))

    @proves("Split.down_push_C", "Split.down_push_E", "Split.down_push_A", "Split.down_state_kept",
            "Split.top_goesV")
    def test_down_state(self):
        p = self.P
        for f in (0.04, 0.5, 0.9):
            lam = f * self.lamc
            _, v, _ = letgo_rest(p, lam)
            mu = p.gamma * v - p.alpha * (1 - v)
            k = min((2 * v - 1) / 4, mu / (2 * (p.alpha + p.gamma + 1)))
            P_ = ((2 * v - 1) * k / 2, v - 2 * (1 - v) * k, 1 - v + k)
            dC, dE, dA = rhs(p, P_, lam)
            self.assertLessEqual(dC, 0)
            self.assertGreaterEqual(dE, 0)
            self.assertLessEqual(dA, 0)
            tr = simulate(p, P_, lam, 3000.0)
            for s in tr.states:
                self.assertLessEqual(s[0], P_[0] + 1e-9)
                self.assertGreaterEqual(s[1], P_[1] - 1e-9)
                self.assertLessEqual(s[2], P_[2] + 1e-9)
            self.assertTrue(lets_go(p, P_, lam))

    @proves("Split.letgo_le_at", "Split.letgo_down", "Split.letgo_open")
    def test_down_and_open(self):
        rnd = random.Random(3202)
        for f in (0.04, 0.5):
            lam = f * self.lamc
            n = 0
            for _ in range(20):
                x = (rnd.uniform(0, 0.2), rnd.uniform(0.3, 1), rnd.random())
                if not lets_go(self.P, x, lam):
                    continue
                n += 1
                y = (rnd.uniform(0, x[0]), rnd.uniform(x[1], 1), rnd.uniform(0, x[2]))
                self.assertTrue(lets_go(self.P, y, lam), (x, y))
                z = tuple(min(1.0, max(0.0, u + rnd.uniform(-1e-4, 1e-4))) for u in x)
                if x[0] < letgo_threshold(self.P, lam, x[1], x[2], iters=11) - 1e-3:
                    self.assertTrue(lets_go(self.P, z, lam), (x, z))
            self.assertGreater(n, 3)

    @proves("Split.lg_set_bdd", "Split.lg_mem", "Split.letgo_of_lt", "Split.le_lg_of_letgo",
            "Split.letgo_iff")
    def test_letgo_iff(self):
        for f in (0.04, 0.5):
            lam = f * self.lamc
            for e, a in ((0.9, 0.5), (0.5, 0.2)):
                lg = letgo_threshold(self.P, lam, e, a, iters=20)
                self.assertTrue(0 < lg < 1)
                for c in (0.0, lg / 2, lg * 0.97):
                    self.assertTrue(lets_go(self.P, (c, e, a), lam))
                for c in (lg * 1.03 + 1e-4, (lg + 1) / 2, 1.0):
                    self.assertFalse(lets_go(self.P, (c, e, a), lam))

    @proves("Split.lg_mono_e", "Split.lg_anti_a", "Split.lg_le_thr")
    def test_lg_monotone(self):
        for f in (0.04, 0.5):
            lam = f * self.lamc
            grid = [[letgo_threshold(self.P, lam, e, a, iters=12) for a in (0.1, 0.8)]
                    for e in (0.5, 0.95)]
            for row in grid:
                for v, w in zip(row, row[1:]):
                    self.assertLessEqual(w, v + 1e-3)
            for r1, r2 in zip(grid, grid[1:]):
                for v, w in zip(r1, r2):
                    self.assertLessEqual(v, w + 1e-3)
            for (e, a) in ((0.5, 0.1), (0.95, 0.8)):
                self.assertLessEqual(letgo_threshold(self.P, lam, e, a, iters=14),
                                     home_threshold(self.P, lam, e, a, iters=14) + 1e-3)

    @proves("Split.lg_lower", "Split.lg_upper", "Split.lg_continuous")
    def test_lg_no_jumps(self):
        lam = 0.04 * self.lamc
        a = 0.5
        def max_jump(n):
            es = [0.5 + 0.4 * k / n for k in range(n + 1)]
            lg = [letgo_threshold(self.P, lam, e, a, iters=13) for e in es]
            return max(abs(u - v) for u, v in zip(lg, lg[1:]))
        j3, j9 = max_jump(3), max_jump(9)
        self.assertLess(j9, j3 / 2)

    @proves("Split.three_bands")
    def test_three_bands(self):
        lam = 0.04 * self.lamc
        e, a = 0.7, 0.9
        lg = letgo_threshold(self.P, lam, e, a, iters=16)
        th = home_threshold(self.P, lam, e, a, iters=16)
        self.assertLess(lg + 0.05, th)
        self.assertTrue(lets_go(self.P, (lg / 2, e, a), lam))
        mid = (lg + th) / 2
        self.assertFalse(lets_go(self.P, (mid, e, a), lam))
        self.assertFalse(comes_home(self.P, (mid, e, a), lam))
        self.assertEqual(classify(simulate(self.P, (mid, e, a), lam, 3000.0).final), "eclipse")
        self.assertTrue(comes_home(self.P, ((th + 1) / 2, e, a), lam))

    @proves("Split.band_thick_app")
    def test_band_app(self):
        lam = 0.04 / 27
        for e, a in ((0.965, 0.74), (0.97, 0.78), (0.979, 0.82)):
            self.assertLessEqual(letgo_threshold(self.P, lam, e, a, iters=14), 0.73)
            self.assertGreaterEqual(home_threshold(self.P, lam, e, a, iters=14), 0.77)

    @proves("Split.band_thick_any")
    def test_band_any(self):
        rnd = random.Random(3203)
        for p, lam, (C, E, A) in LastingAny._lasting_rests(LastingAny(), 2, 3204):
            a = 1 - E + C
            self.assertLess(letgo_threshold(p, lam, E, a, iters=14),
                            home_threshold(p, lam, E, a, iters=14))

    @proves("Split.v_exists")
    def test_v_exists(self):
        rnd = random.Random(3205)
        for _ in range(200):
            p = Params(rnd.uniform(0.2, 10), rnd.uniform(1, 40), rnd.uniform(0.2, 10), rnd.uniform(0.5, 12), 1.0)
            top = min(lambda_c(p), p.delta / (4 * p.beta))
            lam = rnd.uniform(0.01, 0.99) * top
            V = letgo_rest(p, lam)
            self.assertIsNotNone(V, (p, lam))
            v = V[1]
            self.assertLess(abs(p.delta * v * (1 - v) - p.beta * lam), 1e-9)


class NetPaths(unittest.TestCase):
    """lean/NetPaths.lean: every group start has one path, and nearby starts stay nearby.
    Against rhs_restored and simulate_restored."""

    P = DEFAULTS

    def group(self, rnd, k=None):
        k = k or rnd.randint(1, 4)
        m = [[(rnd.uniform(0, 1) if i != j and rnd.random() < 0.6 else 0.0) for j in range(k)]
             for i in range(k)]
        st = [(rnd.random(), rnd.random(), rnd.random()) for _ in range(k)]
        return k, m, st

    def clamp(self, x):
        return min(1.0, max(0.0, x))

    def netF(self, p, ss, lam, m, kr):
        """The clamped field of NetPaths.netF, written out."""
        cl = [tuple(self.clamp(x) for x in s) for s in ss]
        out = []
        for i, (C, E, A) in enumerate(cl):
            dC, dE, dA = rhs(p, (C, E, A), lam)
            out.append((dC + kr * sum(m[i][j] * (cl[j][0] - C) for j in range(len(ss))), dE, dA))
        return out

    @proves("NetPaths.Ms_nonneg", "NetPaths.row_le", "NetPaths.rcl_abs_le", "NetPaths.fst_le_dist",
            "NetPaths.rcl_dist_le", "NetPaths.dist_fst_only", "NetPaths.norm_fst_only",
            "NetPaths.netF_norm_le", "NetPaths.netF_dist_le", "NetPaths.coord_le",
            "NetPaths.dist_lt_of_coords")
    def test_field_bounds(self):
        """The clamped group field is bounded by α + γ + βλ + δ + η + κᵣΣm and Lipschitz with
        3α + 2γ + βλ + 3δ + 3η + 2κᵣΣm, in the largest-coordinate distance."""
        rnd = random.Random(4101)
        for _ in range(300):
            p = Params(*(rnd.uniform(0.1, 10) for _ in range(5)))
            lam, kr = rnd.uniform(0, 2), rnd.uniform(0, 3)
            k, m, _ = self.group(rnd)
            Ms = sum(map(sum, m))
            self.assertGreaterEqual(Ms, 0)
            self.assertTrue(all(sum(row) <= Ms + 1e-12 for row in m))
            ss = [tuple(rnd.uniform(-0.5, 1.5) for _ in range(3)) for _ in range(k)]
            tt = [tuple(x + rnd.uniform(-0.2, 0.2) for x in s) for s in ss]
            F, G = self.netF(p, ss, lam, m, kr), self.netF(p, tt, lam, m, kr)
            d = max(abs(x - y) for s, t in zip(ss, tt) for x, y in zip(s, t))
            bound = p.alpha + p.gamma + p.beta * lam + p.delta + p.eta + kr * Ms
            K = 3 * p.alpha + 2 * p.gamma + p.beta * lam + 3 * p.delta + 3 * p.eta + 2 * kr * Ms
            self.assertLessEqual(max(abs(x) for f in F for x in f), bound + 1e-9)
            self.assertLessEqual(max(abs(x - y) for f, g in zip(F, G) for x, y in zip(f, g)),
                                 K * d + 1e-9)

    @proves("NetPaths.global_path", "NetPaths.exoC_eq", "NetPaths.exoE_eq", "NetPaths.exoA_eq",
            "NetPaths.net_path_exists", "NetPaths.net_cube", "NetPaths.net_deriv",
            "NetPaths.net_shift")
    def test_paths_exist(self):
        """From any group start in the cube the path runs for all time and stays in the cube;
        a path moved on in time is the path from where it was."""
        rnd = random.Random(4102)
        for _ in range(20):
            k, m, st = self.group(rnd)
            lam = rnd.uniform(0, 0.02)
            trs = simulate_restored(self.P, st, lam, 60.0, m, 1.0)
            for tr in trs:
                for s in tr.states:
                    self.assertTrue(all(-1e-9 <= x <= 1 + 1e-9 for x in s))
            mid = [tr.states[len(tr.states) // 2] for tr in trs]
            t_mid = trs[0].t[len(trs[0].t) // 2]
            later = simulate_restored(self.P, mid, lam, 60.0 - t_mid, m, 1.0)
            for a, b in zip(trs, later):
                self.assertLess(max(abs(x - y) for x, y in zip(a.final, b.final)), 1e-5)

    @proves("NetPaths.net_paths_close", "NetPaths.net_unique")
    def test_close(self):
        """Two group paths stay within their starting distance times e^(netK t)."""
        rnd = random.Random(4103)
        p = self.P
        for _ in range(15):
            k, m, st = self.group(rnd)
            lam, kr = rnd.uniform(0, 0.02), 1.0
            st2 = [tuple(min(1, max(0, x + rnd.uniform(-1e-3, 1e-3))) for x in s) for s in st]
            d0 = max(abs(x - y) for s, t in zip(st, st2) for x, y in zip(s, t))
            K = 3 * p.alpha + 2 * p.gamma + p.beta * lam + 3 * p.delta + 3 * p.eta + 2 * kr * sum(map(sum, m))
            T = 0.5
            a = simulate_restored(p, st, lam, T, m, kr)
            b = simulate_restored(p, st2, lam, T, m, kr)
            dT = max(abs(x - y) for u, w in zip(a, b) for x, y in zip(u.final, w.final))
            self.assertLessEqual(dT, d0 * math.exp(K * T) + 1e-8)
            c = simulate_restored(p, st, lam, T, m, kr)
            self.assertEqual([u.final for u in a], [u.final for u in c])


class NetCurve(unittest.TestCase):
    """lean/NetCurve.lean: the group threshold thrN and let-go surface lgN. Against
    group_comes_home, group_lets_go, group_home_threshold, group_letgo_threshold."""

    P = DEFAULTS
    lamc = lambda_c(DEFAULTS)

    def group(self, rnd, k=2):
        m = [[(rnd.uniform(0.2, 1.5) if i != j else 0.0) for j in range(k)] for i in range(k)]
        if rnd.random() < 0.5:
            m[0][k - 1] = 0.0  # one-way shares too
        E = [rnd.uniform(0.3, 1) for _ in range(k)]
        A = [rnd.uniform(0, 0.5) for _ in range(k)]
        return m, E, A

    @proves("NetCurve.n_path_of", "NetCurve.n_stays", "NetCurve.n_order", "NetCurve.n_diag",
            "NetCurve.n_cube_alike", "NetCurve.cube_bottom", "NetCurve.n_shift", "NetCurve.n_close_at")
    def test_order(self):
        """Group paths from ordered starts stay ordered, cell by cell; one self copied to every
        cell is a group path."""
        rnd = random.Random(4201)
        lam = self.lamc / 2
        for _ in range(10):
            m, E, A = self.group(rnd, 3)
            lo = [(rnd.uniform(0, 0.5), e, a) for e, a in zip(E, A)]
            hi = [(c + rnd.uniform(0, 0.3), e - rnd.uniform(0, e), min(1, a + rnd.uniform(0, 0.3)))
                  for c, e, a in lo]
            a_ = simulate_restored(self.P, lo, lam, 50.0, m, 1.0)
            b_ = simulate_restored(self.P, hi, lam, 50.0, m, 1.0)
            for u, w in zip(a_, b_):
                self.assertLessEqual(u.final[0], w.final[0] + 1e-7)
                self.assertGreaterEqual(u.final[1], w.final[1] - 1e-7)
                self.assertLessEqual(u.final[2], w.final[2] + 1e-7)
            one = simulate(self.P, lo[0], lam, 50.0).final
            alike = simulate_restored(self.P, [lo[0]] * 3, lam, 50.0, m, 1.0)
            for tr in alike:
                self.assertLess(max(abs(x - y) for x, y in zip(tr.final, one)), 1e-6)

    @proves("NetCurve.home_squeeze", "NetCurve.V_squeeze", "NetCurve.n_home_of_single",
            "NetCurve.n_home_single_of", "NetCurve.n_letgo_of_single", "NetCurve.n_letgo_single_of",
            "NetCurve.n_home_up", "NetCurve.n_letgo_down", "NetCurve.n_not_both",
            "NetCurve.n_home_of_thr", "NetCurve.n_not_home_of_thr", "NetCurve.n_letgo_of_lg",
            "NetCurve.n_not_letgo_of_lg")
    def test_squeezed(self):
        """A group whose every cell is above one self that comes home comes home; below one
        that lets go, it lets go; a group cannot do both."""
        rnd = random.Random(4202)
        lam = self.lamc / 2
        for _ in range(6):
            m, E, A = self.group(rnd)
            e0, a0 = max(E), min(A)
            t = home_threshold(self.P, lam, e0, a0, iters=10)
            if t < 0.9:
                st = [(rnd.uniform(t + 0.05, 1), e, a) for e, a in zip(E, A)]
                self.assertTrue(group_comes_home(self.P, st, lam, m, 1.0))
            e1, a1 = min(E), max(A)
            l = letgo_threshold(self.P, lam, e1, a1, iters=10)
            if l > 0.1:
                st = [(rnd.uniform(0, l - 0.05), e, a) for e, a in zip(E, A)]
                self.assertTrue(group_lets_go(self.P, st, lam, m, 1.0))
                self.assertFalse(group_comes_home(self.P, st, lam, m, 1.0))

    @proves("NetCurve.asis_home", "NetCurve.v_letgo", "NetCurve.n_home_open", "NetCurve.n_letgo_open")
    def test_open(self):
        """Asis and the let-go rest are their own endings, and small nudges of a group start
        keep its ending."""
        rnd = random.Random(4203)
        lam = self.lamc / 2
        V = letgo_rest(self.P, lam)
        self.assertTrue(group_comes_home(self.P, [ASIS, ASIS], lam, [[0, 1], [1, 0]], 1.0))
        self.assertTrue(group_lets_go(self.P, [V, V], lam, [[0, 1], [1, 0]], 1.0))
        for _ in range(4):
            m, E, A = self.group(rnd)
            st = [(rnd.random(), e, a) for e, a in zip(E, A)]
            home = group_comes_home(self.P, st, lam, m, 1.0)
            lets = group_lets_go(self.P, st, lam, m, 1.0)
            nudged = [tuple(min(1.0, max(0.0, x + rnd.uniform(-1e-5, 1e-5))) for x in s) for s in st]
            if home:
                self.assertTrue(group_comes_home(self.P, nudged, lam, m, 1.0))
            if lets:
                self.assertTrue(group_lets_go(self.P, nudged, lam, m, 1.0))

    @proves("NetCurve.thrN_set_bdd", "NetCurve.thrN_mem", "NetCurve.n_cube_of", "NetCurve.n_home_above",
            "NetCurve.n_not_home_below", "NetCurve.n_not_home_zero", "NetCurve.n_home_iff",
            "NetCurve.thrN_le", "NetCurve.le_thrN", "NetCurve.thrN_alike", "NetCurve.thrN_mono",
            "NetCurve.thrN_upper")
    def test_threshold(self):
        """The group threshold is in [0, 1], between one self's at the group's extremes, equal
        to one self's for an alike group, and rises with outside words."""
        rnd = random.Random(4204)
        lam = self.lamc / 2
        for _ in range(3):
            m, E, A = self.group(rnd)
            g = group_home_threshold(self.P, lam, E, A, m, 1.0, iters=12)
            lo = home_threshold(self.P, lam, min(E), max(A), iters=12)
            hi = home_threshold(self.P, lam, max(E), min(A), iters=12)
            self.assertTrue(0 <= g <= 1)
            self.assertLessEqual(lo, g + 1e-3)
            self.assertLessEqual(g, hi + 1e-3)
            g2 = group_home_threshold(self.P, lam, [min(1, e + 0.05) for e in E], A, m, 1.0, iters=12)
            self.assertLessEqual(g, g2 + 1e-3)
            self.assertFalse(group_comes_home(self.P, [(0.0, e, a) for e, a in zip(E, A)], lam, m, 1.0))
        e, a = 0.8, 0.1
        self.assertAlmostEqual(group_home_threshold(self.P, lam, [e, e], [a, a], [[0, 1], [0.5, 0]], 1.0,
                                                    iters=12),
                               home_threshold(self.P, lam, e, a, iters=12), delta=1e-3)

    @proves("NetCurve.thrN_zero_above", "NetCurve.thrN_zero_at_lc", "NetCurve.group_threshold_curve")
    def test_curve(self):
        """Above λc the group threshold is 0; below it is not, for some group start."""
        rnd = random.Random(4205)
        m, E, A = self.group(rnd)
        self.assertEqual(group_home_threshold(self.P, 1.2 * self.lamc, E, A, m, 1.0, iters=8), 2 ** -8)
        self.assertGreater(group_home_threshold(self.P, self.lamc / 2, [1.0, 1.0], [0.0, 0.0], m, 1.0,
                                                iters=8), 0.1)

    @proves("NetCurve.lgN_set_bdd", "NetCurve.lgN_mem", "NetCurve.n_letgo_of_lt",
            "NetCurve.le_lgN_of_letgo", "NetCurve.n_letgo_iff", "NetCurve.lg_le_lgN", "NetCurve.lgN_le_lg",
            "NetCurve.lgN_alike", "NetCurve.lgN_mono", "NetCurve.lgN_le_thrN", "NetCurve.three_bandsN")
    def test_letgo_surface(self):
        """The group let-go surface is between one self's at the group's extremes and never
        above the group threshold."""
        rnd = random.Random(4206)
        lam = self.lamc / 2
        for _ in range(2):
            m, E, A = self.group(rnd)
            l = group_letgo_threshold(self.P, lam, E, A, m, 1.0, iters=12)
            g = group_home_threshold(self.P, lam, E, A, m, 1.0, iters=12)
            lo = letgo_threshold(self.P, lam, min(E), max(A), iters=12)
            hi = letgo_threshold(self.P, lam, max(E), min(A), iters=12)
            self.assertTrue(0 <= l <= 1)
            self.assertLessEqual(lo, l + 1e-3)
            self.assertLessEqual(l, hi + 1e-3)
            self.assertLessEqual(l, g + 1e-3)


class NetLasting(unittest.TestCase):
    """lean/NetLasting.lean: lasting Eclipse for groups. Against group_lasting,
    simulate_restored, eclipse_equilibria and lasting_window."""

    P = DEFAULTS

    @proves("NetLasting.fin_min_max", "NetLasting.n_lasting_attracts", "NetLasting.group_window",
            "NetLasting.group_third_ending_any")
    def test_attracts(self):
        """Groups whose cells all start near a lasting resting Eclipse settle there, every cell,
        whatever the shares; at app constants such a rest exists only inside the window."""
        rnd = random.Random(4301)
        lo, hi = lasting_window(self.P)
        for f in (0.3, 0.6, 0.9):
            lam = lo + f * (hi - lo)
            rests = [r for r in eclipse_equilibria(self.P, lam)
                     if all(z.real < 0 for z in eigenvalues3(jacobian(self.P, r, lam)))]
            self.assertEqual(len(rests), 1)
            rest = rests[0]
            for _ in range(2):
                k = rnd.randint(1, 3)
                m = [[rnd.uniform(0, 2) if i != j else 0.0 for j in range(k)] for i in range(k)]
                st = [tuple(min(1, max(0, x + rnd.uniform(-0.005, 0.005))) for x in rest) for _ in range(k)]
                end = group_lasting(self.P, lam, st, m, rnd.uniform(0, 2))
                self.assertIsNotNone(end)
                self.assertLess(max(abs(x - y) for x, y in zip(end, rest)), 1e-6)
                self.assertTrue(0 < end[0] < end[1])

    @proves("NetLasting.group_third_ending")
    def test_box(self):
        """At app constants and 3/80 < 27λ < 11/250, a group starting in the box keeps every
        self between 0.73 and 0.77 and every outside word above 0.96."""
        rnd = random.Random(4302)
        for lam27 in (0.038, 0.041, 0.0435):
            lam = lam27 / 27
            k = 3
            m = [[rnd.uniform(0, 2) if i != j else 0.0 for j in range(k)] for i in range(k)]
            st = [(rnd.uniform(0.731, 0.769), rnd.uniform(4339 / 4500, 4411 / 4500),
                   rnd.uniform(1319 / 1800, 1481 / 1800)) for _ in range(k)]
            for tr in simulate_restored(self.P, st, lam, 500.0, m, 1.0):
                for C, E, A in tr.states:
                    self.assertTrue(0.73 < C < 0.77 and E > 0.96)

    @proves("NetLasting.group_band_app", "NetLasting.group_band_any")
    def test_band(self):
        """In the box the group let-go surface is at most 0.73 and the group threshold at least
        0.77."""
        lam = 0.041 / 27
        E, A = [0.97, 0.975], [0.75, 0.78]
        m = [[0, 1], [0.4, 0]]
        self.assertGreaterEqual(group_home_threshold(self.P, lam, E, A, m, 1.0, iters=10), 0.77)
        self.assertLessEqual(group_letgo_threshold(self.P, lam, E, A, m, 1.0, iters=10), 0.73)


class NetSmooth(unittest.TestCase):
    """lean/NetSmooth.lean: no jumps in the group threshold or the group let-go surface,
    however the respectives start. Against simulate_restored, group_home_threshold and
    group_letgo_threshold."""

    P = DEFAULTS
    lamc = lambda_c(DEFAULTS)

    @staticmethod
    def corner(p: Params, lam: float) -> tuple[float, float]:
        """The corner NetSmooth.lgN_upper uses: eps2 = min(beta lam / (2 (delta + 1)), 1/2)."""
        e2 = min(p.beta * lam / (2 * (p.delta + 1)), 0.5)
        return e2 / 2, e2

    @proves("NetSmooth.pos_below_all")
    def test_pos_below_all(self):
        """1 / (1 + sum 1/f_i) is above 0 and below every f_i."""
        rnd = random.Random(4401)
        for _ in range(200):
            f = [rnd.uniform(1e-6, 10) for _ in range(rnd.randint(0, 6))]
            mu = 1 / (1 + sum(1 / x for x in f))
            self.assertGreater(mu, 0)
            for x in f:
                self.assertLessEqual(mu, x)

    @proves("NetSmooth.n_home_of_path", "NetSmooth.n_letgo_of_path")
    def test_one_path(self):
        """One start, one path: two runs from the same group start end at the same place."""
        rnd = random.Random(4402)
        lam = self.lamc / 2
        for _ in range(3):
            m = [[0.0, rnd.uniform(0, 2)], [rnd.uniform(0, 2), 0.0]]
            st = [(rnd.random(), rnd.random(), rnd.random()) for _ in range(2)]
            a_ = simulate_restored(self.P, st, lam, 300.0, m, 1.0)
            b_ = simulate_restored(self.P, st, lam, 300.0, m, 1.0)
            for u, w in zip(a_, b_):
                self.assertEqual(u.final, w.final)

    @proves("NetSmooth.n_C_gap", "NetSmooth.n_strict_after", "NetSmooth.n_split",
            "NetSmooth.n_ahead")
    def test_apart(self):
        """With strictly more self in every respective, the upper path keeps strictly more self;
        a respective whose outside word passes its self on the lower path comes strictly apart;
        one whose never does moves on its own, so a little later the upper path is ahead."""
        rnd = random.Random(4403)
        lam = self.lamc / 2
        for _ in range(4):
            m = [[0.0, rnd.uniform(0.2, 2)], [rnd.uniform(0, 2), 0.0]]
            # respective 0 never passes its self (small outside word), respective 1 does
            E = [rnd.uniform(0.01, 0.05), rnd.uniform(0.8, 1)]
            A = [rnd.uniform(0.5, 0.9), rnd.uniform(0, 0.3)]
            c, d = 0.3, 0.35
            # both groups in one run (no shares between them), so the times are shared
            m4 = [[0.0, m[0][1], 0.0, 0.0], [m[1][0], 0.0, 0.0, 0.0],
                  [0.0, 0.0, 0.0, m[0][1]], [0.0, 0.0, m[1][0], 0.0]]
            both = simulate_restored(self.P, [(c, e, a) for e, a in zip(E, A)] +
                                     [(d, e, a) for e, a in zip(E, A)], lam, 60.0, m4, 1.0)
            lo, hi = both[:2], both[2:]
            for k in range(2):
                for (C, Ee, Aa), (C2, E2, A2) in zip(lo[k].states, hi[k].states):
                    self.assertLessEqual(C, C2 + 1e-8)
                    if C2 < 1 - 1e-6:
                        self.assertLess(C, C2)
            safe = all(Ee <= C + 1e-12 for C, Ee, _ in lo[0].states)
            self.assertTrue(safe)
            self.assertTrue(any(Ee > C for C, Ee, _ in lo[1].states))
            ts = lo[0].t
            jm = next(j for j, t in enumerate(ts) if t >= 8)
            # respective 1: strictly apart from some time on
            self.assertLess(hi[1].states[jm][1], lo[1].states[jm][1])
            self.assertLess(lo[1].states[jm][2], hi[1].states[jm][2])
            # respective 0 moves on its own: wholeness rises, outside word falls late on
            As = [s_[2] for s_ in lo[0].states]
            self.assertTrue(all(x <= y + 1e-12 for x, y in zip(As, As[1:])))
            self.assertLess(lo[0].states[jm + 1][1], lo[0].states[jm][1])
            self.assertLess(lo[0].states[jm][2], lo[0].states[jm + 1][2])
            # ahead: the upper path a step later beats the lower one now, in every number
            for k in range(2):
                C, Ee, Aa = lo[k].states[jm]
                C2, E2, A2 = hi[k].states[jm + 1]
                self.assertLess(C, C2)
                self.assertTrue(E2 < Ee or E2 == 0)
                self.assertTrue(Aa < A2 or A2 == 1)

    @proves("NetSmooth.safe_A_up", "NetSmooth.safe_A_one", "NetSmooth.E_zero_stays",
            "NetSmooth.E_pos_stays", "NetSmooth.safe_E_down", "NetSmooth.safe_corner")
    def test_moves_on_its_own(self):
        """A self never below its outside word: wholeness returns at rate η (stays 1 if it
        starts whole), an outside word at 0 stays 0, one above 0 stays above 0 and falls from
        some time on, and the respective ends near (E, A) = (0, 1)."""
        lam = self.lamc / 2
        for e, a in ((0.05, 0.3), (0.0, 0.5), (0.1, 1.0)):
            tr = simulate(self.P, (0.9, e, a), lam, 40.0)
            for t, (C, Ee, Aa) in zip(tr.t, tr.states):
                self.assertLessEqual(Ee, C + 1e-12)
                self.assertAlmostEqual(Aa, 1 - (1 - a) * math.exp(-self.P.eta * t), delta=1e-6)
                if e == 0:
                    self.assertEqual(Ee, 0.0)
                else:
                    self.assertGreater(Ee, 0.0)
            late = [s[1] for t, s in zip(tr.t, tr.states) if t > 5]
            self.assertTrue(all(y <= x + 1e-15 for x, y in zip(late, late[1:])))
            self.assertLess(tr.final[1], 1e-3)
            self.assertGreater(tr.final[2], 1 - 1e-3)

    @proves("NetSmooth.corner_kept")
    def test_corner(self):
        """An outside word below ε₁ next to wholeness above 1 − ε₂ stays so, even in a
        respective whose self is dragged to 0 by the others."""
        rnd = random.Random(4405)
        for lam in (self.lamc / 2, self.lamc / 10):
            e1, e2 = self.corner(self.P, lam)
            for _ in range(4):
                m = [[0.0, rnd.uniform(1, 20)], [0.0, 0.0]]
                st = [(rnd.uniform(0, 0.2), rnd.uniform(0, e1 * 0.99), rnd.uniform(1 - e2 * 0.99, 1)),
                      (0.0, 1.0, 0.0)]
                tr = simulate_restored(self.P, st, lam, 200.0, m, 1.0)[0]
                for C, Ee, Aa in tr.states:
                    self.assertLess(Ee, e1)
                    self.assertGreater(Aa, 1 - e2)

    @proves("NetSmooth.thrN_lower", "NetSmooth.thrN_continuous")
    def test_threshold_no_jumps(self):
        """Small changes in where the respectives start move the group threshold only a little,
        also when one respective never has more outside word than self."""
        lam = self.lamc / 2
        m = [[0.0, 2.0], [0.5, 0.0]]
        base = group_home_threshold(self.P, lam, [0.02, 0.9], [0.6, 0.1], m, 1.0, iters=14)
        for de, da in ((0.002, 0.0), (-0.002, 0.0), (0.0, 0.002), (0.0, -0.002)):
            near = group_home_threshold(self.P, lam, [0.02 + de, 0.9 + de], [0.6 + da, 0.1 + da], m, 1.0,
                                        iters=14)
            self.assertLess(abs(near - base), 0.01)

    @proves("NetSmooth.lgN_lower", "NetSmooth.lgN_upper", "NetSmooth.lgN_continuous")
    def test_letgo_no_jumps(self):
        """Small changes in where the respectives start move the group let-go surface only a
        little."""
        lam = self.lamc / 2
        m = [[0.0, 3.0], [0.0, 0.0]]
        base = group_letgo_threshold(self.P, lam, [0.3, 1.0], [0.0, 0.0], m, 1.0, iters=14)
        self.assertGreater(base, 0.1)
        for de, da in ((0.002, 0.0), (-0.002, 0.0), (0.0, 0.002)):
            near = group_letgo_threshold(self.P, lam, [0.3 + de, min(1.0, 1.0 + de)], [da, da], m, 1.0,
                                         iters=14)
            self.assertLess(abs(near - base), 0.01)

    @proves("NetSmooth.lgN_face")
    def test_face(self):
        """A respective with no outside word at all keeps none, so the group never lets go."""
        lam = self.lamc / 2
        m = [[0.0, 3.0], [0.0, 0.0]]
        self.assertEqual(group_letgo_threshold(self.P, lam, [0.0, 1.0], [0.0, 0.0], m, 1.0, iters=10), 0.0)
        for c in (0.0, 0.2, 0.6):
            tr = simulate_restored(self.P, [(c, 0.0, 0.0), (c, 1.0, 0.0)], lam, 200.0, m, 1.0)[0]
            self.assertTrue(all(s[1] == 0.0 for s in tr.states))


class Kicks(unittest.TestCase):
    """Kicks.lean: Proposition 3 (c), the relapse kicks for (1, 1, 3, 4, 1). The fraction runs of
    Algorithm 1 in paper.py (exact_kick_run) are the ones Lean's kernel checks, step for step."""

    P = Params(1.0, 1.0, 3.0, 4.0, 1.0)
    PQ = (1, 1, 3, 4, 1)

    @proves("Kicks.grid_pos", "Kicks.dn_le", "Kicks.le_up")
    def test_rounding(self):
        self.assertGreater(KICK_GRID, 0)
        rnd = random.Random(3101)
        for _ in range(2000):
            q = Fraction(rnd.randint(-10 ** 9, 10 ** 9), rnd.randint(1, 10 ** 9))
            self.assertLessEqual(kick_dn(q), q)
            self.assertLessEqual(q, kick_up(q))
            self.assertLess(q - kick_dn(q), 1 / KICK_GRID)
            self.assertLess(kick_up(q) - q, 1 / KICK_GRID)

    @proves("Kicks.fl_cast", "Kicks.fE_cast", "Kicks.fA_cast", "Kicks.dl_cast", "Kicks.dE_cast",
            "Kicks.dA_cast", "Kicks.loQ_below", "Kicks.hiQ_above")
    def test_fraction_steps_enclose(self):
        """The fraction rates and remainders equal Algorithm 1's (make_stepper with rho = 0), and
        the fraction lower (upper) step is below (above) Algorithm 1's step in the order."""
        rnd = random.Random(3102)
        for _ in range(400):
            lam, h = rnd.choice((0.05, 0.2, 0.5, 0.9)), 0.004
            s = (Fraction(rnd.uniform(0.01, 1)), Fraction(rnd.uniform(0, 1)), Fraction(rnd.uniform(0, 1)))
            field, rem = make_stepper(self.P, lam, h, 0.0)
            y = (math.log(float(s[0])), float(s[1]), float(s[2]))
            f = field(y)
            fl, fE, fA, rl, rE, rA = kick_rates(self.PQ, Fraction(lam), Fraction(h), s)
            for a, b in zip((fl, fE, fA, rl, rE, rA), f + rem(f)):
                self.assertAlmostEqual(float(a), b, delta=1e-9)
            lo, hi = kick_lo_step(self.PQ, Fraction(lam), Fraction(h), s), kick_hi_step(self.PQ, Fraction(lam), Fraction(h), s)
            slo, shi = step_lo(y, f, rem(f), h), step_hi(y, f, rem(f), h)
            if lo is not None:
                self.assertLessEqual(math.log(float(lo[0])), slo[0] + 1e-9)
                self.assertGreaterEqual(float(lo[1]), slo[1] - 1e-12)
                self.assertLessEqual(float(lo[2]), slo[2] + 1e-12)
            if hi is not None:
                self.assertGreaterEqual(math.log(float(hi[0])), shi[0] - 1e-9)
                self.assertLessEqual(float(hi[1]), shi[1] + 1e-12)
                self.assertGreaterEqual(float(hi[2]), shi[2] - 1e-12)

    @proves("Kicks.okLo_pos", "Kicks.lo_run", "Kicks.okHi_pos", "Kicks.hi_run", "Kicks.home_of_lo",
            "Kicks.not_home_of_hi")
    def test_runs_enclose_the_path(self):
        """Along a run the lower point stays below the exact path and the upper one above it; a
        run's end is in R2 (V) and the exact path from it comes home (loses its self)."""
        lam, ek = Fraction(1, 5), Fraction(23, 50)
        h = float(KICK_STEP)
        for side, step, test in (("lo", kick_lo_step, kick_r2), ("hi", kick_hi_step, kick_v)):
            s = (Fraction(1), ek if side == "lo" else Fraction(12, 25), Fraction(1))
            start = tuple(float(x) for x in s)
            n = exact_kick_run(lam, s[1], side)
            for k in range(n + 1):
                self.assertGreater(s[0], 0)
                if k % 100 == 0 or k == n:
                    C, E, A = simulate(self.P, start, float(lam), k * h).final if k else start
                    if side == "lo":
                        self.assertLessEqual(float(s[0]), C + 1e-9)
                        self.assertGreaterEqual(float(s[1]), E - 1e-9)
                        self.assertLessEqual(float(s[2]), A + 1e-9)
                    else:
                        self.assertGreaterEqual(float(s[0]), C - 1e-9)
                        self.assertLessEqual(float(s[1]), E + 1e-9)
                        self.assertGreaterEqual(float(s[2]), A - 1e-9)
                if k < n:
                    s = step(self.PQ, lam, KICK_STEP, s)
            self.assertTrue(test(tuple(Fraction(x) for x in self.PQ), lam, s))
            self.assertEqual(comes_home(self.P, tuple(float(x) for x in s), float(lam)), side == "lo")

    @proves("Kicks.lc_is_one")
    def test_lc_is_one(self):
        self.assertEqual(lambda_c(self.P), 1.0)
        rnd = random.Random(3103)
        for lam in (0.3, 0.9, 0.99, 1.0, 1.2):
            found = any(in_no_return(self.P, (c, e, a), lam)
                        for c, e, a in ((rnd.uniform(0, 0.3), rnd.uniform(0.3, 1), rnd.random()) for _ in range(20000)))
            self.assertEqual(found, lam < 1, lam)

    @proves("Kicks.run_005_lo", "Kicks.run_005_hi", "Kicks.run_02_lo", "Kicks.run_02_hi",
            "Kicks.run_05_lo", "Kicks.run_05_hi", "Kicks.run_09_lo")
    def test_runs(self):
        """The runs Lean's kernel checks reach R2 (or V) at exactly these steps."""
        for lam, lo, n_lo, hi, n_hi in KICK_RUNS:
            self.assertEqual(exact_kick_run(lam, lo, "lo"), n_lo)
            if hi is not None:
                self.assertEqual(exact_kick_run(lam, hi, "hi"), n_hi)

    @proves("Kicks.kick_home", "Kicks.kick_relapse", "Kicks.kicks_005", "Kicks.kicks_02",
            "Kicks.kicks_05", "Kicks.kicks_09")
    def test_kicks(self):
        """The exact paths agree: kicks up to the returning kick come home, kicks from the relapsing
        kick on do not, and the engine's smallest relapse kick lies between the two."""
        for lam, lo, _, hi, _ in KICK_RUNS:
            for e in (0.0, 0.1, float(lo) / 2, float(lo)):
                self.assertTrue(comes_home(self.P, (1.0, e, 1.0), float(lam)), (lam, e))
            if hi is None:
                self.assertTrue(comes_home(self.P, (1.0, 1.0, 1.0), float(lam)))
                self.assertIsNone(smallest_relapse_kick(self.P, float(lam)))
                continue
            for e in (float(hi), (float(hi) + 1) / 2, 1.0):
                self.assertFalse(comes_home(self.P, (1.0, e, 1.0), float(lam)), (lam, e))
            k = smallest_relapse_kick(self.P, float(lam))
            self.assertTrue(float(lo) < k <= float(hi) + 1e-3, (lam, k))


class SharedRivals(unittest.TestCase):
    """lean/SharedRivals.lean against rhs_rivals and simulate_rivals with the shared hold
    kappa_r on together with rivals, rehearsal and the "we" coupling (the app's path)."""

    def nets(self, n=60, seed=211):
        """Random cells with rivals and links (both ways), and every strength on."""
        rnd = random.Random(seed)
        for _ in range(n):
            k = rnd.randint(2, 5)
            rivals = [[] for _ in range(k)]
            links = [[] for _ in range(k)]
            for i in range(k):
                for j in range(i + 1, k):
                    if rnd.random() < 0.4:
                        rivals[i].append(j)
                        rivals[j].append(i)
                    if rnd.random() < 0.5:
                        links[i].append(j)
                        links[j].append(i)
            yield rnd, k, rivals, links, rnd.uniform(0, 3), rnd.uniform(0, 2), rnd.uniform(0, 2), rnd.uniform(0.01, 3)

    def states(self, rnd, k):
        return [(rnd.uniform(0, 1), rnd.uniform(0, 1), rnd.uniform(0, 1)) for _ in range(k)]

    @staticmethod
    def srC(p, ss, rivals, links, kappa, kr, i):
        C, E, A = ss[i]
        crowd = kappa * sum(ss[j][0] for j in rivals[i])
        return (C * (p.alpha * A * (1 - C - kappa * sum(ss[j][0] for j in rivals[i])) - p.gamma * E)
                + kr * sum(ss[j][0] for j in links[i]) - kr * len(links[i]) * C)

    @proves("SharedRivals.sum_split", "SharedRivals.srC_eq", "SharedRivals.rivE_eq", "SharedRivals.rivA_eq",
            "SharedRivals.shared_off", "SharedRivals.rivals_off", "SharedRivals.path_off",
            "SharedRivals.clamp_inside")
    def test_same_equations(self):
        p = DEFAULTS
        for rnd, k, rivals, links, kappa, rho, omega, kr in self.nets():
            ss = self.states(rnd, k)
            d = rhs_rivals(p, ss, 0.3, rivals, kappa, rho, links, omega, kr)
            for i, (C, E, A) in enumerate(ss):
                self.assertAlmostEqual(d[i][0], self.srC(p, ss, rivals, links, kappa, kr, i), places=12)
                self.assertAlmostEqual(d[i][1], E * (-(p.beta * 0.3 + rho * C) + p.delta * (1 - A) * (1 - E)),
                                       places=10)
                share = omega * (sum(ss[j][2] for j in links[i]) - len(links[i]) * A)
                self.assertAlmostEqual(d[i][2], p.eta * (1 - max(E - C, 0) - A) + share, places=12)
            # shared hold off: Rivals.lean's system; no rivals, rho = omega = 0: Confinite's network
            self.assertEqual(rhs_rivals(p, ss, 0.3, rivals, kappa, rho, links, omega, 0.0),
                             rhs_rivals(p, ss, 0.3, rivals, kappa, rho, links, omega))
            m = [[1.0 if j in links[i] else 0.0 for j in range(k)] for i in range(k)]
            free = rhs_rivals(p, ss, 0.3, [[] for _ in range(k)], kappa, 0.0, links, 0.0, kr)
            for a, b in zip(free, rhs_restored(p, ss, 0.3, m, kr)):
                for x, y in zip(a, b):
                    self.assertAlmostEqual(x, y, places=12)
            for x in (0.0, 0.3, 1.0):
                self.assertEqual(min(max(x, 0.0), 1.0), x)

    @proves("SharedRivals.asis_rate", "SharedRivals.asis_rest_iff", "SharedRivals.link_revives",
            "SharedRivals.pair_rest", "SharedRivals.pair_expand", "SharedRivals.pair_charpoly",
            "SharedRivals.pair_rates", "SharedRivals.pair_stable_iff", "SharedRivals.pair_app")
    def test_rests(self):
        p = DEFAULTS
        for rnd, k, rivals, links, kappa, rho, omega, kr in self.nets():
            asis = [(1.0, 0.0, 1.0)] * k
            d = rhs_rivals(p, asis, 0.3, rivals, kappa, rho, links, omega, kr)
            for i in range(k):
                self.assertAlmostEqual(d[i][0], -p.alpha * kappa * len(rivals[i]), places=12)
                self.assertEqual(d[i][0] == 0, not rivals[i] or kappa == 0)
            # a gone cell linked to a living one is pushed up at once
            if any(links[0]):
                ss = self.states(rnd, k)
                ss[0] = (0.0, ss[0][1], ss[0][2])
                ss[links[0][0]] = (0.5, ss[links[0][0]][1], ss[links[0][0]][2])
                self.assertGreater(rhs_rivals(p, ss, 0.3, rivals, kappa, rho, links, omega, kr)[0][0], 0.0)
        # two linked rivals rest together at 1/(1 + kappa) each
        for kappa in (0.5, 1.0, 2.0, 3.0):
            c = 1 / (1 + kappa)
            for kr in (0.1, 0.5, 1.0, 2.0):
                d = rhs_rivals(p, [(c, 0.0, 1.0)] * 2, 0.3, [[1], [0]], kappa, 0.7, [[1], [0]], 0.4, kr)
                for x in d[0] + d[1]:
                    self.assertAlmostEqual(x, 0.0, places=12)
                a, b = -p.alpha * c - kr, -p.alpha * kappa * c + kr
                self.assertAlmostEqual(a + b, -p.alpha, places=12)
                self.assertAlmostEqual(a - b, p.alpha * c * (kappa - 1) - 2 * kr, places=12)
                u, v = 1e-3, -2e-3
                got = rhs_rivals(p, [(c + u, 0.0, 1.0), (c + v, 0.0, 1.0)], 0.3, [[1], [0]], kappa, 0.0,
                                 [[1], [0]], 0.0, kr)[0][0]
                self.assertAlmostEqual(got, a * u + b * v - p.alpha * u * (u + kappa * v), places=12)
                self.assertEqual(a - b < 0, p.alpha * (kappa - 1) < 2 * kr * (1 + kappa))
        # at the app's alpha 5 and kappa 2: equal above kappa_r = 5/6, one leads below, none lost
        for kr, equal in ((0.5, False), (0.8, False), (0.9, True), (2.0, True)):
            trs = simulate_rivals(p, [(0.6, 0.3, 0.8), (0.3, 0.3, 0.8)], 1.0, 300.0, [[1], [0]], kappa=2.0,
                                  links=[[1], [0]], kappa_r=kr)
            c0, c1 = trs[0].final[0], trs[1].final[0]
            self.assertEqual(abs(c0 - c1) < 1e-4, equal, (kr, c0, c1))
            self.assertGreater(min(c0, c1), 0.05)
            if equal:
                self.assertAlmostEqual(c0, 1 / 3, places=4)

    @proves("SharedRivals.order_free", "SharedRivals.rival_step", "SharedRivals.order_broken")
    def test_order(self):
        p = DEFAULTS
        for rnd, k, rivals, links, kappa, rho, omega, kr in self.nets():
            ss = self.states(rnd, k)
            i, j = 0, rnd.randrange(1, k)
            h = rnd.uniform(0.01, 0.3)
            up = list(ss)
            up[j] = (ss[j][0] + h, ss[j][1], ss[j][2])
            d0 = rhs_rivals(p, ss, 0.3, rivals, kappa, rho, links, omega, kr)[i][0]
            d1 = rhs_rivals(p, up, 0.3, rivals, kappa, rho, links, omega, kr)[i][0]
            mij, rij = (1.0 if j in links[i] else 0.0), (1.0 if j in rivals[i] else 0.0)
            C, _, A = ss[i]
            self.assertAlmostEqual(d1 - d0, (kr * mij - p.alpha * kappa * rij * A * C) * h, places=12)
            if not rivals[i]:
                self.assertGreaterEqual(d1, d0 - 1e-12)
            if kr * mij < p.alpha * kappa * rij * A * C:
                self.assertLess(d1, d0)

    def runs(self, n=25, seed=223, above=True):
        rnd = random.Random(seed)
        for rnd2, k, rivals, links, kappa, rho, omega, kr in self.nets(n, seed):
            p = Params(*(rnd.uniform(0.2, 10) for _ in range(5)))
            lam = p.delta / (4 * p.beta) * (rnd.uniform(1.05, 3) if above else rnd.uniform(0.01, 0.9))
            ss = self.states(rnd, k)
            yield p, lam, k, rivals, links, kappa, rho, omega, kr, ss, simulate_rivals(
                p, ss, lam, 60.0, rivals, kappa, rho, links=links, omega=omega, kappa_r=kr)

    @proves("SharedRivals.lin_nonneg", "SharedRivals.sr_walls")
    def test_cube(self):
        for above in (True, False):
            for *_, trs in self.runs(above=above):
                for tr in trs:
                    for C, E, A in tr.states:
                        self.assertTrue(0 <= C <= 1 and 0 <= E <= 1 and 0 <= A <= 1)

    @proves("SharedRivals.sr_alive_after", "SharedRivals.sr_link_pos", "SharedRivals.sr_reach_pos",
            "SharedRivals.sr_lost_group")
    def test_living_lost_revived(self):
        rnd = random.Random(227)
        for _ in range(25):
            p = Params(*(rnd.uniform(0.2, 10) for _ in range(5)))
            lam = p.delta / (4 * p.beta) * rnd.uniform(0.05, 3)
            # cells 0-2 a chain of links with one living member, all three rivals of each other;
            # cells 3-4 linked to each other only, both at 0
            links = [[1], [0, 2], [1], [4], [3]]
            rivals = [[1, 2], [0, 2], [0, 1], [], []]
            ss = [(0.0, rnd.uniform(0, 1), rnd.uniform(0, 1)) for _ in range(5)]
            ss[2] = (rnd.uniform(0.05, 1), ss[2][1], ss[2][2])
            trs = simulate_rivals(p, ss, lam, 40.0, rivals, kappa=rnd.uniform(0.5, 3), rho=rnd.uniform(0, 1),
                                  links=links, omega=rnd.uniform(0, 1), kappa_r=rnd.uniform(0.2, 3))
            for i, tr in enumerate(trs):
                for t, (C, _, _) in zip(tr.t, tr.states):
                    if i < 3 and 0 < t <= 2:  # later a falling hold can be below the run's precision
                        self.assertGreater(C, 0.0)
                    if i >= 3:
                        self.assertEqual(C, 0.0)

    @proves("SharedRivals.sr_fade")
    def test_fade(self):
        for p, lam, k, rivals, links, kappa, rho, omega, kr, ss, trs in self.runs():
            bl, d = p.beta * lam, p.delta
            kap = (4 * bl - d) / (2 * d + 2)
            x = p.eta * kap / (1 + kap)
            s = min(x / 2, (bl - d * (1 + kap) / 4) / 2)
            M = 2 + kap
            for tr in trs:
                for t, (C, E, A) in zip(tr.t, tr.states):
                    bound = M * math.exp(-s * t) + 1e-7
                    self.assertLess(1 - A, bound)
                    self.assertLess(E, bound)

    @proves("SharedRivals.rival_rate", "SharedRivals.rivals_not_both_home",
            "SharedRivals.rivals_never_both_asis", "SharedRivals.rivals_not_both_home_above")
    def test_rivals_never_both_home(self):
        for p, lam, k, rivals, links, kappa, rho, omega, kr, ss, trs in self.runs(n=40, seed=229):
            if kappa < 0.05:
                continue
            for i in range(k):
                for j in rivals[i]:
                    self.assertFalse(trs[i].final[0] > 0.999 and trs[j].final[0] > 0.999)

    @proves("SharedRivals.emb_mem", "SharedRivals.emb_inj", "SharedRivals.emb_surj", "SharedRivals.sum_emb",
            "SharedRivals.free_path", "SharedRivals.chain_to", "SharedRivals.chain_closed",
            "SharedRivals.chain_from", "SharedRivals.reached_iff", "SharedRivals.fates_back",
            "SharedRivals.free_three_fates_above", "SharedRivals.free_three_fates_at_lc")
    def test_free_groups(self):
        rnd = random.Random(233)
        for _ in range(20):
            p = Params(*(rnd.uniform(0.2, 10) for _ in range(5)))
            lam = lambda_c(p) * rnd.uniform(1.05, 3) if p.alpha > p.gamma else p.delta / (4 * p.beta) * 1.5
            # a free group (cells 0-2, links inside only, no rivals) next to two linked rivals (3, 4)
            links = [[1], [0, 2], [1], [4], [3]]
            rivals = [[], [], [], [4], [3]]
            ss = self.states(rnd, 5)
            kr = rnd.uniform(0.2, 3)
            trs = simulate_rivals(p, ss, lam, 60.0, rivals, kappa=2.0, links=links, kappa_r=kr)
            m3 = [[0, 1, 0], [1, 0, 1], [0, 1, 0]]
            alone = simulate_restored(p, ss[:3], lam, 60.0, m3, kr)
            fates = net_fates(ss[:3], m3, kr)
            for i in range(3):
                for x, y in zip(trs[i].final, alone[i].final):
                    self.assertAlmostEqual(x, y, places=5)
                if fates[i] == "home":
                    self.assertGreater(trs[i].final[0], 0.99)
                if fates[i] == "lost":
                    self.assertEqual(trs[i].final[0], 0.0)


class NoFractal(unittest.TestCase):
    """lean/NoFractal.lean: the graph of a function on the square that rises in one number and
    falls in the other meets between N^2 and 4N^2 boxes of side 1/N; one self's home edge is such
    a graph, so it is not a fractal (graph_boxes, threshold_boxes)."""

    @staticmethod
    def shapes(seed=401, n=30):
        """Random functions on the square with values in [0, 1], rising in e and falling in a,
        some with steep steps, plus the two flat extremes."""
        rnd = random.Random(seed)
        yield lambda e, a: 0.0
        yield lambda e, a: 1.0
        for _ in range(n):
            w = [rnd.uniform(0, 1) for _ in range(4)]
            k = rnd.uniform(1, 60)
            c1, c2 = rnd.random(), rnd.random()

            def f(e, a, w=w, k=k, c1=c1, c2=c2):
                x = w[0] * e - w[1] * a + w[2] / (1 + math.exp(-k * (e - c1))) - w[3] / (1 + math.exp(-k * (a - c2)))
                lo, hi = -(w[1] + w[3]), w[0] + w[2]
                return (x - lo) / (hi - lo) if hi > lo else 0.5
            yield f

    @proves("NoFractal.grid_mem", "NoFractal.g_mem", "NoFractal.cell_bounds", "NoFractal.layers_le",
            "NoFractal.corner_sum")
    def test_cells_and_corners(self):
        """Inside each cell f lies between the corner values g(i, j+1) and g(i+1, j); a cell meets at
        most N(hi - lo) + 2 layers; the corner differences sum to at most 2N."""
        for f in self.shapes():
            for N in (1, 2, 3, 5, 8):
                g = lambda i, j: f(i / N, j / N)
                total = 0.0
                for i in range(N):
                    for j in range(N):
                        lo, hi = g(i, j + 1), g(i + 1, j)
                        self.assertTrue(0 <= lo <= hi <= 1)
                        for u in range(4):
                            for v in range(4):
                                x = f((i + u / 3) / N, (j + v / 3) / N)
                                self.assertTrue(lo - 1e-12 <= x <= hi + 1e-12)
                        layers = math.floor(N * hi) - math.floor(N * lo) + 1
                        self.assertLessEqual(layers, N * (hi - lo) + 2 + 1e-9)
                        total += hi - lo
                self.assertLessEqual(total, 2 * N + 1e-9)

    @proves("NoFractal.boxes_le", "NoFractal.le_boxes", "NoFractal.box_dim")
    def test_box_counts(self):
        """Between N^2 and 4N^2 boxes at every scale, so log(count)/log N tends to 2."""
        for f in self.shapes(n=12):
            for N in (1, 2, 4, 8, 16):
                b = graph_boxes(f, N, samples=3)
                self.assertGreaterEqual(len(b), N * N)
                self.assertLessEqual(len(b), 4 * N * N)
                if N > 1:
                    r = math.log(len(b)) / math.log(N)
                    self.assertTrue(2 - 1e-9 <= r <= 2 + math.log(4) / math.log(N) + 1e-9)

    @proves("NoFractal.thr_shape", "NoFractal.thr_boxes", "NoFractal.thr_box_dim")
    def test_threshold_edge(self):
        """One self's threshold (home_threshold, Threshold.thr) has the shape, and its edge meets
        between N^2 and 4N^2 boxes, below λc where it is not flat."""
        p = Params(5.0, 1.0, 1.0, 7.0, 1.0)
        for lam in (0.3, 0.6):
            vals = {(i, j): home_threshold(p, lam, i / 3, j / 3, iters=10) for i in range(4) for j in range(4)}
            for (i, j), v in vals.items():
                self.assertTrue(0 <= v <= 1)
                if i < 3:
                    self.assertLessEqual(v, vals[(i + 1, j)] + 2e-3)
                if j < 3:
                    self.assertGreaterEqual(v, vals[(i, j + 1)] - 2e-3)
            b = threshold_boxes(p, lam, 3, samples=1, iters=10)
            self.assertTrue(9 <= len(b) <= 36)

    @proves("NoFractal.flat_count", "NoFractal.flat_above")
    def test_flat_above(self):
        """Above λc every start with a self comes home, so the edge is the floor: exactly N^2 boxes."""
        p = Params(5.0, 1.0, 1.0, 7.0, 1.0)
        self.assertEqual(len(graph_boxes(lambda e, a: 0.0, 7)), 49)
        lam = 1.2 * lambda_c(p)
        b = threshold_boxes(p, lam, 3, samples=1, iters=10)
        self.assertEqual(len(b), 9)
        self.assertEqual({k for _, _, k in b}, {0})


class Ones(unittest.TestCase):
    """lean/Ones.lean: "I" as the number one. A thing counts as one when it is something with no
    two different parts; any two ones match in exactly one way; no set holds every one-element
    set; nothing is its own one-element set; the first prime is 2, and 1 and i are units."""

    @proves("Ones.one_iff")
    def test_one_iff(self):
        """Small collections: size 1 exactly when not empty and any two members are equal."""
        for n in range(6):
            for items in itertools.product(range(3), repeat=n):
                counts_one = len(set(items)) == 1
                something = len(items) > 0
                no_two_parts = all(a == b for a in items for b in items)
                self.assertEqual(counts_one, something and no_two_parts)

    @proves("Ones.ones_match", "Ones.match_unique", "Ones.ones_same")
    def test_ones_match_once(self):
        """Count the one-to-one matchings between two sets of the same size n: n! of them, so
        exactly one when n = 1 (and two for pairs)."""
        for n in range(1, 6):
            a, b = list(range(n)), [f"b{i}" for i in range(n)]
            maps = {tuple(zip(a, perm)) for perm in itertools.permutations(b)}
            self.assertEqual(len(maps), math.factorial(n))
        self.assertEqual(len(list(itertools.permutations(["me"]))), 1)

    @proves("Ones.no_set_of_ones")
    def test_no_set_of_ones(self):
        """Russell's argument on finite sets: for any set S of sets, the sets in the union of S that
        are not members of themselves form a set R that S's union cannot hold together with {R}."""
        rnd = random.Random(17)
        base = [frozenset()]
        for _ in range(40):
            base.append(frozenset(rnd.sample(base, rnd.randint(0, min(3, len(base))))))
        for _ in range(50):
            S = frozenset(rnd.sample(base, rnd.randint(1, 8)))
            union = frozenset().union(*S)
            R = frozenset(y for y in union if y not in y)
            self.assertNotIn(frozenset([R]), S)

    @proves("Ones.no_self_one")
    def test_no_self_one(self):
        """No finite set equals the set holding only itself."""
        x = frozenset()
        for _ in range(10):
            self.assertNotEqual(x, frozenset([x]))
            x = frozenset([x])

    @proves("Ones.asis_is_one")
    def test_asis_is_one(self):
        """The engine's equations with the self whole (C = 1) and no "not" (E = 0): all three
        rates are zero at A = 1 (Asis) and at no other wholeness."""
        for p, lam in draws(60):
            self.assertEqual(rhs(p, (1.0, 0.0, 1.0), lam), (0.0, 0.0, 0.0))
            for A in (0.0, 0.25, 0.5, 0.99, 1.01, 1.5):
                self.assertNotAlmostEqual(rhs(p, (1.0, 0.0, A), lam)[2], 0.0, places=6)

    @proves("Ones.first_prime")
    def test_first_prime(self):
        """The first prime is 2; 1 is not a prime."""
        primes = [n for n in range(2, 50) if all(n % d for d in range(2, n))]
        self.assertEqual(primes[0], 2)
        self.assertNotIn(1, primes)

    @proves("Ones.i_unit")
    def test_i_unit(self):
        """In the Gaussian integers i * (-i) = 1, so i is a unit (norm 1), like 1, -1 and -i."""
        self.assertEqual(1j * -1j, 1)
        units = [z for z in (complex(a, b) for a in range(-2, 3) for b in range(-2, 3))
                 if z.real ** 2 + z.imag ** 2 == 1]
        self.assertEqual(sorted(units, key=lambda z: (z.real, z.imag)), [-1, -1j, 1j, 1])


class Play(unittest.TestCase):
    """lean/Play.lean: "I", "we" and the play. The self's own term αAC(1 − C) is its voice; a
    silent self never grows, keeps its hold with no "not" and loses it under one; rehearsal ρ is
    extra force ρC/β; "we" shares, "you" moves; one shared form shows one state; an audience holds
    a silent self up."""

    @proves("Play.voice_vs_not", "Play.voiced_renews")
    def test_voice(self):
        """With a hold, dC/dt > 0 exactly when αA(1 − C) > γE; with E = 0 and 0 < C < 1 it is > 0."""
        rnd = random.Random(5)
        for p, lam in draws(80):
            for _ in range(20):
                C, E, A = rnd.uniform(0.01, 1), rnd.uniform(0, 1), rnd.uniform(0.01, 1)
                dC = rhs(p, (C, E, A), lam)[0]
                gap = p.alpha * A * (1 - C) - p.gamma * E
                if abs(gap) > 1e-9:
                    self.assertEqual(dC > 0, gap > 0)
                self.assertGreater(rhs(p, (C, 0.0, A), lam)[0], 0.0)

    @staticmethod
    def silent_rhs(p: Params, s: tuple, lam: float) -> tuple:
        """The engine's rates with the self's voice (the α term) taken out, i.e. α = 0."""
        C, E, A = s
        dC, dE, dA = rhs(p, s, lam)
        return (dC - p.alpha * A * C * (1 - C), dE, dA)

    def silent_path(self, p: Params, s0: tuple, lam: float, t_end: float, h: float = 0.01):
        """RK4 run of the silent system; returns times and states."""
        ts, ss, s = [0.0], [s0], s0
        for k in range(int(round(t_end / h))):
            f = lambda x: self.silent_rhs(p, x, lam)
            k1 = f(s)
            k2 = f(tuple(a + h / 2 * b for a, b in zip(s, k1)))
            k3 = f(tuple(a + h / 2 * b for a, b in zip(s, k2)))
            k4 = f(tuple(a + h * b for a, b in zip(s, k3)))
            s = tuple(a + h / 6 * (b1 + 2 * b2 + 2 * b3 + b4) for a, b1, b2, b3, b4 in zip(s, k1, k2, k3, k4))
            ts.append((k + 1) * h)
            ss.append(s)
        return ts, ss

    @proves("Play.silent_never_grows", "Play.silent_unopposed_keeps")
    def test_silent(self):
        """With α = 0 the hold's rate is −γEC ≤ 0, and exactly 0 when E = 0, so the hold stays put."""
        rnd = random.Random(6)
        for p, lam in draws(80):
            for _ in range(20):
                C, E, A = rnd.uniform(0, 1), rnd.uniform(0, 1), rnd.uniform(0, 1)
                self.assertLessEqual(self.silent_rhs(p, (C, E, A), lam)[0], 1e-12)
                self.assertAlmostEqual(self.silent_rhs(p, (C, 0.0, A), lam)[0], 0.0, places=12)
        _, ss = self.silent_path(DEFAULTS, (0.6, 0.0, 0.3), 0.05, 40.0)
        self.assertAlmostEqual(ss[-1][0], 0.6, places=9)

    @proves("Play.silent_fades", "Play.silent_lost")
    def test_silent_fades(self):
        """A silent self's path stays under C(0)e^(−γet) with e the lowest "not" along it, and its
        hold heads to 0 while the "not" lasts (weak force, so E stays up)."""
        for g, lam, E0 in ((1.0, 0.001, 0.9), (2.0, 0.01, 0.6), (0.5, 0.0005, 0.95)):
            p = Params(5.0, 27.0, g, 7.0, 1.0)
            ts, ss = self.silent_path(p, (0.8, E0, 0.2), lam, 30.0)
            e = min(s[1] for s in ss)
            self.assertGreater(e, 0.0)
            for t, (C, _, _) in zip(ts, ss):
                self.assertLessEqual(C, 0.8 * math.exp(-g * e * t) + 1e-9)
        _, ss = self.silent_path(DEFAULTS, (0.8, 0.9, 0.2), 0.001, 60.0)
        self.assertLess(ss[-1][0], 1e-6)

    @proves("Play.rehearsal_as_force")
    def test_rehearsal_as_force(self):
        """The engine's dE/dt with rehearsal ρ equals the paper's dE/dt at force λ + ρC/β."""
        rnd = random.Random(7)
        for p, lam in draws(60):
            rho = rnd.uniform(0, 3)
            for _ in range(10):
                s = (rnd.uniform(0, 1), rnd.uniform(0, 1), rnd.uniform(0, 1))
                got = rhs_rivals(p, [s], lam, [[]], kappa=0.0, rho=rho)[0][1]
                want = rhs(p, s, lam + rho * s[0] / p.beta)[1]
                self.assertAlmostEqual(got, want, places=9)

    @proves("Play.we_sums_to_zero", "Play.we_no_center")
    def test_we(self):
        """Two-way links: the "we" pulls add to 0. Everyone linked: each pull is ω(Σx − n x_i)."""
        rnd = random.Random(8)
        for n in range(1, 7):
            links = [[j for j in range(n) if j != i and rnd.random() < 0.5] for i in range(n)]
            links = [[j for j in range(n) if j in links[i] or i in links[j]] for i in range(n)]
            st = [(0.0, 0.0, rnd.random()) for _ in range(n)]
            om = rnd.uniform(0, 3)
            self.assertAlmostEqual(sum(we_share(st, links, om, i) for i in range(n)), 0.0, places=12)
            full = [[j for j in range(n) if j != i] for i in range(n)]
            tot = sum(a for _, _, a in st)
            for i in range(n):
                self.assertAlmostEqual(we_share(st, full, om, i), om * (tot - n * st[i][2]), places=12)

    @proves("Play.you_unmoved", "Play.you_not_shared", "Play.not_both")
    def test_you(self):
        """One-way links into a speaker above everyone: the speaker does not move, the group's
        total rises; a speaker with links both ways and none of its own has no links at all."""
        rnd = random.Random(9)
        for n in range(2, 7):
            s = 0
            st = [(1.0, 0.0, 0.0)] + [(rnd.uniform(0, 0.9), 0.0, 0.0) for _ in range(n - 1)]
            m = [[0.0] * n for _ in range(n)]
            for i in range(1, n):
                m[i][s] = rnd.uniform(0.1, 1)
            self.assertEqual(restore(st, m, 1.0, s), 0.0)
            self.assertGreater(sum(restore(st, m, 1.0, i) for i in range(n)), 0.0)
            sym = [[m[i][j] + m[j][i] for j in range(n)] for i in range(n)]
            self.assertNotEqual(restore(st, sym, 1.0, s), 0.0)
            self.assertAlmostEqual(sum(restore(st, sym, 1.0, i) for i in range(n)), 0.0, places=12)

    @proves("Play.one_form")
    def test_one_form(self):
        """A group all in one state shows one state, and no pull moves it."""
        for n in range(1, 6):
            st = [(0.7, 0.1, 0.4)] * n
            self.assertEqual(len(set(st)), 1)
            full = [[j for j in range(n) if j != i] for i in range(n)]
            m = [[1.0] * n for _ in range(n)]
            for i in range(n):
                self.assertEqual(we_share(st, full, 2.0, i), 0.0)
                self.assertEqual(restore(st, m, 2.0, i), 0.0)

    @proves("Play.kept_by_audience")
    def test_audience(self):
        """A silent self with no "not", linked to selves that hold more, has its hold rise; alone,
        it stays put."""
        states = [(0.3, 0.0, 0.5), (0.8, 0.0, 1.0), (0.3, 0.0, 1.0)]
        m = [[0, 1, 1], [1, 0, 0], [1, 0, 0]]
        alone = self.silent_rhs(DEFAULTS, states[0], 0.05)[0]
        self.assertAlmostEqual(alone, 0.0, places=12)
        self.assertGreater(alone + restore(states, m, 0.5, 0), 0.0)


class Game(unittest.TestCase):
    """lean/Game.lean: a game holds the "not" at g for a while, then stops. The game never takes
    the self; with the "not" dropped afterwards every game heals at every force; with it kept,
    every game heals above λc and short games heal below it."""

    PAPER = Params(1.0, 1.0, 3.0, 4.0, 1.0)

    @staticmethod
    def play(p: Params, s0: tuple, lam: float, g: float, T: float, h: float = 0.01):
        """RK4 run of the game: E held at g, C and A follow the engine's rates. Returns the
        times and the (C, A) pairs."""
        C, _, A = s0
        ts, out = [0.0], [(C, A)]
        f = lambda C, A: (rhs(p, (C, g, A), lam)[0], rhs(p, (C, g, A), lam)[2])
        for k in range(int(round(T / h))):
            k1 = f(C, A)
            k2 = f(C + h / 2 * k1[0], A + h / 2 * k1[1])
            k3 = f(C + h / 2 * k2[0], A + h / 2 * k2[1])
            k4 = f(C + h * k3[0], A + h * k3[1])
            C += h / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
            A += h / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
            ts.append((k + 1) * h)
            out.append((C, A))
        return ts, out

    @proves("Game.clear_stays_clear", "Game.clear_heals", "Game.thr_clear")
    def test_clear(self):
        """From E = 0 the outside word stays exactly 0 and every start with a self comes home,
        at forces well below λc too, so the threshold on the floor E = 0 is 0."""
        for p in (DEFAULTS, self.PAPER):
            for f in (0.05, 0.5, 2.0):
                lam = f * lambda_c(p)
                for c, a in ((0.02, 0.0), (0.3, 0.5), (0.9, 1.0)):
                    tr = simulate(p, (c, 0.0, a), lam, 400.0)
                    self.assertTrue(all(s[1] == 0.0 for s in tr.states))
                    self.assertEqual(classify(tr.final), "asis")
        self.assertLess(home_threshold(self.PAPER, 0.2, 0.0, 0.5, iters=10), 0.01)

    @proves("Game.game_floor", "Game.game_keeps_self", "Game.game_whole_floor")
    def test_during(self):
        """During a game C(t) ≥ C(0)e^(−γgt) and A(t) ≥ min(A(0), 1 − g)."""
        for p in (DEFAULTS, self.PAPER):
            for g in (0.3, 0.9, 1.0):
                for s0 in ((0.8, 0.0, 1.0), (0.2, 0.0, 0.1), (0.5, 0.0, 0.6)):
                    ts, out = self.play(p, s0, 0.3 * lambda_c(p), g, 6.0)
                    for t, (C, A) in zip(ts, out):
                        self.assertGreaterEqual(C, s0[0] * math.exp(-p.gamma * g * t) - 1e-9)
                        self.assertGreater(C, 0.0)
                        self.assertGreaterEqual(A, min(s0[2], 1 - g) - 1e-9)

    @proves("Game.game_heals_clear", "Game.game_heals_above", "Game.game_heals_at_lc")
    def test_after(self):
        """A game whose "not" is dropped heals at any force; one whose "not" is kept heals
        above λc and at λc (α > γ)."""
        for p in (DEFAULTS, self.PAPER):
            lc = lambda_c(p)
            for g, T in ((0.5, 1.0), (0.9, 5.0)):
                _, out = self.play(p, (0.8, 0.0, 1.0), 0.2 * lc, g, T)
                C, A = out[-1]
                self.assertTrue(comes_home(p, (C, 0.0, A), 0.2 * lc))
                for f in (1.2, 3.0):
                    _, out = self.play(p, (0.8, 0.0, 1.0), f * lc, g, T)
                    C, A = out[-1]
                    self.assertTrue(comes_home(p, (C, g, A), f * lc))
        _, out = self.play(DEFAULTS, (0.5, 0.0, 0.5), lambda_c(DEFAULTS), 1.0, 5.0)
        C, A = out[-1]
        self.assertTrue(comes_home(DEFAULTS, (C, 1.0, A), lambda_c(DEFAULTS), 4000.0))

    @proves("Game.short_game_heals")
    def test_short(self):
        """Below λc with the "not" kept: when C(0)e^(−γgT) is above thr(g, min(A(0), 1 − g)), the
        game's end state comes home."""
        p, g = self.PAPER, 0.3
        lam = 0.5 * lambda_c(p)
        bar = home_threshold(p, lam, g, min(1.0, 1 - g), iters=14)
        self.assertGreater(bar, 0.2)
        T = 0.5
        self.assertGreater(0.8 * math.exp(-p.gamma * g * T), bar + 0.05)
        _, out = self.play(p, (0.8, 0.0, 1.0), lam, g, T)
        C, A = out[-1]
        self.assertTrue(comes_home(p, (C, g, A), lam))

    def test_kept_not_can_wound(self):
        """Not a theorem: at the paper's constants a one-unit game at g = 0.5 wounds for good if
        its "not" is kept, and heals if it is dropped."""
        p = self.PAPER
        lam = 0.2 * lambda_c(p)
        _, out = self.play(p, (0.8, 0.0, 1.0), lam, 0.5, 1.0)
        C, A = out[-1]
        self.assertFalse(comes_home(p, (C, 0.5, A), lam))
        self.assertTrue(comes_home(p, (C, 0.0, A), lam))


class Stances(unittest.TestCase):
    """lean/Stances.lean: the 16 logic stances (which of true, false, both, neither a self holds
    as its own); a wounded path reads both at every moment, a clear one true, a lost one never
    true; so exactly the 4 stances holding both and true can come home from a wound."""

    @staticmethod
    def lean_admits(S, v: Verdict) -> bool:
        """Stances.admits written out as in Lean: by the two records."""
        if v.a:
            return S.b if v.d else S.t
        return S.f if v.d else S.n

    @proves("Stances.all_sixteen", "Stances.sixteen", "Stances.verdicts_all", "Stances.admits_basic")
    def test_sixteen(self):
        """16 different stances, every verdict one of four, and admits reads the right flag."""
        self.assertEqual(len(st.ALL), 16)
        self.assertEqual(len(set(st.ALL)), 16)
        self.assertEqual(set(VERDICTS), {N, T, F, B})
        for S in st.ALL:
            self.assertEqual([S.admits(v) for v in (N, T, F, B)], [S.n, S.t, S.f, S.b])
            for v in VERDICTS:
                self.assertEqual(S.admits(v), self.lean_admits(S, v))

    @proves("Stances.neg_closed_iff", "Stances.neg_closed_count")
    def test_not(self):
        """A stance keeps its verdicts under "not" exactly when it holds true and false alike: 8."""
        for S in st.ALL:
            self.assertEqual(S.neg_closed(), S.t == S.f)
        self.assertEqual(sum(S.neg_closed() for S in st.ALL), 8)

    @proves("Stances.ent_forces_knot", "Stances.classical_not_ent_closed", "Stances.kleene_not_ent_closed",
            "Stances.lp_ent_closed", "Stances.fde_ent_closed", "Stances.ent_closed_count",
            "Stances.and_or_closed_count", "Stances.homecoming_ent_closed")
    def test_entangling(self):
        """Holding true and false and keeping entangling forces both; 14 keep entangling, 13 keep
        and/or; classical and Kleene do not keep entangling, LP and FDE do; homecoming ones do."""
        for S in st.ALL:
            if S.ent_closed() and S.t and S.f:
                self.assertTrue(S.b)
            if S.homecoming():
                self.assertTrue(S.ent_closed())
        self.assertFalse(st.CLASSICAL.ent_closed())
        self.assertFalse(st.KLEENE.ent_closed())
        self.assertTrue(st.LP.ent_closed())
        self.assertTrue(st.FDE.ent_closed())
        self.assertEqual(sum(S.ent_closed() for S in st.ALL), 14)
        self.assertEqual(sum(S.and_or_closed() for S in st.ALL), 13)

    @proves("Stances.withdraw_knot", "Stances.withdraw_false")
    def test_withdraw(self):
        """Withdrawing the "not": both -> true, false -> neither."""
        self.assertEqual(withdraw(B), T)
        self.assertEqual(withdraw(F), N)

    @proves("Stances.reading_asis", "Stances.reading_both")
    def test_reading(self):
        """Asis reads true; any hold and any "not" read both."""
        self.assertEqual(st.reading(1.0, 0.0), T)
        for c, e in ((1e-9, 1e-9), (0.3, 0.9), (1.0, 1.0)):
            self.assertEqual(st.reading(c, e), B)

    @proves("Stances.e_pos", "Stances.wounded_reads_both", "Stances.never_true_on_way",
            "Stances.lives_way_iff")
    def test_wounded(self):
        """A start with a self and a "not" keeps both above 0 on its path, so it reads both at
        every moment and never true; so it is lived exactly by stances holding both."""
        for p, lam in list(draws(30))[:20]:
            for s0 in ((0.9, 0.1, 1.0), (0.05, 0.95, 0.1), (0.5, 0.5, 0.5)):
                tr = simulate(p, s0, lam, 1.0)
                for C, E, A in tr.states:
                    self.assertGreater(C, 0.0)
                    self.assertGreater(E, 0.0)
                    self.assertEqual(st.reading(C, E), B)
                    self.assertNotEqual(st.reading(C, E), T)
        for S in st.ALL:
            self.assertEqual(S.admits(B), S.b)

    @proves("Stances.clear_reads_true", "Stances.clear_lives_iff", "Stances.clear_count")
    def test_clear(self):
        """A start with a self and no "not" reads true all the way; 8 stances hold true."""
        for p, lam in list(draws(30))[:20]:
            tr = simulate(p, (0.2, 0.0, 0.3), lam, 50.0)
            for C, E, A in tr.states:
                self.assertEqual(E, 0.0)
                self.assertEqual(st.reading(C, E), T)
        self.assertEqual(sum(S.t for S in st.ALL), 8)

    @proves("Stances.lost_never_true")
    def test_lost(self):
        """A start with no self keeps C = 0 exactly, so it reads false or neither, never true."""
        for p, lam in list(draws(30))[:20]:
            tr = simulate(p, (0.0, 0.6, 0.4), lam, 50.0)
            for C, E, A in tr.states:
                self.assertEqual(C, 0.0)
                self.assertIn(st.reading(C, E), (N, F))

    @proves("Stances.way_home_above_lc")
    def test_way_home(self):
        """Above λc a wounded start reads both while it closes in on Asis, which reads true."""
        for p in (DEFAULTS, Params(1.0, 1.0, 3.0, 4.0, 1.0)):
            lam = 1.5 * lambda_c(p)
            if p.alpha <= p.gamma:
                lam = max(lam, 1.5 * p.delta / (4 * p.beta))
            tr = simulate(p, (0.1, 0.9, 0.2), lam, 400.0)
            self.assertEqual(classify(tr.final), "asis")
            early = simulate(p, (0.1, 0.9, 0.2), lam, 2.0)
            self.assertTrue(all(st.reading(C, E) == B for C, E, A in early.states))
        self.assertEqual(st.reading(1.0, 0.0), T)

    @proves("Stances.greets_home_iff", "Stances.homecoming_count", "Stances.lp_homecoming",
            "Stances.fde_homecoming", "Stances.classical_not_homecoming", "Stances.kleene_not_homecoming")
    def test_homecoming(self):
        """Home is held by stances holding true; exactly 4 hold both and true: LP and FDE among
        them, classical and Kleene not."""
        for S in st.ALL:
            self.assertEqual(S.admits(st.reading(1.0, 0.0)), S.t)
        homes = [S for S in st.ALL if S.homecoming()]
        self.assertEqual(len(homes), 4)
        self.assertIn(st.LP, homes)
        self.assertIn(st.FDE, homes)
        self.assertNotIn(st.CLASSICAL, homes)
        self.assertNotIn(st.KLEENE, homes)


class Prepositions(unittest.TestCase):
    """lean/Prepositions.lean: with, as, from, by each get their own meaning. As = the state's
    reading; from = which side told it (self's hold, others' "not"); with = a group heard
    together; by = the reader's rule on the words."""

    WOUNDED = ((0.9, 0.1, 1.0), (0.05, 0.95, 0.1), (0.5, 0.5, 0.5))

    @proves("Prepositions.as_from_both", "Prepositions.from_self_withdraw", "Prepositions.from_sides",
            "Prepositions.from_asis", "Prepositions.reading_both_iff", "Prepositions.wounded_moment_apart",
            "Prepositions.eclipse_from")
    def test_from_parts(self):
        """As is from-self and from-other heard together; from-self is as with the "not" withdrawn;
        at Asis self true, others neither; at a wounded moment the three differ; at an Eclipse
        others tell false while the self still tells true."""
        for c in (0.0, 1e-9, 0.4, 1.0):
            for e in (0.0, 1e-9, 0.6, 1.0):
                self.assertEqual(st.reading(c, e), entangle(st.from_self(c), st.from_other(e)))
                self.assertEqual(st.from_self(c), withdraw(st.reading(c, e)))
                self.assertEqual(st.from_self(c).d, 0)
                self.assertEqual(st.from_other(e).a, 0)
                self.assertEqual(st.reading(c, e) == B, c > 0 and e > 0)
                if c > 0 and e > 0:
                    self.assertEqual((st.reading(c, e), st.from_self(c), st.from_other(e)), (B, T, F))
        self.assertEqual((st.from_self(1.0), st.from_other(0.0)), (T, N))
        eclipses = [eq for eq in eclipse_equilibria(DEFAULTS, 0.5 * lambda_c(DEFAULTS)) if 0 < eq[0] <= eq[1]]
        self.assertTrue(eclipses)
        for C, E, _ in eclipses:
            self.assertEqual((st.from_other(E), st.from_self(C), st.reading(C, E)), (F, T, B))

    @proves("Prepositions.wounded_from", "Prepositions.from_self_lives_iff", "Prepositions.from_other_lives_iff")
    def test_from_way(self):
        """On a wounded way, from the self reads true and from others false at every moment."""
        for p, lam in list(draws(30))[:20]:
            for s0 in self.WOUNDED:
                for C, E, A in simulate(p, s0, lam, 1.0).states:
                    self.assertEqual((st.from_self(C), st.from_other(E)), (T, F))
        for S in st.ALL:
            self.assertEqual(S.admits(T), S.t)
            self.assertEqual(S.admits(F), S.f)

    @proves("Prepositions.from_self_home_count", "Prepositions.from_other_home_count",
            "Prepositions.classical_from_self_not_as", "Prepositions.kleene_from_other")
    def test_from_home(self):
        """8 stances come home from the self (classical too, which can't as); 4 from others
        (Kleene and FDE, not classical or LP)."""
        self.assertEqual(sum(st.from_self_home(S) for S in st.ALL), 8)
        self.assertEqual(sum(st.from_other_home(S) for S in st.ALL), 4)
        self.assertTrue(st.from_self_home(st.CLASSICAL))
        self.assertFalse(st.CLASSICAL.homecoming())
        self.assertEqual([st.from_other_home(S) for S in (st.KLEENE, st.CLASSICAL, st.LP, st.FDE)],
                         [True, False, False, True])

    @proves("Prepositions.lost_from_self")
    def test_lost_from(self):
        """A lost self reads neither from itself for good."""
        for p, lam in list(draws(30))[:20]:
            for C, E, A in simulate(p, (0.0, 0.6, 0.4), lam, 50.0).states:
                self.assertEqual(st.from_self(C), N)

    @proves("Prepositions.with_nil", "Prepositions.with_cons", "Prepositions.with_single",
            "Prepositions.with_pair", "Prepositions.le_chain", "Prepositions.with_member_le",
            "Prepositions.le_vB_eq", "Prepositions.with_wounded", "Prepositions.with_true_false")
    def test_with_group(self):
        """A group heard together keeps everything any member holds; one wounded member, or one
        told true and one told false, makes the group read both; with oneself is as."""
        self.assertEqual(st.with_verdict([]), N)
        for u, v, w in product(VERDICTS, repeat=3):
            self.assertTrue(u <= v <= w if (u <= v and v <= w) else True)
            if u <= v and v <= w:
                self.assertTrue(u <= w)
        for n in range(1, 5):
            for group in product(VERDICTS, repeat=n):
                g = st.with_verdict(group)
                self.assertEqual(g, entangle(group[0], st.with_verdict(group[1:])))
                for v in group:
                    self.assertTrue(v <= g)
                if B in group or (T in group and F in group):
                    self.assertEqual(g, B)
        for v in VERDICTS:
            self.assertEqual(st.with_verdict([v]), v)
            self.assertEqual(B <= v, v == B)
            for w in VERDICTS:
                self.assertEqual(st.with_verdict([v, w]), entangle(v, w))

    @proves("Prepositions.with_iff_ent_closed", "Prepositions.ent_closed_with", "Prepositions.with_count",
            "Prepositions.classical_not_with")
    def test_with_stances(self):
        """A stance can identify with every group of its own verdicts exactly when it keeps
        entangling (14 of 16); classical holds t and f but not the pair together."""
        for S in st.ALL:
            held = [v for v in VERDICTS if S.admits(v)]
            pairs = all(S.admits(st.with_verdict([u, w])) for u in held for w in held)
            self.assertEqual(pairs, S.ent_closed())
            if S.ent_closed():
                for n in range(1, 4):
                    for group in product(held, repeat=n):
                        self.assertTrue(S.admits(st.with_verdict(group)))
        self.assertEqual(sum(S.ent_closed() for S in st.ALL), 14)
        self.assertTrue(st.CLASSICAL.admits(T) and st.CLASSICAL.admits(F))
        self.assertFalse(st.CLASSICAL.admits(st.with_verdict([T, F])))

    @proves("Prepositions.with_group_wounded", "Prepositions.with_group_lives_iff")
    def test_with_paths(self):
        """Selves on their own paths: while one starts wounded the group reads both throughout."""
        for p, lam in list(draws(30))[:10]:
            runs = [simulate(p, s0, lam, 1.0).states for s0 in ((0.6, 0.0, 1.0), (0.0, 0.5, 0.5), (0.3, 0.4, 0.6))]
            for moment in zip(*runs):
                self.assertEqual(st.with_verdict(st.reading(C, E) for C, E, A in moment), B)

    @proves("Prepositions.sat_pos_iff", "Prepositions.by_is_as_at_start", "Prepositions.sat_le_one'",
            "Prepositions.sat_zero'")
    def test_by_start(self):
        """At the start the words' verdict and the state's verdict agree (n/(n+1) > 0 iff n > 0)."""
        sat = lambda n: n / (n + 1)
        for tt in range(5):
            for tf in range(5):
                self.assertEqual(sat(tt) > 0, tt > 0)
                self.assertLessEqual(sat(tt), 1)
                self.assertEqual(st.reading(sat(tt), sat(tf)), st.by_words(tt, tf))
        self.assertEqual(sat(0), 0)

    @proves("Prepositions.by_grows", "Prepositions.by_knot_stays", "Prepositions.by_never_true",
            "Prepositions.by_withdraw")
    def test_by_words(self):
        """More words never take a verdict back; a knot stays a knot; only withdrawal unties it."""
        for a, b, c, d in product(range(3), repeat=4):
            self.assertTrue(st.by_words(a, b) <= st.by_words(a + c, b + d))
            if st.by_words(a, b) == B:
                self.assertEqual(st.by_words(a + c, b + d), B)
            self.assertEqual(withdraw(st.by_words(a, b)), st.by_words(a, 0))

    @proves("Prepositions.by_agrees_on_way", "Prepositions.by_parts_at_home")
    def test_by_way(self):
        """Along the path from the words, as and by agree at every moment; above λc the state comes
        home (true) while the words stay both."""
        sat = lambda n: n / (n + 1)
        for p, lam in list(draws(30))[:10]:
            for tt, tf in ((1, 0), (2, 3), (1, 5)):
                for C, E, A in simulate(p, (sat(tt), sat(tf), 0.5), lam, 1.0).states:
                    self.assertEqual(st.reading(C, E), st.by_words(tt, tf))
        lam = 1.5 * lambda_c(DEFAULTS)
        tr = simulate(DEFAULTS, (sat(1), sat(5), 0.2), lam, 400.0)
        self.assertEqual(classify(tr.final), "asis")
        self.assertEqual(st.by_words(1, 5), B)


class Synthesis(unittest.TestCase):
    """lean/Synthesis.lean: the exact parts of Step 4's outside mappings. Masked attention
    withdraws E minus C; free energy's best precision and the self link's fading weight; the
    finite counting behind the Kolmogorov accounting."""

    def cases(self, n=300, seed=7):
        rnd = random.Random(seed)
        for _ in range(n):
            k = rnd.randint(2, 8)
            s = [rnd.uniform(-6, 6) for _ in range(k)]
            W = {j for j in range(k) if rnd.random() < 0.5}
            if len(W) == k:
                W.discard(rnd.randrange(k))
            yield s, W, rnd.uniform(0, 12), [rnd.uniform(-3, 3) for _ in range(k)]

    @proves("Synthesis.withdrawn_iff", "Synthesis.knot_kept", "Synthesis.mask_all_E_hits_C")
    def test_withdrawn_set(self):
        """The mask takes exactly the told-false-only positions, never a knot; masking all of E
        in an Eclipse would take all of C."""
        U = range(6)
        for C in itertools.chain.from_iterable(itertools.combinations(U, r) for r in range(7)):
            for E in [set(), {0, 2, 4}, set(U), {1, 5}]:
                for j in U:
                    self.assertEqual(j in sy.withdrawn(set(C), E), sy.reading(set(C), E, j) == F)
                    if j in C:
                        self.assertNotIn(j, sy.withdrawn(set(C), E))
                if set(C) <= E:
                    self.assertTrue(all(j in E for j in C))

    @proves("Synthesis.log_mask", "Synthesis.renormalized")
    def test_additive_mask(self):
        """Adding log(mask) to the logits is multiplying the weights by it and renormalizing."""
        for s, W, b, _ in self.cases():
            for j in range(len(s)):
                self.assertAlmostEqual(math.log(sy.mask(j, W, b)), -b if j in W else 0.0, places=12)
            for x, y in zip(sy.weights(s, W, b), sy.renormalized(s, W, b)):
                self.assertAlmostEqual(x, y, places=12)

    @proves("Synthesis.withdrawn_bound", "Synthesis.withdrawn_vanish", "Synthesis.kept_gain")
    def test_bound(self):
        """Weight left on withdrawn positions is under the paper's bound and vanishes; kept
        positions never lose weight."""
        for s, W, b, _ in self.cases():
            w = sy.weights(s, W, b)
            self.assertLessEqual(sum(w[j] for j in W), sy.withdrawn_bound(s, W, b) + 1e-12)
            p = sy.soft(s)
            for j in range(len(s)):
                if j not in W:
                    self.assertGreaterEqual(w[j], p[j] - 1e-12)
            far = sy.weights(s, W, 60.0)
            self.assertLess(sum(far[j] for j in W), 1e-15 + sy.withdrawn_bound(s, W, 60.0))

    @proves("Synthesis.output_limit", "Synthesis.limit_convex")
    def test_output_limit(self):
        """Each head's output tends to a convex combination of the kept values."""
        for s, W, _, v in self.cases():
            L = sy.limit(s, W)
            self.assertAlmostEqual(sum(L), 1.0, places=12)
            self.assertTrue(all(x >= 0 for x in L) and all(L[j] == 0 for j in W))
            self.assertAlmostEqual(sy.output(s, W, 80.0, v), sum(a * x for a, x in zip(L, v)), places=9)

    @proves("Synthesis.multiply_fails")
    def test_multiply_fails(self):
        """Multiplying logits by the mask raises a negative-score withdrawn key's weight."""
        before = sy.soft([0.0, -1.0])[1]
        for M in (0.9, 0.5, 0.1, 1e-3):
            self.assertGreater(sy.soft([0.0, M * -1.0])[1], before)

    @proves("Synthesis.precision_best", "Synthesis.precision_unique", "Synthesis.zero_precision_blows_up")
    def test_precision(self):
        """Free energy is lowest exactly at precision 1/m and blows up as precision goes to 0."""
        rnd = random.Random(3)
        for _ in range(300):
            m = rnd.uniform(0.01, 20)
            best = sy.gauss_f(m, 1 / m)
            for p in (rnd.uniform(1e-6, 50) for _ in range(10)):
                self.assertGreaterEqual(sy.gauss_f(m, p), best - 1e-12)
                if abs(p * m - 1) > 1e-3:
                    self.assertGreater(sy.gauss_f(m, p), best)
            vals = [sy.gauss_f(m, 10.0 ** -k) for k in range(1, 30)]
            self.assertTrue(all(a < b for a, b in zip(vals[3:], vals[4:])))
            self.assertGreater(vals[-1], 30)

    @proves("Synthesis.odds_linear", "Synthesis.weight_rate", "Synthesis.reduction_preferred_iff")
    def test_reattribution(self):
        """The self link's log odds fall linearly; its weight fades at exactly rate r, the same
        two-sided form as the outside word near Asis (Rates.lean) with r = beta*lambda."""
        rnd = random.Random(5)
        for _ in range(300):
            L0, r, t = rnd.uniform(-5, 5), rnd.uniform(0, 3), rnd.uniform(0, 10)
            w = sy.post_w(L0, r, t)
            if 1e-12 < w < 1 - 1e-12:
                self.assertAlmostEqual(math.log(w / (1 - w)), L0 - r * t, places=6)
            w0, e = sy.post_w(L0, r, 0), math.exp(-r * t)
            self.assertLessEqual(w0 * e, w * (1 + 1e-12))
            self.assertLessEqual(w, (1 + math.exp(L0)) * w0 * e * (1 + 1e-12))
            a, b, c, d = (rnd.uniform(-5, 5) for _ in range(4))
            self.assertEqual(d - b < c - a, a - b < c - d)
        # The engine's outside word fades at the same rate beta*lambda near Asis.
        lam = 0.3
        tr = simulate(DEFAULTS, (0.99, 0.01, 0.99), lam, 1.0)
        t1, t2 = tr.t[len(tr.t) // 2], tr.t[-1]
        E1, E2 = tr.states[len(tr.t) // 2][1], tr.states[-1][1]
        self.assertAlmostEqual(-math.log(E2 / E1) / (t2 - t1), DEFAULTS.beta * lam, delta=0.05 * DEFAULTS.beta * lam)

    @proves("Synthesis.knot_at_iff", "Synthesis.knot_adds_nothing", "Synthesis.chain_count",
            "Synthesis.subadditive", "Synthesis.copy_free", "Synthesis.eclipse_split",
            "Synthesis.eclipse_count", "Synthesis.withdraw_reading", "Synthesis.asis_count")
    def test_counting(self):
        """Knots are read off C and E and add no state; the counting chain rule and bound; a
        copy costs nothing; an Eclipse needs exactly E minus C beyond C; withdrawal leaves
        (C, empty), which costs what C costs."""
        U = range(4)
        subsets = [frozenset(c) for r in range(5) for c in itertools.combinations(U, r)]
        rnd = random.Random(11)
        for _ in range(200):
            S = {(rnd.choice(subsets), rnd.choice(subsets)) for _ in range(rnd.randint(1, 30))}
            for C, E in S:
                for j in U:
                    self.assertEqual(sy.reading(C, E, j) == B, j in (C & E))
                    self.assertEqual(withdraw(sy.reading(C, E, j)), sy.reading(C, frozenset(), j))
            self.assertEqual(len({sy.with_knot(C, E, U) for C, E in S}), len(S))
            Cs = {C for C, _ in S}
            self.assertEqual(len(S), sum(len([p for p in S if p[0] == c]) for c in Cs))
            self.assertLessEqual(len(S), len(Cs) * len({E for _, E in S}))
            copy = {(C, C | {0}) for C, _ in S}
            self.assertEqual(len({C for C, _ in copy}), len(copy))
            ecl = {(C, C | E) for C, E in S}
            for C, E in ecl:
                self.assertEqual(E, C | (E - C))
            self.assertEqual(len({(C, E - C) for C, E in ecl}), len(ecl))
            self.assertEqual(len({(C, frozenset()) for C in Cs}), len(Cs))


class Claim003(unittest.TestCase):
    """Exact algebraic mirrors and selected trajectory checks, not proofs."""

    @proves("Claim003.critical_force_bounds", "Claim003.critical_root",
            "Claim003.upper_root_iff_subcritical")
    def test_threshold_geometry(self):
        F = Fraction
        for alpha, gamma in ((3, 1), (1, 1), (1, 3), (11, 4), (4, 11),
                             (1+F(1,10**40), 1), (1, 1+F(1,10**40))):
            for beta, delta in ((1, 4), (5, 1331), (F(3,7), F(2,9))):
                a,b,g,d = map(F, (alpha,beta,gamma,delta))
                p = Params(a,b,g,d,1)
                q = a/(a+g) if a>g else F(1,2)
                lc = d*q*(1-q)/b
                self.assertEqual(critical_force_exact(p),lc)
                self.assertTrue(0 < lc <= d/(4*b))
                self.assertTrue(F(1,2) <= q < 1)
                if a>g:
                    self.assertEqual(a*(1-q),g*q)
                    self.assertLess(lc,d/(4*b))
                else:
                    self.assertEqual(q,F(1,2))
                    self.assertLessEqual(a*(1-q),g*q)
                for v in (F(1,2),q,q+(1-q)/10**40,(1+q)/2,
                          (q+F(1,2))/2,F(99,100)):
                    lam = d*v*(1-v)/b
                    self.assertLessEqual(1-v,v)
                    self.assertEqual(d*(1-v)*v,b*lam)
                    self.assertEqual(lam<lc, v>F(1,2) and a*(1-v)<g*v)
                    self.assertEqual(threshold_relation(p,lam), (lam>lc)-(lam<lc))
                # The face-root collision and exact critical root are not
                # negative-rate distinct upper roots.
                self.assertEqual(threshold_relation(p,lc),0)

    @proves("Claim003.claim003_critical_force")
    def test_strict_composition(self):
        for a,g,v in ((3,1,Fraction(7,8)),(1,1,Fraction(3,4)),
                      (1,3,Fraction(3,4))):
            p = Params(a,1,g,4,1)
            lc = critical_force_exact(p)
            low = 4*v*(1-v)
            high = lc+Fraction(1,8)
            self.assertEqual(threshold_relation(p,low),-1)
            self.assertEqual(threshold_relation(p,high),1)
            self.assertLess(a*(1-v),g*v)
            self.assertEqual(rhs(p,(0,v,1-v),low),(0,0,0))
            self.assertEqual(rhs(p,(1,0,1),high),(0,0,0))
            self.assertEqual(rhs(p,(1,0,1),low),(0,0,0))
            # Only numerical examples; the quantified assertions are
            # provided by the combined Lean theorem.
            tr = simulate(p,(.8,.2,.8),float(high),100)
            for x,y in zip(tr.final,(1,0,1)):
                self.assertAlmostEqual(x,y,delta=1e-6)

    @proves("Claim003.critical_return_high", "Claim003.critical_lower_example",
            "Claim003.critical_equal_pair")
    def test_equality_regimes(self):
        F = Fraction
        for a,g,expected in ((3,1,F(3,4)),(1,3,F(1)),(8,8,F(1))):
            p = Params(a,1,g,4,1)
            self.assertEqual(critical_force_exact(p),expected)
            self.assertEqual(threshold_relation(p,expected),0)
        # A high-restoration equality start returns in this numerical example;
        # the universal full-derivative result is mechanically proved instead.
        tr = simulate(Params(3,1,1,4,1),(.8,.2,.8),.75,100)
        for x,y in zip(tr.final,(1,0,1)):
            self.assertAlmostEqual(x,y,delta=1e-6)
        c,e,a = F(1,100),F(3,5),F(2,5)
        self.assertTrue(all(0<x<1 for x in (c,e,a)))
        for s in (F(0),F(1),F(10**20)):
            q = 1/(10+4*s)
            starts=((q*q,F(1,2)-q,F(1,2)+q),(q*q,F(1,2)+q,F(1,2)-q))
            self.assertTrue(all(0<x<1 for start in starts for x in start))
            self.assertNotEqual(*starts)
            self.assertEqual(starts[0][0],starts[1][0])


class Claim003Sharp(unittest.TestCase):
    """Algebraic witnesses for sharpness; simulations are illustrations only."""

    @proves("Claim003Sharp.subcritical_counterexample")
    def test_subcritical_counterexample(self):
        F = Fraction
        for alpha, gamma in ((3,1),(1,1),(1,3),(11,4),(4,11),
                             (1+F(1,10**40),1),(1,1+F(1,10**40))):
            p = Params(alpha,1,gamma,4,1)
            q = max(F(1,2),F(alpha)/(alpha+gamma))
            for n in (1,4,12,40):
                v = q+(1-q)/10**n
                lam = 4*v*(1-v)
                self.assertEqual(threshold_relation(p,lam),-1)
                self.assertLess(alpha*(1-v),gamma*v)
                b,d,R,rate = Claim002._vanature_constants(p,v)
                c = min(d*R/2,F(1,2))
                self.assertTrue(0<c<1 and 0<v<1 and 0<1-v<1)
                self.assertGreater(rate,0)
                self.assertLess(c,d*R)
        # Selected finite numerical trajectories only: not an exact limit
        # proof, and displayed cube membership can result from clipping.
        for alpha,gamma,v in ((3,1,F(7,8)),(1,1,F(3,4)),(1,3,F(3,4))):
            p = Params(alpha,1,gamma,4,1)
            b,d,R,rate = Claim002._vanature_constants(p,v)
            c = min(d*R/2,F(1,2))
            tr = simulate(p,(float(c),float(v),float(1-v)),float(4*v*(1-v)),300)
            for x,y in zip(tr.final,(0,float(v),float(1-v))):
                self.assertAlmostEqual(x,y,delta=2e-7)
            self.assertLess(tr.final[0],.5)

    @proves("Claim003Sharp.guaranteed_force_bounds", "Claim003Sharp.critical_force_sharp")
    def test_sharp_lower_bound(self):
        F = Fraction
        for alpha,gamma in ((3,1),(1,1),(1,3),(11,4),(4,11)):
            for beta,delta in ((1,4),(5,1331),(7,19)):
                p = Params(alpha,beta,gamma,delta,1)
                lc = critical_force_exact(p)
                self.assertGreater(lc,0)
                self.assertEqual(threshold_relation(p,lc+1),1)
                for gap in (lc/2,F(1,10**6),F(1,10**40)):
                    self.assertEqual(threshold_relation(p,lc+gap),1)
                    if 0<lc-gap:
                        self.assertEqual(threshold_relation(p,lc-gap),-1)
                    # Every proposed greater lower bound b has an interior
                    # witness m in the guaranteed open ray strictly below b.
                    b = lc+gap
                    m = (lc+b)/2
                    self.assertTrue(lc<m<b)
                    self.assertEqual(threshold_relation(p,m),1)
                # Equality is deliberately not classified by the infimum test.
                self.assertEqual(threshold_relation(p,lc),0)


class Claim003Endpoint(unittest.TestCase):
    """Exact threshold arithmetic and finite examples, not set membership proofs."""

    @proves("Claim003Endpoint.high_closed")
    def test_high_closed(self):
        F = Fraction
        for alpha,gamma in ((3,1),(11,4),(1+F(1,10**40),1)):
            for beta,delta in ((1,4),(5,1331),(7,19)):
                p = Params(alpha,beta,gamma,delta,1)
                lc = critical_force_exact(p)
                q = F(alpha)/(alpha+gamma)
                self.assertGreater(lc,0)
                self.assertTrue(F(1,2)<q<1)
                self.assertEqual(delta*q*(1-q),beta*lc)
                self.assertEqual(alpha*(1-q),gamma*q)
                self.assertEqual(threshold_relation(p,lc),0)
                self.assertEqual(threshold_relation(p,lc+F(1,10**40)),1)
                self.assertEqual(threshold_relation(p,lc-lc/10**40),-1)
        # Exact scalar example of the representative construction. The old
        # negative-time values are deliberately discontinuous at zero.
        f = lambda t: 7 if t<0 else F(1,3)+2*t+t*t
        g = lambda t: f(0)+2*t if t<0 else f(t)
        for h in (F(1,2),F(1,10**10),F(1,10**40)):
            self.assertEqual(g(h),f(h))
            self.assertEqual((g(-h)-g(0))/(-h),2)
            self.assertEqual((g(h)-g(0))/h,2+h)
            self.assertNotEqual(g(-h),f(-h))
        self.assertEqual(g(0),f(0))
        # Numerical illustration at one critical force; does not establish
        # every-path convergence or the endpoint conversion.
        tr = simulate(Params(3,1,1,4,1),(.8,.2,.8),.75,100)
        for x,y in zip(tr.final,(1,0,1)):
            self.assertAlmostEqual(x,y,delta=1e-6)

    @proves("Claim003Endpoint.low_open", "Claim003Endpoint.equal_open")
    def test_open_examples(self):
        F = Fraction
        low = Params(1,1,3,4,1)
        equal = Params(8,1,8,4,1)
        for p in (low,equal):
            self.assertEqual(critical_force_exact(p),1)
            self.assertEqual(threshold_relation(p,F(1)),0)
            self.assertEqual(threshold_relation(p,F(1)+F(1,10**40)),1)
        q = F(1,10)
        low_start = (F(1,100),F(3,5),F(2,5))
        equal_start = (q*q,F(1,2)+q,F(1,2)-q)
        self.assertEqual(low_start,equal_start)
        for p,start in ((low,low_start),(equal,equal_start)):
            self.assertTrue(all(0<x<1 for x in start))
            # A finite illustration at the fixed example, not a certificate
            # of an asymptotic conclusion or a claim about other parameters.
            tr = simulate(p,tuple(map(float,start)),1.,200)
            self.assertLess(tr.final[0],.01)
            self.assertLess(tr.final[0],.5)


class LeanCoverage(unittest.TestCase):
    """Every theorem in lean/ has a check here, and every check names a real theorem."""

    def theorems(self) -> set[str]:
        found = set()
        for f in sorted(LEAN.glob("*.lean")):
            for name in re.findall(r"^\s*(?:public(?:[ \t]+|/-[^\n]*?-/)+)?(?:theorem|lemma)(?:[ \t]+|/-[^\n]*?-/)+([^\s(:{\[]+)", f.read_text(encoding="utf-8"), re.M):
                found.add(f"{f.stem}.{name}")
        return found

    def test_every_theorem_has_a_check(self):
        theorems = self.theorems()
        self.assertTrue(theorems, "no theorems found in lean/")
        missing = sorted(theorems - set(PROVED))
        self.assertFalse(missing, f"these Lean theorems have no Python check yet: {missing}")

    def test_every_check_names_a_theorem(self):
        stale = sorted(set(PROVED) - self.theorems())
        self.assertFalse(stale, f"these checks name theorems that are not in lean/: {stale}")

    def test_annotated_checks_remain_discoverable(self):
        # Keep the updater's own lightweight gate independent of the CI
        # verifier. Registration alone cannot establish test discovery.
        def each(suite):
            for test in suite:
                if isinstance(test, unittest.TestSuite):
                    yield from each(test)
                else:
                    yield test

        loader = unittest.TestLoader()
        suite = loader.loadTestsFromModule(sys.modules[__name__])
        self.assertFalse(loader.errors)
        methods = {getattr(type(test), test._testMethodName) for test in each(suite)
                   if not getattr(type(test), "__unittest_skip__", False)
                   and not getattr(getattr(type(test), test._testMethodName), "__unittest_skip__", False)}
        missing = sorted(tag for tag, fn in PROVED_FUNCTIONS.items() if fn not in methods)
        self.assertFalse(missing, f"annotated checks no longer discoverable: {missing}")

    def test_readme_lists_every_theorem(self):
        readme = (LEAN / "README.md").read_text(encoding="utf-8")
        missing = sorted(t for t in self.theorems() if f"`{t.split('.', 1)[1]}`" not in readme)
        self.assertFalse(missing, f"lean/README.md does not list: {missing}")




class EqualCritical(unittest.TestCase):
    """Step 4.4 analytical mirrors: finite checks, not proof of convergence."""

    @proves("Threshold.equal_critical_charpoly")
    def test_double_zero_factor(self):
        f = Fraction
        for a, delta, eta in product((f(1, 3), f(1), f(8)), repeat=3):
            J = [[0, 0, 0], [0, -delta/4, -delta/4], [eta, -eta, -eta]]
            for z in (f(-7, 3), f(-1), f(0), f(1, 2), f(3), -delta/4-eta):
                M = [[J[i][j] - (z if i == j else 0) for j in range(3)] for i in range(3)]
                self.assertEqual(det3(M), -z*z*(z+delta/4+eta))
            numerical = jacobian(Params(float(a), 1, float(a), float(delta), float(eta)),
                                 (0, .5, .5), float(delta/4))
            for i, j in product(range(3), repeat=2):
                self.assertAlmostEqual(numerical[i][j], float(J[i][j]), delta=1e-5)

    @proves("Threshold.equal_decay_envelope")
    def test_moving_wall_inequalities(self):
        f = Fraction
        p = Params(8, 1, 8, 4, 1)
        for s in range(100):
            q = 1/f(10+4*s)
            e, m, r = f(1,2)-q, f(1,2)-q+q*q/2, q*q/4
            self.assertLess(r, 1-4*m*(1-e))
            self.assertLess(r*m, m-e)
            for x in (f(1,100), f(1,4), f(1,2), f(1)):
                E, A = e*x, 1-m*x
                # Worst case at each touched wall.
                _, de, da = rhs(p, (f(0), E, A), 1)
                self.assertLess(de, -r*E)
                self.assertGreater(da, r*m*x)
            C,E,A = q*q, f(1,2)+q, f(1,2)-q
            dc,de,da = rhs(p, (C,E,A), 1)
            self.assertLess(dc, -8*q**3)
            self.assertGreater(de, -4*q*q)
            self.assertLess(da, 4*q*q)

    @proves("Threshold.equal_critical_region", "Threshold.equal_critical_nonreturn",
            "Threshold.equal_critical_return", "Threshold.equal_critical_paired_paths")
    def test_paired_forward_paths(self):
        p = Params(8, 1, 8, 4, 1)
        self.assertEqual(lambda_c(p), 1)
        for s in (0, 5, 20):
            q = 1/(10+4*s)
            away = simulate(p, (q*q, .5+q, .5-q), 1, 4000, rtol=1e-11)
            home = simulate(p, (q*q, .5-q, .5+q), 1, 4000, rtol=1e-11)
            for t, (c,e,a) in zip(away.t, away.states):
                wall = 1/(10+4*(t+s))
                self.assertGreater(c, 0)
                self.assertLessEqual(c, wall*wall+1e-10)
                self.assertGreaterEqual(e, .5+wall-1e-9)
                self.assertLessEqual(a, .5-wall+1e-9)
            e0, m, r = .5-q, .5-q+q*q/2, q*q/4
            for t, (_,e,a) in zip(home.t, home.states):
                self.assertLessEqual(e, e0*math.exp(-r*t)+1e-9)
                self.assertGreaterEqual(a, 1-m*math.exp(-r*t)-1e-9)
            self.assertLess(away.states[-1][0], 1e-20)
            for actual, limit in zip(home.states[-1], (1,0,1)):
                self.assertAlmostEqual(actual, limit, delta=1e-8)


    @proves("Threshold.equal_critical_kernel")
    def test_defective_double_zero_kernel(self):
        f = Fraction
        for delta, eta in product((f(1, 3), f(1), f(8)), repeat=2):
            J = [[0, 0, 0], [0, -delta/4, -delta/4], [eta, -eta, -eta]]
            for v in product((f(-2), f(-1, 2), f(0), f(1, 2), f(2)), repeat=3):
                jv = tuple(sum(a*b for a,b in zip(row, v)) for row in J)
                self.assertEqual(jv == (0,0,0), v[0] == 0 and v[1] == -v[2])
            # A nonzero 2x2 minor makes the kernel dimension exactly one.
            self.assertNotEqual(J[1][0]*J[2][1]-J[1][1]*J[2][0], 0)

    @proves("Threshold.equal_critical_quartic")
    def test_quartic_upper_bound(self):
        p = Params(8, 1, 8, 4, 1)
        f = Fraction
        for s,t in product((0, 5, 20, 100, 10**100), (0, 1, 10, 4000)):
            d = f(10+4*(s+t))
            q = 1/d
            c,e,a = q*q, f(1,2)+q, f(1,2)-q
            dc,_,_ = rhs(p, (c,e,a), 1)
            self.assertLessEqual(dc*d**4+16*c*d**3, 0)
            quartic = f((10+4*s)**2)/d**4
            self.assertLessEqual(quartic, q*q)
        for s in (0, 5, 20, 100):
            q = 1/(10+4*s)
            tr = simulate(p, (q*q,.5+q,.5-q), 1, 4000, rtol=1e-11)
            for t, (c,_,_) in zip(tr.t, tr.states):
                bound = (10+4*s)**2/(10+4*(s+t))**4
                self.assertGreater(c, 0)
                self.assertLessEqual(c, bound*(1+1e-7))

    @proves("Threshold.equal_critical_dissipation", "Threshold.equal_critical_square_decay",
            "Threshold.equal_critical_vanature")
    def test_nonreturn_full_limit_dissipation(self):
        f = Fraction
        p = Params(8, 1, 8, 4, 1)
        vals = (f(0), f(1,100), f(1,4), f(1,2))
        for x,y in product(vals, repeat=2):
            e,a = f(1,2)+x, f(1,2)-y
            for c in (f(0), e/2, e):
                # Evaluate the polynomial branch exactly; the engine uses a
                # floating zero in max at equality, so compare it separately.
                de = -e+4*(1-a)*(1-e)*e
                da = 1-max(e-c, f(0))-a
                _, de_num, da_num = rhs(p, (c,e,a), 1)
                self.assertAlmostEqual(de_num, float(de), delta=1e-12)
                self.assertAlmostEqual(da_num, float(da), delta=1e-12)
                V = x+y+y*y
                self.assertEqual(de-da, -c-4*(1-a)*x*x)
                self.assertGreaterEqual(V, max(x,y))
                self.assertLessEqual(de-da-2*y*da, -V*V/8)
        # Exact scalar example with V' = -V^2/8 and V(0)=1.
        for t in (0, 1, 8, 80, 8000):
            v = f(8)/(8+t)
            self.assertEqual(-f(8)/(8+t)**2, -v*v/8)
        for s in (0, 5, 20, 100):
            q = 1/(10+4*s)
            tr = simulate(p, (q*q,.5+q,.5-q), 1, 4000, rtol=1e-11)
            v = [(e-.5)+(.5-a)+(.5-a)**2 for _,e,a in tr.states]
            self.assertTrue(all(b <= a+1e-9 for a,b in zip(v, v[1:])))
            c,e,a = tr.states[-1]
            self.assertLess(c, 1e-14)
            self.assertAlmostEqual(e, .5, delta=1e-3)
            self.assertAlmostEqual(a, .5, delta=1e-3)

    @proves("Threshold.equal_critical_unstable")
    def test_fixed_neighborhood_escape(self):
        p = Params(8, 1, 8, 4, 1)
        self.assertEqual(rhs(p, (0, .5, .5), 1), (0,0,0))
        # Exact closeness for arbitrarily small sample radii; float simulation
        # is used only for three representable starts, not the universal claim.
        for eps in (Fraction(1,10), Fraction(1,100), Fraction(1,10**100)):
            s = 1/eps
            q = 1/(10+4*s)
            self.assertTrue(0 < q*q <= q < eps)
        for s in (0, 5, 20):
            q = 1/(10+4*s)
            tr = simulate(p, (q*q,.5-q,.5+q), 1, 4000, rtol=1e-11)
            self.assertTrue(all(0 <= x <= 1 for state in tr.states for x in state))
            self.assertTrue(any(c > .5 for c,_,_ in tr.states))


    @proves("Threshold.asymptotic_deriv_average", "Threshold.asymptotic_envelope_limit")
    def test_asymptotic_scalar_comparisons(self):
        f = Fraction
        # Exact finite-time mirrors, not attempts to verify limits by sampling.
        for l,t in product((f(-3), f(0), f(1,2), f(5)), (f(1,7), f(1), f(10), f(10**15))):
            g = l*t+t/(1+t)
            gp = l+1/(1+t)**2
            self.assertEqual(g/t-l, 1/(1+t))
            self.assertEqual(gp-l, 1/(1+t)**2)
            m = 1/(1+t)
            mp = -1/(1+t)**2
            fp = mp/2
            self.assertLessEqual(mp, -abs(fp))
            self.assertGreaterEqual(fp-mp, 0)
            self.assertLessEqual(fp+mp, 0)

    @proves("Threshold.equal_critical_normalized_rates", "Threshold.equal_critical_asymptotics")
    def test_critical_asymptotic_inequalities(self):
        f = Fraction
        for s,t in product((0, f(1,7), 5, 20, 100), (0, f(1,11), 1, 10, 100, 10000)):
            d = 10+4*s
            q = 1/f(10+4*(t+s))
            vals = [q+(f(1,2)-q)*f(i,8) for i in range(9)]
            for x,y in product(vals, repeat=2):
                if y < x:
                    continue
                for m in (f(1,10000), f(1,3), f(1)):
                    c = m*min(q*q,d*d*q**4)
                    e,a = f(1,2)+x,f(1,2)-y
                    H,Z,V = x+y,y-x,x+y+y*y
                    P = (2+4*y)*x*x
                    dc = 8*a*c*(1-c)-8*e*c
                    xp = -e+4*(1-a)*(1-e)*e
                    yp = -(1-max(e-c,f(0))-a)
                    hp,zp = xp+yp,yp-xp
                    vp = hp+2*y*yp
                    self.assertEqual(dc,c*(-8*H-8*a*c))
                    self.assertEqual(xp,y-x-P)
                    self.assertEqual(yp,x-y-c)
                    self.assertEqual(hp,-P-c)
                    self.assertEqual(zp,-2*Z+P-c)
                    self.assertLessEqual(vp,-V*V/8)
                    self.assertGreaterEqual(P,c)
                    self.assertLessEqual(yp,-Z)
                    r = Z/H
                    rp = (zp*H-Z*hp)/(H*H)
                    self.assertEqual(rp,-2*r+(1+r)*P/H+(r-1)*c/H)
                    self.assertLessEqual(rp,-2*r+8*H)
                    self.assertLessEqual(c/H**2,d*d*H*H/16)
                    fp = dc/c-16*hp/H
                    self.assertEqual(fp,-16*Z+8*Z*Z/H+64*y*x*x/H+16*c/H-8*a*c)
                    B = 64+f(3,2)*d*d
                    self.assertLessEqual(abs(fp),24*Z+B*H*H)
                    self.assertLessEqual(24*yp+8*B*vp,-abs(fp))


if __name__ == "__main__":
    unittest.main()
