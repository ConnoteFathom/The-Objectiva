"""Theorem 1 (Step 2) and the operator definitions of Step 1, Section 2."""

import random
import unittest
from itertools import product

from objectiva.logic import (
    B, F, N, T, VERDICTS, And, Atom, Not, Valuation, ambiture, entails, entangle, evaluate,
    exonegalysis_limit, is_eclipse, knot_operator, state_valuation, withdraw,
)


class VerdictAlgebra(unittest.TestCase):
    def test_knot_negation(self):
        self.assertEqual((~N, ~T, ~F, ~B), (N, F, T, B))

    def test_entanglement_laws(self):
        for u, w, z in product(VERDICTS, repeat=3):
            self.assertEqual(entangle(u, w), entangle(w, u))
            self.assertEqual(entangle(entangle(u, w), z), entangle(u, entangle(w, z)))
            self.assertEqual(entangle(u, u), u)
            self.assertEqual(entangle(u, N), u)
            self.assertTrue(u <= entangle(u, w))
        self.assertEqual(entangle(T, ~T), B)
        self.assertEqual(entangle(B, ~B), B)

    def test_negation_preserves_order(self):
        for u, w in product(VERDICTS, repeat=2):
            if u <= w:
                self.assertTrue(~u <= ~w)

    def test_withdrawal_lowers_order(self):
        for u in VERDICTS:
            self.assertTrue(withdraw(u) <= u)
        self.assertEqual(withdraw(B), T)

    def test_ambiture_idempotent(self):
        for u in VERDICTS:
            self.assertEqual(ambiture(u, u), u)


class KnotOperator(unittest.TestCase):
    def test_regions(self):
        v = knot_operator({1, 2}, {2, 3})
        self.assertEqual((v[1], v[2], v[3], v[4]), (T, B, F, N))
        self.assertEqual(v.knot_set(), {2})
        self.assertEqual(v.told_true(), {1, 2})

    def test_negating_s_binds_it(self):
        v = knot_operator({1, 2}, {1, 2})
        self.assertEqual(v.knot_set(), {1, 2})

    def test_vanature_only_from_empty(self):
        self.assertTrue(knot_operator(set(), {1}).told_true() == set())
        self.assertTrue(knot_operator({1}, {1}).told_true() == {1})


class Theorem1(unittest.TestCase):
    def test_a_non_explosion(self):
        p, q = Atom("p"), Atom("q")
        self.assertFalse(entails([p, Not(p)], q))

    def test_b_contradiction_is_knot(self):
        chi = Atom("x")
        for u in VERDICTS:
            v = Valuation({"x": u})
            self.assertEqual(evaluate(And(chi, Not(chi)), v).designated, u == B)
        C, E = {1, 2}, {2, 3}
        v = state_valuation(C, E)
        knotted = {x for x in {1, 2, 3, 4} if evaluate(And(Atom(x), Not(Atom(x))), v).designated}
        self.assertEqual(knotted, C & E)

    def test_c_resolution_to_asis(self):
        C, E = {1, 2}, {1, 2, 3}
        self.assertTrue(is_eclipse(C, E))
        C_lim, E_lim, v = exonegalysis_limit(C, E)
        self.assertEqual((C_lim, E_lim), (C, set()))
        self.assertEqual(v, Valuation({1: T, 2: T}))
        self.assertEqual(v.knot_set(), set())

    def test_withdrawal_is_not_set_difference(self):
        # In an Eclipse, removing E from the knot set as a set would remove all of C.
        C, E = {1, 2}, {1, 2, 3}
        self.assertEqual(state_valuation(C, E).knot_set() - E, set())
        self.assertEqual(state_valuation(C, E).withdraw().told_true(), C)

    def test_d_permanence(self):
        rng = random.Random(7)
        xs = list(range(4))
        formulas = [Atom(0), Not(Atom(1)), And(Atom(0), Not(Atom(2))), And(Not(Atom(3)), Atom(1))]
        for _ in range(500):
            v = Valuation({x: rng.choice(VERDICTS) for x in xs})
            w = Valuation({x: rng.choice(VERDICTS) for x in xs})
            vw = v.entangle(w)
            for f in formulas:
                self.assertTrue(evaluate(f, v) <= evaluate(f, vw))


if __name__ == "__main__":
    unittest.main()
