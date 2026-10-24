"""Text-to-state bridge (option B: clause subject and negation)."""

import unittest

from objectiva.lexicon import axiom_profile
from objectiva.logic import B, F, T
from objectiva.text import run_text, saturate, text_to_state


class Lexicon(unittest.TestCase):
    def test_profile_counts_pairs_once(self):
        prof = axiom_profile("We will be what we are. It won't be.")
        self.assertEqual(prof["ambiture"], 2)
        self.assertEqual(prof["omniture"], 3)  # will be, what, it
        self.assertEqual(prof["vanature"], 1)  # won't be


class Reading(unittest.TestCase):
    def test_internal_affirmation_is_told_true(self):
        ts = text_to_state("I am strong.")
        self.assertEqual(ts.valuation["strong"], T)
        self.assertEqual(ts.cells["strong"], (0.5, 0.0, 1.0))

    def test_reported_negation_inherits_attribute_and_knots(self):
        ts = text_to_state("I am strong, but they say I am not.")
        self.assertEqual([r.source for r in ts.trace], ["internal", "external"])
        self.assertEqual(ts.valuation["strong"], B)

    def test_negation_without_assertion_is_eclipse_and_vanature(self):
        ts = text_to_state("I am not real.")
        self.assertEqual(ts.valuation["real"], F)
        C, E, A = ts.cells["real"]
        self.assertEqual(C, 0.0)
        self.assertGreater(E, C)

    def test_repetition_raises_activation(self):
        ts = text_to_state("You are not worthy. You are not worthy. I am worthy.")
        self.assertEqual(ts.cells["worthy"][:2], (saturate(1), saturate(2)))

    def test_one_cell_per_attribute(self):
        ts = text_to_state("I am kind. They say I am not clever.")
        self.assertEqual(set(ts.cells), {"kind", "clever"})


class Pipeline(unittest.TestCase):
    def test_force_decides_outcome(self):
        _, weak = run_text("I am strong, but they say I am not. I am not real.", lam=0.3)
        ends = {o.attribute: o.end_state for o in weak}
        self.assertEqual(ends, {"strong": "asis", "real": "vanature"})


if __name__ == "__main__":
    unittest.main()
