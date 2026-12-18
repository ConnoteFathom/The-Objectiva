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

    def test_contractions_keep_their_speaker(self):
        from objectiva.text import read_clauses
        cases = {"You're powerful.": ("external", "powerful", "told_true"),
                 "I'm not kind.": ("internal", "kind", "told_false"),
                 "We're fine.": ("collective", "fine", "told_true"),
                 "They're wrong.": ("external", "wrong", "told_true")}
        for text, (source, attr, record) in cases.items():
            r = read_clauses(text)[0]
            self.assertEqual((r.source, r.attribute, r.record), (source, attr, record), text)

    def test_a_modal_is_never_part_of_the_attribute(self):
        from objectiva.text import read_clauses
        cases = {"A tempest must be just that.": "tempest",
                 "I have to be kind.": "kind",
                 "We need hope.": "hope",
                 "You should not be cruel.": "cruel"}
        for text, attr in cases.items():
            self.assertEqual(read_clauses(text)[0].attribute, attr, text)

    def test_not_unlike_is_a_likeness_not_a_not(self):
        from objectiva.text import read_clauses, text_to_state
        cases = {"It's not unlike you.": ("like you", "external"),
                 "You are not unlike me.": ("like me", "external"),
                 "I am not unlike my father.": ("like my father", "internal"),
                 "It isn't unlike a storm.": ("like a storm", "internal")}
        for text, (attr, source) in cases.items():
            (r,) = read_clauses(text)
            self.assertEqual((r.attribute, r.record, r.negated, r.source), (attr, "told_true", False, source), text)
        self.assertEqual(read_clauses("I am unlike you.")[0].record, "told_true")  # a plain "unlike" is no "not"
        self.assertEqual(read_clauses("I am not unkind.")[0].record, "told_false")  # only "unlike" for now
        C, E, _ = text_to_state("We know better. It's not unlike you. We know your nature.").cells["like you"]
        self.assertEqual((C, E), (0.5, 0.0))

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


class IdentityPatterns(unittest.TestCase):
    def test_reflexive(self):
        for t in ("I will be what I am.", "We will be what we are.", "It is what it is."):
            ts = text_to_state(t)
            self.assertEqual(ts.trace[0].pattern, "reflexive")
            self.assertEqual(ts.valuation["self"], T)

    def test_imposed_starts_in_strict_eclipse(self):
        ts = text_to_state("You are what I say to be.")
        self.assertEqual(ts.trace[0].pattern, "imposed")
        C, E, _ = ts.cells["self"]
        self.assertLess(C, E)
        self.assertEqual(ts.valuation["self"], B)

    def test_subject_has_no_candature(self):
        ts = text_to_state("God Object, Man Subject")
        self.assertEqual(list(ts.cells), ["man"])
        self.assertEqual(ts.cells["man"][0], 0.0)


class Anchors(unittest.TestCase):
    """The owner's three anchor sentences, under the default constants."""

    def test_anchor_outcomes(self):
        for text, want in (("I will be what I am.", "asis"),
                           ("God Object, Man Subject", "vanature"),
                           ("You are what I say to be.", "eclipse"),
                           ("You must be what I am.", "asis")):
            _, outs = run_text(text)
            self.assertEqual([o.end_state for o in outs], [want], text)

    def test_eclipse_resolves_under_strong_force(self):
        for text in ("You are what I say to be.", "You are what they call me."):
            _, outs = run_text(text, lam=0.2)
            self.assertEqual(outs[0].end_state, "asis", text)

    def test_declaration_weighs_like_a_modal(self):
        # "what I say to be": a declaration inside the identity pattern is an imposed record with weight
        said = text_to_state("You are what I say to be.").trace[0]
        self.assertEqual((said.pattern, said.record), ("imposed", "imposed_modal"))
        plain = text_to_state("You are what I am.").trace[0]
        self.assertEqual(plain.record, "imposed")

    def test_a_modal_passes_on_a_shared_form(self):
        # "You must be what I am" (owner's reading, 2026-12-12): a form passed on and shared, not an Eclipse
        for text in ("You must be what I am.", "You should be what we are.", "I must be what you are."):
            r = text_to_state(text).trace[0]
            self.assertEqual((r.pattern, r.record, r.source, r.axiom), ("shared", "told_true", "collective", "ambiture"), text)
            self.assertEqual(text_to_state(text).valuation["self"], T)
        # a declaration still overwrites, even with a modal
        r = text_to_state("You must be what I say to be.").trace[0]
        self.assertEqual((r.pattern, r.record), ("imposed", "imposed_modal"))


class Pipeline(unittest.TestCase):
    def test_force_decides_outcome(self):
        _, weak = run_text("I am strong, but they say I am not. I am not real.", lam=0.3)
        ends = {o.attribute: o.end_state for o in weak}
        self.assertEqual(ends, {"strong": "asis", "real": "vanature"})


if __name__ == "__main__":
    unittest.main()


class ObserverFold(unittest.TestCase):
    def test_fold_counts_layers_of_reported_speech(self):
        ts = text_to_state("I am kind. They say I am not. She said he thinks I am cruel.")
        self.assertEqual([r.fold for r in ts.trace], [0, 1, 2])

    def test_fold_only_marks(self):
        once = text_to_state("I am kind. They say I am not kind.")
        twice = text_to_state("I am kind. They said she thinks I am not kind.")
        self.assertEqual(once.cells, twice.cells)
        self.assertEqual(twice.trace[1].fold, 2)
