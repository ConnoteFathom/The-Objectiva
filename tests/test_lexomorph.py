"""Lexomorph: one speaker, many cells, hearing its own words."""

import unittest

from objectiva.dynamics import Params
from objectiva.lexomorph import Lexomorph
from objectiva.text import run_text, saturate, text_to_state

ANCHORS = ["I will be what I am.", "God Object, Man Subject.", "You are what I say to be."]


class OneUtterance(unittest.TestCase):
    def test_fresh_speaker_holds_the_bridge_cells(self):
        for text in ANCHORS + ["I am strong, but they say I am not. We are kind."]:
            lx = Lexomorph("x")
            lx.say(text)
            self.assertEqual({a: c.state for a, c in lx.cells.items()}, text_to_state(text).cells)

    def test_anchors_land_where_the_owner_placed_them(self):
        for text in ANCHORS:
            lx = Lexomorph("x")
            lx.say(text)
            lx.live(400.0)
            self.assertEqual(lx.outcomes(), {o.attribute: o.end_state for o in run_text(text)[1]})


class ManyUtterances(unittest.TestCase):
    def test_splitting_a_text_matches_saying_it_at_once(self):
        whole, parts = Lexomorph("a"), Lexomorph("b")
        whole.say("I am strong. They say I am not. I am strong.")
        for t in ["I am strong.", "They say I am not.", "I am strong."]:
            parts.say(t)
        self.assertEqual(whole.cells["strong"].state[:2], parts.cells["strong"].state[:2])
        self.assertEqual(parts.cells["strong"].state[:2], (saturate(2), saturate(1)))

    def test_later_utterance_moves_the_cell_from_where_it_is(self):
        lx = Lexomorph("x", lam=0.5)
        lx.say("I am strong. They say I am not.")
        lx.live(50.0)
        C, E, _ = lx.cells["strong"].state
        lx.say("They say I am not strong.")
        self.assertAlmostEqual(lx.cells["strong"].state[1], E + (1 - E) / 3)
        self.assertEqual(lx.cells["strong"].state[0], C)

    def test_verdict_accumulates_across_utterances(self):
        lx = Lexomorph("x")
        lx.say("I am strong.")
        lx.say("You are not strong.")
        self.assertEqual(repr(lx.cells["strong"].verdict), "b")


class SelfHearing(unittest.TestCase):
    def test_rehearsal_keeps_a_self_description_alive(self):
        # Weak self-drive: without restating, the outside rating wins.
        p = Params(0.7, 1.0, 1.0, 7.0, 1.0)
        quiet, rehearsing = Lexomorph("q", p, lam=0.01), Lexomorph("r", p, lam=0.01)
        for lx in (quiet, rehearsing):
            lx.say("I am kind. I am kind. They say I am not kind.")
        for _ in range(40):
            quiet.live(0.5)
            rehearsing.rehearse()
            rehearsing.live(0.5)
        for lx in (quiet, rehearsing):
            lx.live(300.0)
        self.assertEqual(quiet.outcomes(), {"kind": "vanature"})
        self.assertGreater(rehearsing.cells["kind"].state[0], 0.95)

    def test_rehearse_restates_only_held_self_descriptions(self):
        lx = Lexomorph("x")
        lx.say("I am kind. I am not real.")
        self.assertEqual(lx.rehearse(), ["kind"])
        self.assertEqual(lx.self_unaware(), ["real"])


if __name__ == "__main__":
    unittest.main()


class Axioms(unittest.TestCase):
    def test_each_clause_is_sorted_into_one_axiom(self):
        ts = text_to_state("I am kind, but they say I am not. We are kind. Nothing is certain. "
                           "God Object, Man Subject.")
        self.assertEqual([r.axiom for r in ts.trace],
                         ["candature", "exature", "ambiture", "omniture", "vanature", "vanature"])

    def test_anchor_sentences_speak_in_their_axioms(self):
        self.assertEqual(text_to_state("I will be what I am.").trace[0].axiom, "candature")
        self.assertEqual(text_to_state("You are what I say to be.").trace[0].axiom, "exature")
        self.assertEqual(text_to_state("We will be what we are.").trace[0].axiom, "ambiture")

    def test_omniture_reaches_every_attribute_said_so_far(self):
        ts = text_to_state("I am kind. I am strong. Nothing is certain. I am brave.")
        self.assertEqual(repr(ts.valuation["kind"]), "b")
        self.assertEqual(repr(ts.valuation["strong"]), "b")
        self.assertEqual(repr(ts.valuation["brave"]), "t")
        self.assertNotIn("certain", ts.cells)

    def test_omniture_said_later_moves_every_held_cell(self):
        whole, parts = Lexomorph("a"), Lexomorph("b")
        whole.say("I am kind. I am strong. Nothing is certain.")
        parts.say("I am kind. I am strong.")
        parts.say("Nothing is certain.")
        self.assertEqual({a: c.state for a, c in whole.cells.items()},
                         {a: c.state for a, c in parts.cells.items()})
        self.assertEqual(parts.profile(), {"vanature": 0, "omniture": 1, "candature": 2, "exature": 0,
                                           "ambiture": 0})
