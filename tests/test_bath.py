"""Bath: several speakers hearing each other."""

import unittest

from objectiva.bath import Bath, about
from objectiva.lexomorph import Lexomorph
from objectiva.text import read_clauses


def states(lx):
    return {a: c.state for a, c in lx.cells.items()}


class Routing(unittest.TestCase):
    def test_who_a_clause_is_about(self):
        texts = {"I am kind": "i", "they say I am not": "i", "you are not kind": "you",
                 "I think you are kind": "you", "you say I am cruel": "i", "we are kind": "we",
                 "nothing is certain": "all", "you must be what I am": "you", "I will be what I am": "i"}
        for text, who in texts.items():
            self.assertEqual(about(read_clauses(text)[0]), who, text)

    def test_alone_a_speaker_is_a_lone_lexomorph(self):
        text = "I am kind, but they say I am not. You are not strong. We are brave. Nothing is certain."
        bath, lone = Bath(), Lexomorph("a")
        bath.say("a", text)
        lone.say(text)
        self.assertEqual(states(bath.speakers["a"]), states(lone))

    def test_words_about_you_reach_only_the_one_addressed(self):
        bath = Bath()
        bath.say("a", "I am kind. You are not kind.", to="b")
        self.assertEqual(set(bath.speakers["a"].cells), {"kind"})
        self.assertEqual(repr(bath.speakers["a"].cells["kind"].verdict), "t")
        self.assertEqual(repr(bath.speakers["b"].cells["kind"].verdict), "f")

    def test_anothers_word_is_exature_however_framed(self):
        bath = Bath()
        heard = bath.say("a", "I think you are kind.", to="b")
        self.assertEqual(heard["b"][0].axiom, "exature")

    def test_imposed_identity_lands_on_the_one_addressed(self):
        bath = Bath()
        bath.say("a", "You must be what I am.", to="b")
        C, E, _ = bath.speakers["b"].cells["self"].state
        self.assertLess(C, E)
        self.assertNotIn("self", bath.speakers["a"].cells)


class Ambiture(unittest.TestCase):
    def test_we_links_permanently(self):
        bath = Bath()
        bath.say("a", "We are kind.", to="b")
        self.assertEqual(bath.linked("kind"), [("a", "b")])
        bath.say("c", "You are not kind.", to="a")
        self.assertEqual(repr(bath.speakers["b"].cells["kind"].verdict), "b")
        self.assertEqual(bath.speakers["a"].cells["kind"].state, bath.speakers["b"].cells["kind"].state)
        self.assertNotIn("kind", bath.speakers["c"].cells)

    def test_links_are_per_attribute_and_chain(self):
        bath = Bath()
        bath.say("a", "We are kind.", to="b")
        bath.say("b", "We are kind.", to="c")
        bath.say("a", "We are brave.", to="d")
        bath.say("x", "You are not kind. You are not brave.", to="c")
        self.assertEqual(repr(bath.speakers["a"].cells["kind"].verdict), "b")
        self.assertEqual(repr(bath.speakers["d"].cells["brave"].verdict), "t")

    def test_negated_we_does_not_link(self):
        bath = Bath()
        bath.say("a", "We are not kind.", to="b")
        self.assertEqual(bath.linked("kind"), [])


class Omniture(unittest.TestCase):
    def test_everyone_in_the_bath_hears_it(self):
        bath = Bath()
        bath.say("a", "I am kind.")
        bath.say("b", "I am brave.")
        bath.say("c", "Nothing is certain.")
        self.assertEqual(repr(bath.speakers["a"].cells["kind"].verdict), "b")
        self.assertEqual(repr(bath.speakers["b"].cells["brave"].verdict), "b")


class Dynamics(unittest.TestCase):
    def test_withdrawn_contradiction_resolves_for_the_one_told(self):
        bath = Bath(lam=0.5)
        bath.say("a", "I am kind.")
        bath.say("b", "You are not kind.", to="a")
        bath.live(400.0)
        self.assertEqual(bath.outcomes()["a"], {"kind": "asis"})


if __name__ == "__main__":
    unittest.main()


class Forces(unittest.TestCase):
    def test_god_restates_every_held_self_description(self):
        bath = Bath()
        bath.say("a", "I am kind. I am not real.")
        bath.say("b", "I am brave.")
        C = bath.speakers["a"].cells["kind"].state[0]
        self.assertEqual(bath.invoke_god(), {"a": ["kind"], "b": ["brave"]})
        self.assertGreater(bath.speakers["a"].cells["kind"].state[0], C)
        self.assertEqual(bath.speakers["a"].cells["real"].state[0], 0.0)

    def test_demon_negates_every_attribute_from_outside(self):
        bath = Bath()
        bath.say("a", "I am kind.")
        bath.say("b", "We are brave.")
        bath.invoke_demon()
        for name, attr in (("a", "kind"), ("b", "brave")):
            self.assertEqual(repr(bath.speakers[name].cells[attr].verdict), "b")
        self.assertEqual(bath.speakers["a"].trace[-1].axiom, "exature")

    def test_god_keeps_a_self_alive_under_demon(self):
        # Weak self-drive, as in the rehearsal test: Demon alone wins, God with it does not.
        from objectiva.dynamics import Params
        p = Params(0.7, 1.0, 1.0, 7.0, 1.0)
        baths = {}
        for with_god in (False, True):
            bath = Bath(p, 0.01)
            bath.say("a", "I am kind. I am kind.")
            bath.invoke_demon()
            for _ in range(40):
                if with_god:
                    bath.invoke_god()
                bath.live(0.5)
            bath.live(300.0)
            baths[with_god] = bath.speakers["a"].cells["kind"].state[0]
        self.assertLess(baths[False], 0.05)
        self.assertGreater(baths[True], 0.95)
