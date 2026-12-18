import unittest

from objectiva.caption import caption_request, captions, loci


def one(text):
    caps = captions(text)
    assert len(caps) == 1, caps
    return caps[0]


class EssayExamples(unittest.TestCase):
    """The worked examples in the appendix of "An Existential Theory of What We Are"."""

    def test_asis_anchor(self):
        c = one("I will be what I am")
        self.assertEqual((c.verdict, c.function, c.whose_i, c.exact), ("t", "confirms", "asserting", "exact"))
        self.assertEqual(c.gloss, "Being, intending itself")
        self.assertEqual(c.confidence, "moderate")

    def test_question_invites(self):
        c = one("What am I?")
        self.assertEqual((c.verdict, c.function, c.confidence), ("n", "invites", "high"))

    def test_eclipse_overwrites(self):
        c = one("You are what I say to be")
        self.assertEqual((c.verdict, c.function, c.whose_i, c.confidence), ("b", "overwrites", "asserting", "high"))

    def test_knot_binds_by_sound(self):
        c = one("I knot you")
        self.assertEqual((c.verdict, c.function, c.exact), ("b", "binds", "loose"))
        self.assertEqual([a for _, a in c.loci], ["candature", "vanature", "exature"])

    def test_we_binds(self):
        c = one("We will be what we are")
        self.assertEqual((c.verdict, c.function), ("t", "binds"))

    def test_shared_what_conveys(self):
        self.assertEqual(one("You must be what I am").function, "conveys")


class Readings(unittest.TestCase):
    def test_refusal_draws_an_edge(self):
        c = one("I am not cruel")
        self.assertEqual((c.verdict, c.function), ("f", "refuses"))

    def test_reported_speech_is_quoting(self):
        c = one("They say I am kind")
        self.assertEqual(c.whose_i, "quoting")
        self.assertNotEqual(c.confidence, "high")

    def test_every_caption_has_another_reading(self):
        for c in captions("I am kind. You are not brave. We are tired. I am no longer afraid. God Object, Man Subject"):
            self.assertTrue(c.also and c.gloss and c.confidence in ("high", "moderate", "low"))

    def test_turns_carry_the_speaker(self):
        caps = captions("Ana: I am kind\nBo: you are not")
        self.assertEqual([c.speaker for c in caps], ["Ana", "Bo"])

    def test_two_word_entries(self):
        self.assertEqual(loci("it will be"), [("it", "omniture"), ("will", "omniture"), ("be", "omniture")])
        self.assertEqual(loci("I"), [("I", "candature")])
        self.assertEqual(loci("I won’t be"), [("I", "candature"), ("won’t", "vanature"), ("be", "vanature")])

    def test_request(self):
        out = caption_request({"text": "I am kind"})
        self.assertEqual(out["captions"][0]["function"], "confirms")
        with self.assertRaises(ValueError):
            caption_request({"text": "  "})


if __name__ == "__main__":
    unittest.main()


class ReadLikeAConversation(unittest.TestCase):
    """Read speech reads a turn the way step 1 reads a Conversation, so the two never disagree."""

    def test_used_to_be_is_a_past_self(self):
        c = one("Sam: I used to be good.")
        self.assertEqual((c.verdict, c.gloss, c.speaker), ("f", "A past self, “good”, still marked", "Sam"))

    def test_hedges_and_lead_ins_are_not_part_of_the_word(self):
        c = one("Honestly I think I am a decent writer.")
        self.assertIn("“decent writer”", c.gloss)
        self.assertEqual(c.whose_i, "asserting")

    def test_words_around_a_claim_claim_nothing(self):
        c = one("Riley: No offense, but you are not a good writer.")
        self.assertEqual((c.verdict, c.text), ("f", "you are not a good writer"))
