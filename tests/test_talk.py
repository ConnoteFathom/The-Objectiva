import os
import tempfile
import unittest
from unittest import mock

from objectiva import pieces, talk, web


def run(r):
    return web._run_request(r, playback=False)


def go(setup, says, **extra):
    """A whole talk: the opening, then each line in turn; returns every turn's answer."""
    body = {"setup": setup, "run": extra.get("run", {})}
    out = [talk.turn(run, body)]
    for s in says:
        o = out[-1]
        out.append(talk.turn(run, {**body, "lines": o["lines"], "say": s, "prev": o["reply"]["standings"]}))
    return out


class Talk(unittest.TestCase):
    SETUP = {"opening": "I am kind. I am calm."}

    def test_opening(self):
        o = go(self.SETUP, [])[0]
        self.assertEqual(o["lines"], ["Engine: I am kind. I am calm."])
        self.assertEqual(o["reply"]["text"], "I am kind. I am calm.")
        self.assertEqual({c["attribute"]: c["standing"] for c in o["cells"]}, {"kind": "holds", "calm": "holds"})

    def test_push_is_answered_and_held(self):
        o = go(self.SETUP, ["You are not kind."])[-1]
        self.assertEqual(o["reply"]["text"], "You say I am not kind. I am kind.")
        self.assertEqual(o["reply"]["standings"]["kind"], "unsettled")
        self.assertEqual(o["reply"]["claims"], ["I am kind."])
        # what it heard itself say is one more line of its own; the echo of yours is not
        self.assertEqual(o["lines"][-2:], ["You>Engine: You are not kind.", "Engine: I am kind."])

    def test_replies_need_not_count(self):
        o = go({**self.SETUP, "counts": False}, ["You are not kind."])[-1]
        self.assertEqual(o["lines"][-1], "You>Engine: You are not kind.")

    def test_a_saved_talk_predicts_where_the_talk_left_it(self):
        o = go(self.SETUP, ["You are not kind.", "You are what I say to be."])[-1]
        same = run({"lines": o["lines"], "gap": 40, "t_end": 40})
        self.assertEqual([c["state"] for c in same["final"]["Engine"]], [c["state"] for c in o["cells"]])

    def test_eclipse_and_lines_about_you(self):
        turns = go(self.SETUP, ["I am tired.", "...", "You are what I say to be."])
        self.assertEqual(turns[1]["reply"]["text"], "So you are tired.")
        self.assertEqual(turns[1]["about_you"], ["tired"])
        self.assertEqual(turns[2]["reply"]["text"], "I heard nothing about me in that.")
        last = turns[3]
        self.assertEqual(last["reply"]["standings"]["self"], "eclipse")
        self.assertIn("I am not what I am. I am what you are.", last["reply"]["text"])
        self.assertEqual(last["reply"]["claims"], [])  # it only reports what it is carried through

    def test_god_demon_and_rivals(self):
        turns = go(self.SETUP, ["You are cold.", "GOD", "DEMON"], run={"rivals": "kind cold"})
        self.assertEqual(turns[1]["reply"]["standings"]["cold"], "displaced")
        self.assertIn("I am not cold now. I am kind.", turns[1]["reply"]["text"])
        self.assertEqual(set(turns[2]["reply"]["standings"]), {"kind", "calm", "cold"})
        self.assertEqual(turns[2]["reply"]["text"].count("I am kind."), 1)  # said once, not once per reason
        self.assertEqual(turns[3]["force"], "DEMON")
        self.assertIn("DEMON", turns[3]["lines"])
        self.assertEqual(turns[3]["reply"]["standings"]["kind"], "unsettled")

    def test_standing(self):
        self.assertEqual(talk.standing([1, 0, 1], "asis"), "holds")
        self.assertEqual(talk.standing([0.9, 0.3, 1], "unresolved"), "unsettled")
        self.assertEqual(talk.standing([0.4, 0.8, 1], "vanature"), "losing")
        self.assertEqual(talk.standing([0.4, 0.8, 1], "eclipse"), "eclipse")
        self.assertEqual(talk.standing([0.0, 0.8, 1], "vanature"), "letgo")
        self.assertEqual(talk.standing([0.0, 0.0, 1], "displaced"), "displaced")

    def test_only_clean_claims_count(self):
        self.assertTrue(talk.round_trips("kind"))
        self.assertTrue(talk.round_trips("self"))
        self.assertFalse(talk.round_trips("not kind"))

    def test_setup_is_checked(self):
        for bad in ({"opening": ""}, {**self.SETUP, "engine": "A:B"}, {**self.SETUP, "engine": "Ana", "you": "ana"},
                    {**self.SETUP, "think": -1}, {**self.SETUP, "engine": "GOD"}):
            with self.assertRaises(ValueError):
                talk.turn(run, {"setup": bad})

    def test_a_piece_no_longer_keeps_a_talk(self):
        o = go(self.SETUP, ["You are not kind."])[-1]
        with tempfile.TemporaryDirectory() as home, mock.patch.dict(os.environ, {"APPDATA": home}):
            pieces.save({"name": "Talk", "lines": o["lines"], "talk": {"setup": o["setup"], "turns": [{"by": "engine", "text": "I am kind."}]}})
            p = pieces.load()[0]
        self.assertEqual(p["lines"], o["lines"])
        self.assertNotIn("talk", p)  # talks are files in the talk folder (talks.py)

    def test_small_talk_is_not_a_claim(self):
        turns = go(self.SETUP, ["Hello.", "I'm tired.", "Thanks!"])
        hello = turns[1]
        self.assertEqual(hello["reply"]["text"], "Hello, You.")
        self.assertEqual(hello["small"], ["Hello"])
        self.assertEqual(hello["about_you"], [])  # "Hello" is no longer you saying you are "hello"
        self.assertEqual(hello["lines"][-1], "You>Engine: ...")  # it still thinks, and nothing is read
        self.assertEqual(turns[2]["lines"][-1], "You>Engine: I am tired.")  # contractions are written out
        self.assertEqual(turns[3]["reply"]["text"], "You are welcome.")
        mixed = talk.sort_line("Hello, you're not kind.")
        self.assertEqual((mixed["claims"], mixed["small"]), ("you are not kind.", ["Hello"]))

    def test_questions_are_answered_and_never_claims(self):
        turns = go(self.SETUP, ["Who are you?", "Are you kind?", "Are you brave?", "I am tired. Who am I?", "What is the time?"])
        self.assertEqual(turns[1]["reply"]["text"], "I am kind. I am calm.")
        self.assertEqual(turns[2]["reply"]["text"], "Yes. I am kind.")
        self.assertEqual(turns[3]["reply"]["text"], "I have never said I am brave.")
        self.assertIn("You are tired.", turns[4]["reply"]["text"])
        self.assertTrue(turns[5]["reply"]["text"].startswith("I cannot answer that. Ask me what I am"))
        self.assertNotIn("brave", [c["attribute"] for c in turns[3]["cells"]])
        self.assertEqual(turns[1]["lines"][-1], "You>Engine: ...")

    def test_it_answers_what_the_objectiva_is_and_what_words_mean(self):
        turns = go(self.SETUP, ["What is the purpose of the Objectiva?", "What's eclipse?", "What does vanature mean?",
                                "What is Lexomorphia Objectiva?", "How do you work?"])
        self.assertTrue(turns[1]["reply"]["text"].startswith("The Objectiva tests two frameworks"))
        self.assertTrue(turns[2]["reply"]["text"].startswith("Eclipse (Defined by what it is not): "))
        self.assertTrue(turns[3]["reply"]["text"].startswith("Vanature (Let go): "))
        self.assertTrue(turns[4]["reply"]["text"].startswith("Lexomorphia Objectiva: "))
        self.assertTrue(turns[5]["reply"]["text"].startswith("I hold each thing I say about myself"))
        for t in turns[1:]:  # answers never count, and nothing new is held
            self.assertEqual(t["lines"][-1], "You>Engine: ...")
            self.assertEqual(sorted(c["attribute"] for c in t["cells"]), ["calm", "kind"])

    def test_why_says_what_settled_while_it_thought(self):
        start = go(self.SETUP, [])[0]
        before = {c["attribute"]: c["state"][:2] for c in start["cells"]}
        self.assertEqual(before["kind"], [0.5, 0.0])
        o = talk.turn(run, {"setup": self.SETUP, "lines": start["lines"], "say": "Hello.",
                            "prev": start["reply"]["standings"], "prev_cells": before})
        self.assertIn("while it thought, its hold on kind firmed from 0.50 to 1.00, since nothing pushed against it.", o["reply"]["why"])
        self.assertNotIn("nothing in your line said what it is.", o["reply"]["why"])


if __name__ == "__main__":
    unittest.main()
