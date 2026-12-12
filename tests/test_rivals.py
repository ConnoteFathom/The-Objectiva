"""Rivals and rehearsal: optional terms that are the paper's system when no rival is named and rho = 0."""

import math
import unittest

from objectiva.bath import Bath
from objectiva.dynamics import Params, simulate, simulate_rivals
from objectiva.force import parse
from objectiva.lexomorph import Lexomorph, parse_rivals
from objectiva.web import run_lines

P = Params(5, 1, 1, 7, 1)
RATED = (0.7, 0.9, 0.4)
RIVAL_STORY = ["Ana: I am kind.", "Ben>Ana: You are not kind.", "Ben>Ana: You are not kind.",
               "Ana: I am calm.", "Ana: I am calm."]


class Equations(unittest.TestCase):
    def test_no_rivals_is_the_paper_exactly(self):
        for lam in (0.01, 0.5, parse("ramp:0.01,2,0,20")):
            trs = simulate_rivals(P, [RATED, (0.3, 0.0, 1.0)], lam, 50.0, [[], []])
            for s0, tr in zip([RATED, (0.3, 0.0, 1.0)], trs):
                self.assertLess(max(abs(a - b) for a, b in zip(tr.final, simulate(P, s0, lam, 50.0).final)), 1e-8)

    def test_kappa_zero_is_the_paper_exactly(self):
        trs = simulate_rivals(P, [RATED, (0.3, 0.0, 1.0)], 0.1, 50.0, [[1], [0]], kappa=0.0)
        self.assertLess(max(abs(a - b) for a, b in zip(trs[0].final, simulate(P, RATED, 0.1, 50.0).final)), 1e-8)

    def test_the_one_ahead_wins_with_no_rating_left(self):
        for ahead, behind in ((0.3, 0.2), (0.2, 0.3)):
            a, b = simulate_rivals(P, [(ahead, 0.0, 1.0), (behind, 0.0, 1.0)], 0.1, 100.0, [[1], [0]])
            win, lose = (a, b) if ahead > behind else (b, a)
            self.assertGreater(win.final[0], 0.999)
            self.assertLess(lose.final[0], 1e-4)
            self.assertEqual(lose.final[1], 0.0)  # no rating did it

    def test_asis_cannot_be_displaced(self):
        held, rival = simulate_rivals(P, [(1.0, 0.0, 1.0), (0.3, 0.0, 1.0)], 0.01, 100.0, [[1], [0]])
        self.assertGreater(held.final[0], 0.999)
        self.assertLess(rival.final[0], 1e-4)

    def test_weak_rivalry_shares_the_place(self):
        a, b = simulate_rivals(P, [(0.3, 0.0, 1.0), (0.6, 0.0, 1.0)], 0.01, 200.0, [[1], [0]], kappa=0.5)
        for tr in (a, b):
            self.assertAlmostEqual(tr.final[0], 1 / 1.5, places=4)

    def test_bad_rivals(self):
        with self.assertRaises(ValueError):
            simulate_rivals(P, [RATED], 0.1, 1.0, [[0]])
        with self.assertRaises(ValueError):
            simulate_rivals(P, [RATED, RATED], 0.1, 1.0, [[1], [0]], kappa=-1)


class Rehearsal(unittest.TestCase):
    def test_rho_zero_is_the_paper_exactly(self):
        lx, plain = Lexomorph("a", rho=0.0), Lexomorph("b")
        for x in (lx, plain):
            x.say("I am strong. They say I am not.")
            x.live(50.0)
        self.assertEqual(lx.cells["strong"].state, plain.cells["strong"].state)

    def test_holding_itself_wears_the_rating_down(self):
        s0 = (0.9, 0.9, 1.0)
        plain = simulate(P, s0, 0.0, 5.0).final
        (rehearsed,) = simulate_rivals(P, [s0], 0.0, 5.0, [[]], rho=0.5)
        self.assertLess(rehearsed.final[1], plain[1])
        # with C = 1 and A = 1 held (no erosion), E falls at exactly rho C when lam = 0
        (t,) = simulate_rivals(Params(5, 1, 1e-12, 7, 1), [(1.0, 0.5, 1.0)], 0.0, 2.0, [[]], rho=0.5)
        self.assertAlmostEqual(t.final[1], 0.5 * math.exp(-1.0), places=6)

    def test_no_self_left_means_nothing_to_rehearse(self):
        (t,) = simulate_rivals(P, [(0.0, 0.9, 0.1)], 0.01, 50.0, [[]], rho=1.0)
        self.assertEqual(t.final, simulate(P, (0.0, 0.9, 0.1), 0.01, 50.0).final)

    def test_eclipse_anchor_holds_at_the_fitted_rho(self):
        lx = Lexomorph("x", rho=0.01)
        lx.say("You are what I say to be.")
        lx.live(400.0)
        self.assertEqual(lx.outcomes(), {"self": "eclipse"})

    def test_page_and_bath_take_rho(self):
        out = run_lines(["Ana: I am kind.", "Ben>Ana: You are not kind."], t_end=5.0, rho=0.5)
        plain = run_lines(["Ana: I am kind.", "Ben>Ana: You are not kind."], t_end=5.0)
        self.assertLess(out["final"]["Ana"][0]["state"][1], plain["final"]["Ana"][0]["state"][1])
        self.assertEqual(out["rho"], 0.5)
        self.assertEqual(Bath(rho=0.5).speaker("Ana").rho, 0.5)
        with self.assertRaises(ValueError):
            simulate_rivals(P, [RATED], 0.1, 1.0, [[]], rho=-1)


class Speakers(unittest.TestCase):
    def test_parse_rivals(self):
        self.assertEqual(parse_rivals("kind, calm; Strong / weak"), [["kind", "calm"], ["strong", "weak"]])
        self.assertEqual(parse_rivals("  "), [])
        with self.assertRaises(ValueError):
            parse_rivals("kind")

    def test_unnamed_words_do_not_compete(self):
        plain, named = Lexomorph("a"), Lexomorph("b")
        named.name_rivals("strong", "weak")
        for lx in (plain, named):
            lx.say("I am kind.")
            lx.live(1)
            lx.say("I am calm.")
            lx.live(400)
        self.assertEqual(plain.outcomes(), {"kind": "asis", "calm": "asis"})
        self.assertEqual({a: c.state for a, c in plain.cells.items()}, {a: c.state for a, c in named.cells.items()})

    def test_the_first_said_holds_the_place(self):
        lx = Lexomorph("x")
        lx.name_rivals("kind", "calm")
        lx.say("I am kind.")
        lx.live(1)
        lx.say("I am calm.")
        lx.live(400)
        self.assertEqual(lx.outcomes(), {"kind": "asis", "calm": "displaced"})
        self.assertEqual(lx.displaced(), ["calm"])

    def test_a_rating_lets_the_rival_win(self):
        plain = run_lines(RIVAL_STORY)["final"]["Ana"]
        named = run_lines(RIVAL_STORY, rivals=[["kind", "calm"]])["final"]["Ana"]
        self.assertGreater(plain[0]["state"][0], 0.99)  # alone, kind recovers
        self.assertLess(named[0]["state"][0], 1e-4)  # with calm as its rival, it does not
        self.assertEqual(named[1]["end"], "asis")

    def test_playback_follows_the_rivals(self):
        out = run_lines(["Ana: I am kind.", "Ana: I am calm."], rivals=[["kind", "calm"]])
        self.assertEqual(out["frames"][-1]["states"]["Ana"][1][3], "displaced")
        self.assertEqual(out["frames"][-1]["states"]["Ana"][1][:3], [round(x, 5) for x in out["final"]["Ana"][1]["state"]])

    def test_rivals_reach_every_speaker_and_stay_apart(self):
        bath = Bath()
        bath.say("Ana", "I am kind.")
        bath.name_rivals("kind", "calm")
        bath.say("Ben", "I am calm.")
        bath.live(1)
        bath.say("Ana", "I am calm.")
        bath.live(400)
        self.assertEqual(bath.speakers["Ben"].rivals, bath.speakers["Ana"].rivals)
        self.assertEqual(bath.outcomes(), {"Ana": {"kind": "asis", "calm": "displaced"}, "Ben": {"calm": "asis"}})


if __name__ == "__main__":
    unittest.main()
