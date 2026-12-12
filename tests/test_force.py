import math
import random
import unittest

from objectiva import force as F
from objectiva.certify import certify
from objectiva.dynamics import Params, classify, lambda_c, simulate


class Schedules(unittest.TestCase):
    def test_shapes(self):
        r = F.ramp(0.1, 1.0, 10, 20)
        self.assertEqual((r(0), r(15), r(99)), (0.1, 0.55, 1.0))
        self.assertEqual(r.bounds(0, 12), (0.1, 0.1 + 0.9 * 0.2))
        self.assertEqual(r.tail(15), (0.55, 1.0))
        e = F.Exponential(1.0, 0.2, 5)
        self.assertAlmostEqual(e(5), 0.2 + 0.8 / math.e)
        self.assertEqual(e.tail(0), (0.2, 1.0))
        p = F.pulse(0.1, 2.0, 3, 1)
        self.assertEqual((p(2.9), p(3), p(3.5), p(4), p(50)), (0.1, 2.0, 2.0, 0.1, 0.1))
        self.assertEqual(p.bounds(0, 3), (0.1, 2.0))
        self.assertEqual(p.bounds(4, 9), (0.1, 2.0))  # the jump at 4 counts both sides
        self.assertEqual(p.bounds(4.01, 9), (0.1, 0.1))
        self.assertEqual(p.tail(4.01), (0.1, 0.1))
        q = F.pulse(0.1, 2.0, 3, 1, period=10)
        self.assertEqual((q(13.5), q(14.5), q(23)), (2.0, 0.1, 2.0))
        self.assertEqual(q.bounds(14.01, 22.9), (0.1, 0.1))
        self.assertEqual(q.bounds(14, 23), (0.1, 2.0))
        self.assertEqual(q.tail(1e6), (0.1, 2.0))
        s = F.Sine(2.0, 1.0, 1.7)
        self.assertEqual(s.bounds(0, 0.1), (2.0, s(0.1)))
        self.assertEqual(s.bounds(0, 1), (2.0, 3.0))

    def test_bounds_hold_samples(self):
        rng = random.Random(0)
        shapes = [F.ramp(0.5, 0.1, 2, 7), F.Exponential(0.1, 0.9, 3), F.pulse(0.2, 1.5, 1, 2, period=5),
                  F.Sine(1.0, 0.7, 2.3), F.steps([(0, 0.4), (3, 0.1), (6, 0.8)])]
        for sch in shapes:
            for _ in range(200):
                a = rng.uniform(0, 20)
                b = a + rng.uniform(0, 3)
                lo, hi = sch.bounds(a, b)
                tlo, thi = sch.tail(a)
                for k in range(21):
                    v = sch(a + (b - a) * k / 20)
                    self.assertTrue(lo - 1e-12 <= v <= hi + 1e-12, (sch, a, b))
                    self.assertTrue(tlo - 1e-12 <= v <= thi + 1e-12, (sch, a))

    def test_parse(self):
        self.assertEqual(F.parse("0.3").lam, 0.3)
        self.assertAlmostEqual(F.parse("ramp:0.3,1,0,5")(2.5), 0.65)
        self.assertEqual(F.parse("fade:1,0.1,2").end, 0.1)
        self.assertEqual(F.parse("pulse:0.3,1,12,3")(13), 1.0)
        self.assertEqual(F.parse("pulse:0.3,1,0,1,4")(4.5), 1.0)
        self.assertEqual(F.parse("sine:0.6,0.3,1.7").amp, 0.3)
        self.assertEqual(F.parse("steps:0,0.3;10,1")(11), 1.0)
        with self.assertRaises(ValueError):
            F.parse("wobble:1,2")


class ChangingForce(unittest.TestCase):
    """The paper's worked example (3, 1, 1, 4, 1) from (0.315, 0.4, 0), lam_c = 0.75: constant 0.3 erases it."""

    p = Params(3, 1, 1, 4, 1)
    s0 = (0.315, 0.4, 0)

    def check(self, sch, status: str, end: str) -> None:
        c = certify(self.p, self.s0, sch, h=0.001)
        self.assertEqual(c.status, status)
        self.assertEqual(classify(simulate(self.p, self.s0, sch, 3000).final, tol=1e-3), end)

    def test_constant_schedule_is_the_paper_algorithm(self):
        a = certify(self.p, self.s0, 0.3, h=0.003)
        b = certify(self.p, self.s0, F.Constant(0.3), h=0.003)
        self.assertEqual((a.status, a.t_cert, a.steps), (b.status, b.t_cert, b.steps))

    def test_rising_force_rescues(self):
        self.check(F.ramp(0.3, 1.0, 0, 5), "Asis", "asis")

    def test_late_pulse_rescues(self):
        # the constant force is certified Vanature at t ~ 12.4; a burst just before that still saves it
        self.check(F.pulse(0.3, 1.0, 12, 3), "Asis", "asis")

    def test_fading_force_erases(self):
        self.check(F.Exponential(1.0, 0.1, 0.5), "Vanature", "vanature")

    def test_floor_above_threshold_certifies_at_once(self):
        c = certify(self.p, self.s0, F.Sine(1.0, 0.2, 1.7))
        self.assertEqual((c.status, c.t_cert), ("Asis", 0.0))

    def test_certified_verdicts_match_exact_flow(self):
        rng = random.Random(7)
        for i in range(16):
            p = Params(*(rng.uniform(0.5, 4) for _ in range(5)))
            lc = lambda_c(p)
            a, b = lc * rng.uniform(0.05, 1.8), lc * rng.uniform(0.05, 1.8)
            sch = [F.ramp(a, b, 0, rng.uniform(1, 20)), F.Exponential(a, b, rng.uniform(1, 10)),
                   F.pulse(min(a, b), max(a, b), rng.uniform(0, 5), rng.uniform(0.5, 3), 8.0),
                   F.Sine((a + b) / 2, abs(a - b) / 2, rng.uniform(0.3, 2))][i % 4]
            s0 = (rng.uniform(0.01, 1), rng.uniform(0.05, 1), rng.uniform(0, 1))
            cert = certify(p, s0, sch, h=0.002, n_max=50_000)
            end = classify(simulate(p, s0, sch, 2000).final, tol=1e-3)
            if cert.status == "Asis":
                self.assertEqual(end, "asis", (p, s0, sch))
            elif cert.status == "Vanature":
                self.assertEqual(end, "vanature", (p, s0, sch))


if __name__ == "__main__":
    unittest.main()


class ConversationForce(unittest.TestCase):
    """text, speak and bath read a changing force in conversation time."""

    def test_speaker_reads_force_on_its_clock(self):
        from objectiva.lexomorph import Lexomorph
        sch = F.ramp(0.01, 2.0, 0, 10)
        lx = Lexomorph("x", lam=sch)
        lx.say("I am kind, but they say I am not.")
        start = lx.cells["kind"].state
        lx.live(4)
        lx.live(6)
        whole = simulate(lx.params, start, sch, 10).final
        for a, b in zip(lx.cells["kind"].state, whole):
            self.assertAlmostEqual(a, b, places=6)

    def test_late_joiner_shares_the_room_clock(self):
        from objectiva.bath import Bath
        bath = Bath(lam=F.pulse(0.01, 2.0, 5, 3))
        bath.say("Ana", "I am kind.")
        bath.live(5)
        bath.say("Ben", "I am not kind.")
        self.assertEqual(bath.clock, 5)
        self.assertEqual(bath.speakers["Ben"].clock, 5)

    def test_constant_force_unchanged(self):
        from objectiva.text import run_text
        text = "I am strong, but they say I am not. I am not real."
        _, a = run_text(text, lam=0.3)
        _, b = run_text(text, lam=F.Constant(0.3))
        self.assertEqual([(o.end_state, o.certified) for o in a], [(o.end_state, o.certified) for o in b])

    def test_rising_force_resolves_an_imposed_eclipse(self):
        from objectiva.text import run_text
        # a steady weak force keeps "You are what I say to be" in an Eclipse; one that rises past lam_c resolves it
        _, weak = run_text("You are what I say to be.", lam=0.01)
        _, rising = run_text("You are what I say to be.", lam=F.ramp(0.01, 2.0, 0, 20))
        self.assertTrue(all(o.end_state == "eclipse" for o in weak))
        self.assertTrue(all(o.end_state == "asis" and o.certified == "Asis" for o in rising))
