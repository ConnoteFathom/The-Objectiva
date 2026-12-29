import hashlib
import json
import math
from fractions import Fraction as Q
from pathlib import Path
import unittest

from experiments import claim005_ambiture as a
from objectiva.dynamics import rhs


class AmbitureExamination(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report=a.build_report()
        cls.rows=cls.report["fixtures"]

    def test_controllability_exact(self):
        r=a.controllability()
        self.assertEqual(r["state_matrix_det"],"15/2")
        self.assertEqual(r["controllability_det"],"75/128")
        self.assertEqual(r["augmented_controllability_det"],"-1125/256")
        s,u=a.equilibrium(.25)
        self.assertEqual(s,(.25,.5,.75))
        self.assertEqual(u,1)
        self.assertEqual(rhs(a.P,s,u),(0,0,0))

    def test_matched_histories(self):
        self.assertEqual(len(self.rows),5)
        for r in self.rows:
            self.assertNotEqual(*r["amplitudes"])
            self.assertGreater(min(r["min_force"]),0)
            self.assertAlmostEqual(*r["cumulative_force"],places=13)
            self.assertLess(max(r["matching_abs_CE"]),2e-11)
            self.assertLess(r["coarse_fine_max_difference"],2e-11)
        r=self.rows[1]
        self.assertAlmostEqual(r["onsets"][1][2]-r["onsets"][0][2],.007918804694,places=9)
        self.assertAlmostEqual(r["actual_coupled_release"][-1]["difference"][0],.01488645,places=7)

    def test_three_distinct_directions_and_forecast_magnitude(self):
        ratios=self.report["constant_ratio_rival_diagnostic"]["predicted_positive_C_to_negative_E_ratios"]
        self.assertEqual(len(set(ratios)),3)
        for r in self.rows[:3]:
            v=r["contrast"]
            self.assertGreater(v["signed_parallel"],0)
            self.assertLess(abs(v["perpendicular"]),1e-9)
            self.assertLess(abs(v["forecast_magnitude_error"]),1e-9)
            self.assertLess(max(v["matching_component_bounds"]),1e-8)
            self.assertLess(r["replays"]["external_memory"]["difference"],0)
            self.assertGreater(r["replays"]["objectiva"]["difference"],0)

    def test_zero_constraint_is_not_directional_evidence(self):
        for r in self.rows:
            for point in r["instantaneous_exact_match_release"]:
                self.assertEqual(point["difference"],[0,0])
        for r in self.rows[3:]:
            self.assertLess(abs(r["replays"]["objectiva"]["difference"]),1e-10)
            self.assertGreater(abs(r["replays"]["external_memory"]["difference"]),1e-7)
            self.assertTrue(r["contrast"]["direction_requires_resolved_nonzero"])
        self.assertLess(max(self.rows[3]["sampled_max_E_minus_C"]),0)
        self.assertGreater(min(self.rows[4]["sampled_max_E_minus_C"]),0)

    def test_temporal_prediction_not_free_exponential(self):
        r=self.rows[1]
        initial=r["actual_coupled_release"][0]["hidden_difference"]
        terminal=r["actual_coupled_release"][-1]["hidden_difference"]
        self.assertGreater(terminal,initial)
        self.assertGreater(abs(terminal-initial*math.exp(-a.P.eta)),.001)
        for r in self.rows:
            for point,forecast in zip(r["actual_coupled_release"],r["replays"]["objectiva"]["conditioned_release"]):
                self.assertEqual(point["time"],forecast["time"])
                self.assertLess(max(abs(x-y) for x,y in zip(point["difference"],forecast["difference"])),1e-9)
            self.assertEqual(len(r["autonomous_rivals"]),2)
        self.assertAlmostEqual(self.report["timing_kernel_control"]["late_over_early"],math.exp(2))

    def test_mismatch_bounds_exact(self):
        # Algebraic bound at many exact rational C,E,A pairs; no rounding premise.
        p=a.P
        for i in range(1,9):
            c,e,h=Q(i,10),Q(9-i,10),Q(4,5)
            cc,ee=1-c,1-e
            def f(c,e,h):
                return 8*h*c*(1-c)-9*e*c,-2*e+8*(1-h)*e*(1-e)
            x,y=f(c,e,h),f(cc,ee,h)
            bounds=a.mismatch_bound(p,abs(cc-c),abs(ee-e),2)
            self.assertTrue(all(abs(m-n)<=b for m,n,b in zip(x,y,bounds)))

    def test_roster_digest_and_lock(self):
        for r in self.rows:
            digest=hashlib.sha256(json.dumps(r["manifest"],sort_keys=True,separators=(",",":")).encode()).hexdigest()
            self.assertEqual(digest,r["manifest_sha256"])
        self.assertFalse(self.report["empirical_execution_authorized"])
        self.assertFalse(self.report["formal_existence_verified"])
        self.assertFalse(self.report["population_estimand_changed"])
        self.assertIsNone(self.report["actual_registered_n"])
        self.assertEqual(self.report["status"],"POWER_NOT_ESTABLISHED")
        self.assertEqual(json.dumps(self.report,indent=2,sort_keys=True)+"\n",
            Path(a.__file__).with_name("claim005_ambiture_report.json").read_text())

    def test_invalid_synthetic_input(self):
        with self.assertRaises(ValueError):
            a.prepare((.25,.5,.75),1,(-1.,))
        with self.assertRaises(ValueError):
            a.prepare((.25,.5,.75),1,(.1,),steps=3)
        with self.assertRaises(ValueError):
            a.memory_integral([(.5,.5,.5)]*2,.1,1,.5)
        with self.assertRaises(ValueError):
            a.fixture("identical",(.25,.5,.75),1,(0.,),(0.,))
        with self.assertRaises(ValueError):
            a.contrast(a.P,(0.,.5,.5),(.0,.5,.6),1,.1)
