import unittest

from experiments import claim005_comparative_design as d


class ComparativeDesignTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.r=d.build_report()

    def test_roster_and_information(self):
        self.assertEqual(set(d.fixture_rows()),set(d.ROSTER))
        self.assertFalse(set(d.CAL)&set(d.HELD))
        p,a0,e0,dt=d.observable_inputs(d.CAL[0],d.COARSE_PREP)
        self.assertTrue(all(len(x)==2 for path in p for x in path))
        self.assertEqual(len(p[0]),len(p[1]))
        self.assertGreater(dt,0.)
        with self.assertRaises(ValueError):
            d.select(d.families()["sharp"],{n:(0.,)*6 for n in d.ROSTER},d.COARSE_PREP,d.COARSE_RELEASE)

    def test_complete_candidates_and_heldout(self):
        self.assertEqual(sum(self.r["candidate_counts"].values()),101)
        for w in self.r["worlds"].values():
            for kind, f in w["families"].items():
                self.assertEqual(len(f["calibration_records"]),self.r["candidate_counts"][kind])
                self.assertEqual(set(f["heldout"]),set(d.HELD))
                self.assertEqual(len(f["heldout"]),5)

    def test_reciprocal_inputs(self):
        a=self.r["onsets"]["reciprocal_A"]
        b=self.r["onsets"]["nonpositive_discrepancy"]
        self.assertLess(abs(a["integrated_delta_E"]),1e-7)
        self.assertGreater(abs(a["weighted_delta_positive_discrepancy"]),1e-4)
        self.assertEqual(b["weighted_delta_positive_discrepancy"],0.)
        self.assertGreater(abs(b["integrated_delta_E"]),1e-4)

    def test_reversal_world_and_nested_equivalence(self):
        worlds=self.r["worlds"]
        sharp=worlds["sharp_world"]["families"]
        ext=worlds["external_world"]["families"]
        self.assertEqual(sharp["sharp"]["heldout_loss"],0.)
        self.assertGreater(sharp["external"]["heldout_loss"],0.)
        self.assertEqual(ext["external"]["heldout_loss"],0.)
        self.assertGreater(ext["sharp"]["heldout_loss"],ext["zero"]["heldout_loss"])
        self.assertEqual(sharp["dual"]["heldout_loss"],sharp["sharp"]["heldout_loss"])
        self.assertEqual(ext["dual"]["heldout_loss"],ext["external"]["heldout_loss"])

    def test_rounded_near_nonidentification(self):
        w=self.r["worlds"]["rounded_world"]["families"]
        self.assertLess(w["sharp"]["heldout_loss"],1e-10)
        self.assertLess(w["rounded"]["heldout_loss"],1e-10)

    def test_refusals_not_dropped(self):
        a=self.r["worlds"]["sharp_world"]["families"]["accumulator"]
        self.assertIsNone(a["heldout_loss"])
        self.assertIn("nonpositive_discrepancy",a["heldout_invalid"])
        self.assertIsNone(d.risk({n: None for n in d.HELD},
                                 {n:(0.,)*6 for n in d.HELD},d.HELD))
        with self.assertRaises(ValueError):
            d.risk({n:(0.,)*7 for n in d.HELD},{n:(0.,)*6 for n in d.HELD},d.HELD)

if __name__=="__main__":
    unittest.main()
