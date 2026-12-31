"""Exact premise and certificate checks; no nominal update calls."""
from fractions import Fraction as Q
import unittest
from unittest.mock import patch
from experiments import claim005_scaffold_schedule as s
from experiments import claim005_contextual_candidate as c
from experiments import claim005_bounded_backend as b


class ScaffoldScheduleTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.frame=b.roster(c.encode)

    def test_certified_schedule(self):
        with patch.object(b,"step",side_effect=AssertionError("no training")):
            z=s.certificate(self.frame)
        self.assertEqual(z["geometry"]["total_rows"],72)
        self.assertEqual(z["geometry"]["C_shortcuts"],24)
        self.assertLess(Q(z["concave_tangent_upper_outward"]),-Q(z["descent_correction_upper_outward"]))
        self.assertLess(Q(z["old_numeric_correct_probability_upper"]),Q(4,5))
        self.assertEqual(z["replacement_exact_margin_lower_strict"],"8/5")
        self.assertEqual(z["replacement_steps"],4000)

    def test_changed_frozen_scaffold_rejected(self):
        frame={**self.frame,"train":dict(self.frame["train"])}
        frame["train"]["scaffold"]=list(frame["train"]["scaffold"])
        row,n=frame["train"]["scaffold"][0]
        frame["train"]["scaffold"][0]=(row,n+1)
        with self.assertRaises(AssertionError):s.geometry(frame)


if __name__=="__main__":
    unittest.main()
