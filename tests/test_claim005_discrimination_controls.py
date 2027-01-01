from fractions import Fraction as Q
import math
import unittest

from experiments.claim005_discrimination_controls import (
    P, shared_ruler_contrast, selection_null, release_control, variance_sensitivity,
)


class DiscriminationControls(unittest.TestCase):
    def test_shared_span_sign_and_corners(self):
        q = [(Q(5,10),Q(51,100)),(Q(4,10),Q(41,100)),
             (Q(3,10),Q(31,100)),(Q(25,100),Q(26,100))]
        a = (Q(1,10),Q(12,100))
        b = (Q(8,10),Q(9,10))
        t = shared_ruler_contrast(q,a,b)
        self.assertEqual(t["numerator"],(Q(3,100),Q(7,100)))
        self.assertEqual(t["span"],(Q(68,100),Q(8,10)))
        self.assertEqual(t["contrast"],(Q(3,80),Q(7,68)))
        from itertools import product
        for x,y,z,w,lo,hi in product(*q,a,b):
            expected=((x-lo)-(y-lo)-(z-lo)+(w-lo))/(hi-lo)
            self.assertLessEqual(t["contrast"][0],expected)
            self.assertLessEqual(expected,t["contrast"][1])

    def test_crossing_zero_and_negative(self):
        pt = lambda x:(Q(x),Q(x))
        a,b=pt(0),pt(1)
        t=shared_ruler_contrast([pt(Q(1,4)),pt(Q(1,2)),pt(Q(1,4)),pt(0)],a,b)
        self.assertEqual(t["contrast"],(Q(-1,2),Q(-1,2)))
        self.assertEqual(shared_ruler_contrast([(0,1)]*4,a,b)["contrast"],(-2,2))
        with self.assertRaises(ValueError):
            shared_ruler_contrast([pt(0)]*4,(Q(1,4),Q(1,2)),(Q(1,2),1))

    def test_selection_null(self):
        r=selection_null()
        self.assertEqual(r["match_probability"],Q(1,4))
        self.assertEqual(r["true_contrast"],0)
        self.assertEqual(r["reuse_matching_bank"]["mean"],Q(1,5))
        self.assertEqual(r["independent_scoring_bank"]["mean"],0)
        self.assertGreater(r["independent_scoring_bank"]["positive_fraction"],0)

    def test_variance_sensitivity(self):
        r=variance_sensitivity()
        self.assertEqual([x["illustrative_heldout_blocks"] for x in r["rows"]],
                         [3136,784,196,32,8])
        self.assertEqual(r["max_all_pairs_before_other_overhead"],(38,244))
        self.assertEqual(r["heldout_if_equal_thirds"],(12,81))

    def test_common_force_point_order(self):
        for force in (0,.02,1):
            for t in (.1,1.):
                r=release_control(force,force,2048,t)
                c,e,a=r["difference"]
                self.assertGreater(c,0)
                self.assertLess(e,0)
                self.assertGreaterEqual(a,math.exp(-P.eta*t)*.00048-1e-12)
                self.assertGreaterEqual(c,r["C_lower_if_common_force"]-1e-12)

    def test_unequal_force_reversal_reproduced(self):
        for n in (32,128,512,2048):
            for forces,target in (((0,0),.000072484),((.02,0),-.000038158),
                                  ((1,0),-.005348394)):
                r=release_control(*forces,n)
                self.assertAlmostEqual(r["difference"][0],target,places=8)
                if forces[0]!=forces[1]:
                    self.assertLess(r["difference"][0],0)
                    self.assertIsNone(r["C_lower_if_common_force"])

if __name__ == "__main__":
    unittest.main()
