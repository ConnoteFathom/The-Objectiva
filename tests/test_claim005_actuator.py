import unittest
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from experiments import claim005_actuator as a


def dec(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


class ActuatorArithmetic(unittest.TestCase):
    def test_exact_zero_exposure(self):
        self.assertEqual(a.target_probability(Q(2,5), Q(1,100), 0), (Q(2,5),)*2)
        self.assertEqual(a.gap_shift(Q(2,5), Q(1,100), 0), (Q(0), Q(0)))

    def test_synthetic_probability_and_gap_enclosures(self):
        with localcontext() as ctx:
            ctx.prec = 220
            for p in (Q(1,20), Q(1,5), Q(1,2), Q(9,10), Q(999,1000)):
                for anchor in (Q(0), Q(1,100)):
                    for exposure in (Q(1,1000), Q(3,10), Q(1), Q(2)):
                        target = dec(anchor)+(dec(p)-dec(anchor))*(-dec(exposure)).exp()
                        lo,hi=a.target_probability(p,anchor,exposure)
                        self.assertLessEqual(dec(lo),target)
                        self.assertGreaterEqual(dec(hi),target)
                        gap=(dec(p)*(1-target)/(target*(1-dec(p)))).ln()
                        lo,hi=a.gap_shift(p,anchor,exposure)
                        self.assertLessEqual(dec(lo),gap)
                        self.assertGreaterEqual(dec(hi),gap)

    def test_nonexpansive_scalar_target(self):
        with localcontext() as ctx:
            ctx.prec = 60
            for p in (Q(1,20), Q(1,5), Q(1,2), Q(9,10)):
                for anchor in (Q(0), Q(1,100)):
                    for exposure in (Q(1,1000),Q(2)):
                        r=(-dec(exposure)).exp()
                        pp=r*dec(p)+(1-r)*dec(anchor)
                        derivative=r*dec(p)*(1-dec(p))/(pp*(1-pp))
                        self.assertGreaterEqual(derivative,0)
                        self.assertLessEqual(derivative,1)

    def test_transfer_certificate(self):
        kw=dict(gram_ratio=Q(5123,5126),gap_mismatch=Q(1,1000),
                shift_cap=Q(1),anchor_mismatch=Q(1,10000),
                anchor_cap=Q(1,100),floor=Q(1,25))
        e=a.transfer_relative_bound(**kw)
        self.assertLess(e,Q(1,100))
        self.assertTrue(a.uniform_equivalence_sufficient(e,Q(1),Q(7,5)))
        self.assertFalse(a.uniform_equivalence_sufficient(e,Q(1),Q(16)))

    def test_ideal_geometry(self):
        e=a.transfer_relative_bound(gram_ratio=1,gap_mismatch=0,shift_cap=2,
            anchor_mismatch=0,anchor_cap=Q(1,10),floor=Q(1,20))
        self.assertEqual(e,0)

    def test_outcome_free_incompatible_transfer(self):
        # Same calibrated prefix, but independent probe starts at a
        # very different logit. Held-out conversion is not built in.
        with localcontext() as ctx:
            ctx.prec=60
            p=Q(1,5); anchor=Q(1,100); exposure=Q(1,100)
            x,y=a.gap_shift(p,anchor,exposure)
            delta=(dec(x)+dec(y))/2
            s=(Decimal(4)).ln() # probe p=0.8
            probe=1/(1+(-s+delta).exp())
            conversion=((Decimal("0.8")-dec(anchor))/(probe-dec(anchor))).ln()/dec(exposure)
            self.assertLess(conversion,Decimal("0.5"))
        self.assertIsNone(a.transfer_relative_bound(gram_ratio=1,gap_mismatch=3,
            shift_cap=1,anchor_mismatch=0,anchor_cap=Q(1,100),floor=Q(1,20)))

    def test_transfer_bound_independent_synthetic_sweep(self):
        with localcontext() as ctx:
            ctx.prec=80
            for p in (Q(1,10),Q(1,2),Q(9,10)):
                for c in (Q(5123,5126),Q(2562,2563),Q(1001,1000)):
                    for v in (Q(1,1000),Q(1,100),Q(1,10)):
                        for mismatch in (-Q(1,1000),Q(0),Q(1,1000)):
                            a0=Q(1,100)
                            anchor=Q(99,10000)
                            left,right=a.gap_shift(p,a0,v)
                            delta=(dec(left)+dec(right))/2
                            sy=(dec(p)/(1-dec(p))).ln()
                            sz=sy+dec(mismatch)
                            p0=1/(1+(-sz).exp())
                            p1=1/(1+(-sz+dec(c)*delta).exp())
                            self.assertGreater(min(p0,p1),Decimal("0.05"))
                            got=((p0-dec(anchor))/(p1-dec(anchor))).ln()/dec(v)
                            e=a.transfer_relative_bound(gram_ratio=c,
                                gap_mismatch=abs(mismatch),shift_cap=right,
                                anchor_mismatch=abs(a0-anchor),anchor_cap=a0,
                                floor=Q(1,25))
                            self.assertLessEqual(abs(got-1),dec(e))

    def test_full_vocabulary_mass_can_fail(self):
        # Pair gap control preserves its row centroid, not its total
        # probability mass. A synthetic nonpair denominator may be 3.
        with localcontext() as ctx:
            ctx.prec=60
            p=Decimal("0.9")
            q=p*Decimal("-0.5").exp()
            gap0=(p/(1-p)).ln()
            gap1=(q/(1-q)).ln()
            m0=(gap0/2).exp()+(-gap0/2).exp()
            m1=(gap1/2).exp()+(-gap1/2).exp()
            self.assertGreater(m0/(m0+3),Decimal("0.5"))
            self.assertLess(m1/(m1+3),Decimal("0.5"))

    def test_margin_boundary(self):
        self.assertTrue(a.uniform_equivalence_sufficient(Q(1,21),Q(1,10),Q(1)))
        self.assertFalse(a.uniform_equivalence_sufficient(Q(1,20),Q(1,10),Q(1)))
        self.assertFalse(a.uniform_equivalence_sufficient(None,1,1))

    def test_reject_invalid_inputs(self):
        for p,q,x in [(Q(1),Q(0),0),(Q(1,2),Q(1,2),0),(Q(1,2),Q(0),3),
                      (Q(1,2),Q(0),-1),(0.5,Q(0),0)]:
            with self.assertRaises((ValueError,TypeError)):
                a.target_probability(p,q,x)
        with self.assertRaises(ValueError):
            a.transfer_relative_bound(gram_ratio=0,gap_mismatch=0,shift_cap=1,
                anchor_mismatch=0,anchor_cap=Q(0),floor=Q(1,20))

if __name__ == "__main__":
    unittest.main()
