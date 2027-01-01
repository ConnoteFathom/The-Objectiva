"""Artificial arithmetic fixtures; no frozen head, archive or model training."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
import unittest

from experiments.claim005_actuator_feasibility import (
    probability_interval, gap_shift_interval, rounded_pair_actuation,
    hull_budget, ruler_excess_bound, STEP_ERROR, W_SCALE,
)


def dec(q):
    return D(q.numerator)/D(q.denominator)


class ActuatorFeasibilityTests(unittest.TestCase):
    def test_probability_enclosures(self):
        with localcontext() as ctx:
            ctx.prec = 75
            for g in map(Q, [-32, -7, -1, 0, 1, 7, 32]):
                p = 1/(1+(-dec(g)).exp())
                l, h = probability_interval(g)
                self.assertLessEqual(dec(l), p)
                self.assertLessEqual(p, dec(h))

    def test_gap_enclosures(self):
        with localcontext() as ctx:
            ctx.prec = 75
            for g in map(Q, [-7, -1, 0, 1, 7]):
                for a in (Q(0), Q(1, 10000)):
                    for v in (Q(0), Q(1, 100000), Q(1, 3), Q(2)):
                        p = 1/(1+(-dec(g)).exp())
                        q = dec(a)+(p-dec(a))*(-dec(v)).exp()
                        shift = dec(g)-(q/(1-q)).ln()
                        l,h = gap_shift_interval(g,a,v)
                        self.assertLessEqual(dec(l)-D("1e-70"),shift)
                        self.assertLessEqual(shift,dec(h)+D("1e-70"))

    def test_local_update(self):
        w=((0,0,0),(0,0,W_SCALE),(3,4,5),(8,9,10))
        y=(3,-7,64)
        v,a=Q(1,5), Q(1,100)
        out,err=rounded_pair_actuation(w,y,1,0,anchor=a,exposure=v)
        self.assertLessEqual(err,STEP_ERROR)
        self.assertEqual(out[2:],w[2:])
        self.assertEqual(tuple(x+y for x,y in zip(w[0],w[1])),
                         tuple(x+y for x,y in zip(out[0],out[1])))
        with localcontext() as ctx:
            ctx.prec=75
            p=1/(1+D(-1).exp());q=dec(a)+(p-dec(a))*(-dec(v)).exp()
            shift=1-(q/(1-q)).ln()
            for j,x in enumerate(y):
                change=shift*D(64*x)/D(2*sum(z*z for z in y))
                self.assertLessEqual(abs(D(w[1][j]-out[1][j])/D(W_SCALE)-change),dec(err))

    def test_zero_and_invalid(self):
        w=((0,0),(0,0))
        self.assertEqual(rounded_pair_actuation(w,(0,64),0,1,anchor=Q(0),exposure=Q(0)),(w,Q(0)))
        for feature,pos,neg,anchor,exposure in [
            ((65,64),0,1,Q(0),Q(1)),((0,64),0,0,Q(0),Q(1)),
            ((0,64),0,1,Q(1,2),Q(1)),((0,64),0,1,Q(0),Q(3)),
        ]:
            with self.assertRaises(ValueError):
                rounded_pair_actuation(w,feature,pos,neg,anchor=anchor,exposure=exposure)

    def budget(self, radius):
        h=("a","b","c"); d=(Q(0),Q(3,10),Q(1),Q(7,5))
        return hull_budget(h,d,Q(1),{i:Q(1,1000) for i in h},
                           {(i,u):radius for i in h for u in d},
                           dt=Q(1,100),scorer_excess=Q(0))

    def test_hull_controls(self):
        self.assertTrue(self.budget(Q(1,100000))["sufficient"])
        self.assertFalse(self.budget(Q(1,1000))["sufficient"])

    def test_exact_transfer_hull_obstruction(self):
        # Synthetic log-offset bank readings L[h,u] +/- r with 
        # L[h,u] = L[h,0] - u*dt. For each matched bank the contrast
        # is exactly u. Independent endpoints still admit a bad residual.
        hs=("a","b","c")
        ds=(Q(0),Q(3,10),Q(1),Q(7,5))
        r=Q(1,1000);dt=Q(1,100)
        b=hull_budget(hs,ds,1,dict.fromkeys(hs,Q(0)),
                      {(h,u):r for h in hs for u in ds},
                      dt=dt,scorer_excess=Q(0))
        # Choose positive endpoint for positive raw coefficients, negative
        # for negative coefficients of residual D_a(.3)-.3*K:
        co={("a",Q(0)):Q(9,10),("a",Q(3,10)):-Q(1),
            ("a",Q(1)):Q(1,10),("b",Q(0)):-Q(1,10),
            ("b",Q(1)):Q(1,10),("c",Q(0)):-Q(1,10),
            ("c",Q(1)):Q(1,10)}
        witness=sum(abs(v)*r for v in co.values())/dt
        self.assertEqual(witness,Q(24,100))
        self.assertEqual(b["residual_abs_upper"]["a",Q(3,10)],witness)
        self.assertGreater(witness,Q(1,20))
        self.assertFalse(b["sufficient"])

    def test_shared_sham_terms(self):
        b=self.budget(Q(1,10000))
        # residual at u=1: contrast coefficients (2/3,-1/3,-1/3).
        self.assertEqual(b["residual_abs_upper"]["a",Q(1)],
                         Q(4,3)*(Q(1,1000)+Q(2,100)))
        # u=.3: sum abs raw coefficients = 2+4*.1; not 2+6*.1.
        self.assertEqual(b["residual_abs_upper"]["a",Q(3,10)],
                         Q(6,10000)+Q(24,1000))

    def test_ruler_excess_budget(self):
        args=dict(raw_floor=Q(1,20),coefficient_l1=Q(4),dt=Q(1,100))
        narrow=ruler_excess_bound(anchor_width=Q(1,10**8),**args)
        wide=ruler_excess_bound(anchor_width=Q(1,1000),**args)
        self.assertLess(narrow,Q(1,10000))
        self.assertGreater(wide,narrow)
        self.assertGreater(narrow,Q(4)*Q(1,10**8)/16/Q(1,20)/Q(1,100))
        with self.assertRaises(ValueError):
            ruler_excess_bound(raw_floor=0,anchor_width=0,coefficient_l1=4,dt=1)

    def test_incomplete_hull_rejected(self):
        with self.assertRaises(ValueError):
            hull_budget(("a","b"),(0,1),1,{"a":0,"b":0},{},
                        dt=Q(1,100),scorer_excess=0)


if __name__ == "__main__":
    unittest.main()
