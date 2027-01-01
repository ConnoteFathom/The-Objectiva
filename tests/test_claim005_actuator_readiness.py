"""Synthetic scalar and hull controls, no training or archive."""
from fractions import Fraction as Q
from decimal import Decimal as D, localcontext
import unittest
from experiments.claim005_actuator_readiness import (
    tick_envelope, direct_c_budget, local_precision_domain, score_padding,
    prefix_initial_gap, first_update_budget, screen)
from experiments.claim005_actuator_feasibility import rounded_pair_actuation,W_SCALE

def d(x): return D(x.numerator)/D(x.denominator)
def prob(x):
    x=Q(x);return x,x

class ReadinessTests(unittest.TestCase):
    def args(self,p,m):
        return dict(prefix_gap=prefix_initial_gap([prob(p)],0),
            initial={"pair":prob(p),"pair_mass":prob(m),"rival_mass":prob(0)},
            anchor=Q(1,100),ruler=(prob(Q(1,100)),prob(Q(99,100))),
            ordinary_rate=Q(1,1000),ordinary_gram_prefix=0,
            ordinary_gram_probe=0,actuator_gram=1,rho=Q(1,100),dose=Q(7,5),
            tick=1,score_pad=0,channel="E")

    def test_floor_counterexample(self):
        # raw .0595 > .059 floor == (1-F)*a+F*b; q falls below .059.
        t=tick_envelope(**self.args(Q(119,2000),Q(998,1000)))
        self.assertFalse(t["floor_unit"])
        self.assertTrue(t["mass"])
        self.assertTrue(t["actuator_domain"])

    def test_mass_counterexample(self):
        t=tick_envelope(**self.args(Q(86,100),Q(503,1000)))
        self.assertTrue(t["floor_unit"])
        self.assertFalse(t["mass"])
        self.assertTrue(t["actuator_domain"])

    def test_sufficient_ten_ticks(self):
        a=self.args(Q(9,100),Q(4,5))
        a.update(tick=10,ordinary_gram_prefix=1,ordinary_gram_probe=1,
                 score_pad=score_padding(72,165,4120))
        t=tick_envelope(**a)
        self.assertTrue(t["sufficient"])

    def test_ordinary_drift_included(self):
        a=self.args(Q(7,100),Q(9,10))
        a.update(tick=10,ordinary_gram_prefix=1,ordinary_gram_probe=1)
        lo=tick_envelope(**a)["pair"][0]
        a.update(ordinary_rate=Q(1,10))
        self.assertLess(tick_envelope(**a)["pair"][0],lo)

    def test_semigroup_and_ordinary_interval(self):
        a=self.args(Q(7,10),Q(4,5))
        a.update(tick=10,ordinary_gram_prefix=1,ordinary_gram_probe=1,
                 ordinary_rate=Q(3,100),actuator_gram=Q(9,10))
        t=tick_envelope(**a)
        with localcontext() as ctx:
            ctx.prec=60
            g=(D(7)/3).ln();z=g;anchor=D(".01");v=D(".014")
            for i in range(10):
                g+=D(".03")*(-1 if i%2 else 1);z-=D(".03")
                p=1/(1+(-g).exp());q=anchor+(p-anchor)*(-v).exp()
                new=(q/(1-q)).ln();z-=D(".9")*(g-new);g=new
            actual=1/(1+(-z).exp())
            self.assertLessEqual(d(t["pair"][0]),actual)
            self.assertLessEqual(actual,d(t["pair"][1]))

    def test_lineage_and_precision(self):
        self.assertEqual(score_padding(72,165,4120),Q(8*109*4120,1<<38))
        self.assertTrue(local_precision_domain(prob(Q(1,10)),Q(1,100),Q(1,10)))
        self.assertFalse(local_precision_domain(prob(Q(1,1000)),0,Q(1,10)))
        w=((0,0),(0,W_SCALE))
        _,err=rounded_pair_actuation(w,(0,64),1,0,anchor=Q(1,100),exposure=Q(1,10))
        self.assertLessEqual(err,Q(1,1<<38))

    def test_direct_C_hull(self):
        a=direct_c_budget([prob(Q(1,2)),prob(Q(501,1000)),prob(Q(1,2))],
                          ruler=(prob(Q(1,100)),prob(Q(99,100))),score_pad=Q(1,100000))
        self.assertTrue(a["domain"])
        self.assertGreater(a["upper"],Q(1,1000))
        self.assertLess(a["upper"],Q(1,20))

    def test_first_update_control(self):
        h=("a","b","c");dose=(0,Q(3,10),1,Q(7,5))
        sham={i:[prob(Q(1,2))]*3 for i in h}
        opts=dict(ruler=(prob(Q(1,100)),prob(Q(99,100))),mismatch=0,
                  rho=Q(1,100),dt=Q(1,100),gram_ratios=(1,1,1),score_pad=0)
        self.assertTrue(first_update_budget(h,dose,sham,**opts)["sufficient"])
        sham={i:[prob(Q(49,100)),prob(Q(51,100)),prob(Q(1,2))] for i in h}
        opts["mismatch"]=Q(1,10)
        self.assertFalse(first_update_budget(h,dose,sham,**opts)["sufficient"])

    def test_missing_assignment_refuses(self):
        with self.assertRaises(ValueError):
            screen({},{},{},rulers={},prefix_ordinary_gram=1,mismatch=0)

if __name__=="__main__":unittest.main()
