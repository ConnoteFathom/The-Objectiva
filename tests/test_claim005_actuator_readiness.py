"""Synthetic scalar and hull controls, no training or archive."""
from fractions import Fraction as Q
from decimal import Decimal as D, localcontext
import unittest
from experiments.claim005_actuator_readiness import (
    tick_envelope, direct_c_budget, local_precision_domain, score_padding,
    prefix_initial_gap, first_update_budget, screen, measurement_failures,
    incompatible_sham, HISTORIES, ROLES, CHANNELS, RATES, CAPS)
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
        self.assertIs(t["sufficient"],False)

    def test_mass_counterexample(self):
        t=tick_envelope(**self.args(Q(86,100),Q(503,1000)))
        self.assertTrue(t["floor_unit"])
        self.assertFalse(t["mass"])
        self.assertTrue(t["actuator_domain"])
        self.assertIs(t["sufficient"],False)

    def test_rival_equality(self):
        a=self.args(Q(9,100),Q(1,2))
        a["initial"]["rival_mass"]=prob(Q(1,2))
        a["dose"]=Q(0)
        self.assertIn("rival_mass",measurement_failures(a["initial"],
            ruler=a["ruler"],channel="E"))
        t=tick_envelope(**a)
        self.assertIs(t["mass"],False)
        self.assertIs(t["sufficient"],False)

    def test_prefix_shift_includes_incoming_pad(self):
        a=self.args(Q(7,10),Q(4,5))
        unpadded=tick_envelope(**a)["shift_upper"]
        a["score_pad"]=Q(1,10000)
        t=tick_envelope(**a)
        with localcontext() as ctx:
            ctx.prec=60
            g=d(a["prefix_gap"][1])+d(a["score_pad"])/2
            p=1/(1+(-g).exp())
            q=D(".01")+(p-D(".01"))*(-D(".014")).exp()
            shift=g-(q/(1-q)).ln()
            self.assertLess(d(unpadded),shift)
            self.assertLessEqual(shift,d(t["shift_upper"]))

    def test_sufficient_ten_ticks(self):
        a=self.args(Q(9,100),Q(4,5))
        a.update(tick=10,ordinary_gram_prefix=1,ordinary_gram_probe=1,
                 score_pad=score_padding(72,165,4120))
        t=tick_envelope(**a)
        self.assertIs(t["sufficient"],True)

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

    def test_complete_sham_reconciliation(self):
        # Identical artificial starting observations, zero ordinary Gram
        # drift, and narrow bank hulls. No actual head or training.
        def reading():
            return {"pair":prob(Q(1,2)),"pair_mass":prob(Q(4,5)),
                    "rival_mass":prob(Q(1,1000))}
        initial={(h,r,ch):reading() for h in HISTORIES for r in ROLES for ch in CHANNELS}
        sham={(h,lr,r,ch):reading() for h in HISTORIES for lr in RATES
              for r in ROLES for ch in CHANNELS}
        geometry={(r,ch):(0,1) for r in ROLES for ch in CHANNELS}
        rulers={ch:(prob(Q(1,100)),prob(Q(99,100))) for ch in CHANNELS}
        sham["near_asis",RATES[0],"probe_fit","E"]["pair"]=(Q(4,100),Q(1,2))
        sham["conflict",RATES[1],"bank1","C"]["pair_mass"]=(Q(4,100),Q(4,5))
        distinct=sham["near_gone",RATES[2],"probe_fit","C"]
        distinct.update(pair=prob(Q(3,5)),pair_mass=prob(Q(3,5)),
                        rival_mass=prob(Q(1,10)))
        result=screen(initial,sham,geometry,rulers=rulers,
                      prefix_ordinary_gram=0,mismatch=0)
        self.assertEqual(result["count"],13200)
        self.assertEqual(len(result["candidates"]),15)
        self.assertEqual(len(result["supplied_sham_failures"]),2)
        self.assertEqual(result["supplied_initial_failures"],[])
        self.assertEqual(len(result["sham_compatibility_failures"]),1)
        found=result["sham_compatibility_failures"][0]
        self.assertEqual((found["history"],found["rate"],found["role"],found["channel"]),
                         ("near_gone",RATES[2],"probe_fit","C"))
        self.assertEqual(found["failures"],["disjoint_pair","disjoint_pair_mass","disjoint_rival_mass"])
        rows={r["rate"]:r for r in result["candidates"] if r["cap"]==CAPS[0]}
        for lr in RATES[:3]:
            self.assertIs(rows[lr]["analytical_sufficient"],True)
            self.assertIs(rows[lr]["operational_sufficient"],False)
            self.assertIs(rows[lr]["sufficient"],False)
        self.assertIs(rows[RATES[0]]["supplied_measurement_eligible"],False)
        self.assertIs(rows[RATES[1]]["supplied_measurement_eligible"],False)
        self.assertIs(rows[RATES[2]]["supplied_measurement_eligible"],True)
        self.assertIs(rows[RATES[2]]["sham_compatible"],False)
        self.assertIs(rows[RATES[-1]]["sufficient"],True)

    def test_initial_gate_and_overlap(self):
        ruler=(prob(Q(1,100)),prob(Q(99,100)))
        x={"pair":(Q(4,100),Q(1,2)),"pair_mass":(Q(4,100),Q(4,5)),
           "rival_mass":(Q(0),Q(1,2))}
        self.assertEqual(measurement_failures(x,ruler=ruler,channel="E"),
                         ["domain_or_floor","own_pair_mass","rival_mass"])
        y={k:prob(iv[1]) for k,iv in x.items()}
        self.assertEqual(incompatible_sham(x,y),[])

    def test_missing_assignment_refuses(self):
        with self.assertRaises(ValueError):
            screen({},{},{},rulers={},prefix_ordinary_gram=1,mismatch=0)

if __name__=="__main__":unittest.main()
