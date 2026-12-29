"""Synthetic-only Step 6.7e mathematical and provenance checks."""
from dataclasses import asdict
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
import copy
import json
import math
from pathlib import Path
import random
import unittest

from experiments import claim005_feasibility as s
from experiments import claim005_onset as o
from experiments import claim005_pilot as p
from experiments import claim005_qualification as q
from experiments import claim005_trainer as t


def point(x):
    return q.Interval(x,x)


class FeasibilityTests(unittest.TestCase):
    def test_rational_log_bounds(self):
        with localcontext() as ctx:
            ctx.prec=85
            for r in (Fraction(1),Fraction(1,2),Fraction(7,6),Fraction(2),Fraction(10**50),Fraction(1,10**50)):
                lo,hi=s.log_bounds(r)
                val=(Decimal(r.numerator)/Decimal(r.denominator)).ln()
                self.assertLessEqual(Decimal(lo.numerator)/Decimal(lo.denominator),val)
                self.assertGreaterEqual(Decimal(hi.numerator)/Decimal(hi.denominator),val)
        with self.assertRaises(ValueError):s.log_bounds(0)

    def test_algebraic_support_matches_original_estimand(self):
        H=("a","b","c")
        for u in (.3,1.,1.4,4.,16.):
            c=s.contrast(H,"b",u)
            self.assertEqual(sum(c.values()),0)
            support=s.support_radius(c,.05,.01)
            keys=list(c)
            for state in product((.05,1.),repeat=len(keys)):
                actual=sum(float(c[k])*math.log(x)/.01 for k,x in zip(keys,state))
                self.assertLessEqual(abs(actual),support+1e-11)
            rng=random.Random(741)
            E={(h,d):rng.uniform(.05,1) for h in H for d in (0.,1.,u)}
            old=lambda h,d:(math.log(E[h,0.])-math.log(E[h,d]))/.01
            expected=old("b",u)-u*sum(old(h,1.) for h in H)/len(H)
            self.assertAlmostEqual(sum(float(v)*math.log(E[k])/.01 for k,v in c.items()),expected,places=10)
        self.assertEqual(s.contrast(("a",),"a",1.),{})
        self.assertEqual(s.support_radius({},.05,.01),0.)
        self.assertLess(s.support_radius(s.contrast(H,"a",16.),.05,.01),17*(-math.log(.05)/.01))

    def test_pool_and_history_difference_coefficients(self):
        H=("a","b","c");raw={("a",0.):.8,("a",1.):.7,("b",0.):.6,("b",1.):.55,
                           ("c",0.):.5,("c",1.):.45}
        D=lambda h:math.log(raw[h,0.]/raw[h,1.])/.01
        for c,expected in ((s.contrast(H),sum(D(h) for h in H)/3),
                           (s.contrast(H,"a",other="b"),D("a")-D("b"))):
            self.assertAlmostEqual(sum(float(v)*math.log(raw[k])/.01 for k,v in c.items()),expected,places=10)

    def test_shared_ruler_interval_covers_corners_and_interior(self):
        box=s.AffineBox(q.Interval(.08,.12),q.Interval(.88,.92))
        H=("a","b");u=.3
        raw={(h,d):q.Interval(.59+(.02 if h=="a" else 0)-.01*d,
                              .591+(.02 if h=="a" else 0)-.01*d)
             for h in H for d in (0.,1.,u)}
        c=s.contrast(H,"a",u)
        joint=s.joint_log_contrast(raw,box,c,floor=.05,dt=.01,subdivisions=4)
        rng=random.Random(11)
        for _ in range(250):
            a=rng.uniform(box.absent.lo,box.absent.hi)
            b=rng.uniform(box.established.lo,box.established.hi)
            values={k:(rng.uniform(iv.lo,iv.hi)-a)/(b-a) for k,iv in raw.items()}
            actual=sum(float(v)*math.log(values[k])/.01 for k,v in c.items())
            self.assertTrue(joint.lo<=actual<=joint.hi)
        pair={("a",0.):Fraction(1),("a",1.):Fraction(-1)}
        exact={("a",0.):point(.7),("a",1.):point(.694)}
        paired=s.joint_log_contrast(exact,box,pair,floor=.05,dt=.01)
        with localcontext() as ctx:
            ctx.prec=85
            for a in (.08,.12):
                value=((Decimal.from_float(.7)-Decimal.from_float(a))/
                       (Decimal.from_float(.694)-Decimal.from_float(a))).ln()/Decimal.from_float(.01)
                self.assertLessEqual(Decimal.from_float(paired.lo),value)
                self.assertGreaterEqual(Decimal.from_float(paired.hi),value)
        sham=box.normalized(exact["a",0.],.05);dose=box.normalized(exact["a",1.],.05)
        separate_width=(math.log(sham.hi/dose.lo)-math.log(sham.lo/dose.hi))/.01
        self.assertLess(paired.hi-paired.lo,separate_width/100)
        # Identical observed points yield a zero log contrast despite ruler uncertainty.
        Z={k:point(.6) for k in pair}
        self.assertEqual(s.joint_log_contrast(Z,box,pair,floor=.05,dt=.01),point(0.))

    def test_shared_ruler_guard_and_direct_c(self):
        box=s.AffineBox(q.Interval(.08,.12),q.Interval(.88,.92))
        c=s.joint_direct_c(q.Interval(.6,.61),q.Interval(.605,.62),box)
        self.assertEqual(c.lo,0.)
        self.assertGreaterEqual(c.hi,(.62-.6)/(.88-.12))
        pair={("a",0.):Fraction(1),("a",1.):Fraction(-1)}
        for bad in (.01,.13,.9):
            with self.assertRaises(ValueError):
                s.joint_log_contrast({("a",0.):point(.6),("a",1.):point(bad)},box,pair,floor=.05,dt=.01)
        with self.assertRaises(ValueError):s.joint_log_contrast({("a",0.):point(.6)},box,pair,floor=.05,dt=.01)
        with self.assertRaises(ValueError):s.AffineBox(q.Interval(.3,.6),q.Interval(.5,.9))
        # A design-wide raw gap is a support assumption, not a measured bound.
        L,span,dt,gap=.05,.25,.01,.001
        R=s.fixed_gap_rate_bound(gap,L,span,dt)
        self.assertGreaterEqual(R,math.log1p(gap/(L*span))/dt)

    def test_candidate_anchor_mean_intervals(self):
        blocks=[f"ruler_fit:{i}" for i in range(128)]
        rows=[(b,.10,.90,.15,.85) for b in blocks]
        out=s.anchor_mean_boxes(rows,blocks,alpha=.01)
        self.assertEqual(out["status"],"POINT_ONLY")
        self.assertEqual(out["family"],4)
        self.assertIsNotNone(out["boxes"])
        for x,m in zip(out["intervals"],(.10,.90,.15,.85)):
            self.assertLessEqual(x["lo"],m);self.assertGreaterEqual(x["hi"],m)
        self.assertIsNone(s.anchor_mean_boxes(rows[:1],blocks[:1],alpha=.01)["boxes"])
        with self.assertRaises(ValueError):s.anchor_mean_boxes(rows[:-1],blocks,alpha=.01)
        with self.assertRaises(ValueError):s.anchor_mean_boxes(rows[:-1]+rows[:1],blocks,alpha=.01)
        # Exact known two-point population, all four endpoints share the
        # same Bernoulli draw per block. Coverage does not rely on four
        # independent endpoint samples. This is a synthetic coverage check.
        n=64; ids=[f"ruler_fit:{i}" for i in range(n)]
        missed=0
        for k in range(n+1):
            sample=[(b,float(i<k),float(i<k),float(i>=k),float(i>=k)) for i,b in enumerate(ids)]
            result=s.anchor_mean_boxes(sample,ids,alpha=.05)
            if any(not x["lo"]<=.5<=x["hi"] for x in result["intervals"]):
                missed+=math.comb(n,k)
        self.assertGreater(missed,0)
        self.assertLessEqual(Fraction(missed,2**n),Fraction(.05))

    def test_exact_product_fixed_null_and_joint_error_conservatism(self):
        # Under the exact two-point null, exhaust all counts (binomial law).
        n=32;delta=.05;mass=Fraction(0)
        for k in range(n+1):
            rows=[point(.25)]*k+[point(-.25)]*(n-k)
            above=s.product_mean_rejects(rows,-1.,1.,0.,delta,tail="above")
            below=s.product_mean_rejects([point(-x.lo) for x in rows],-1.,1.,0.,delta,tail="below")
            self.assertEqual(above,below)
            if above:mass+=Fraction(math.comb(n,k),2**n)
        self.assertGreater(mass,0)
        self.assertLessEqual(mass,Fraction(delta))
        truth=[point(.25)]*n
        self.assertTrue(s.product_mean_rejects(truth,-1.,1.,0.,delta,tail="above"))
        self.assertFalse(s.product_mean_rejects([q.Interval(-.1,.3)]*n,-1.,1.,0.,delta,tail="above"))
        with self.assertRaises(ValueError):
            s.product_mean_rejects([point(1.01)],-1.,1.,0.,delta,tail="above")
        self.assertFalse(s.product_mean_rejects([point(-1.)]+truth,-1.,1.,0.,delta,tail="above"))

    def test_report_reproducible_no_execution_or_sample(self):
        path=Path(s.__file__).with_name("claim005_feasibility_report.json")
        report=json.loads(path.read_text())
        self.assertEqual(report,s.build_report())
        self.assertEqual(report["sha256"],q.digest({k:v for k,v in report.items() if k!="sha256"}))
        self.assertEqual(report["status"],"POWER_NOT_ESTABLISHED")
        self.assertFalse(report["empirical_execution_authorized"])
        self.assertIsNone(report["actual_registered_n"])
        self.assertFalse(t.EXECUTION_AUTHORIZED)
        for r in report["range_and_ideal_product"]:
            self.assertGreater(r["old_necessary_n"],r["algebraic_necessary_n"])
            self.assertGreater(r["ideal_product_blocks_at_allocated_tail_error"],4096)
        for x in report["single_contrast_power_sensitivity"]:
            exact=Fraction(int(x["accepted_binomial_mass_numerator"]),2**x["binomial_denominator_power_of_two"])
            if x["synthetic_mean"]==.075:
                self.assertLessEqual(exact,Fraction(x["per_tail_error"]))
            if x["hypothesized_support_radius"]>20:
                self.assertEqual(exact,0)
            if x["hypothesized_support_radius"]==2 and x["illustrative_blocks"]==4096 and x["synthetic_mean"]==0:
                self.assertGreater(exact,Fraction(99,100))


class OnsetTests(unittest.TestCase):
    def preparation(self):
        return o.PreparationDraw("synthetic:0",("calibration:0","calibration:0"),
             p.JointDraw(1,1,.1,1,1,.5,.95,.2),((.8,.1),(.3,.2)))

    def test_origin_replay_and_direct_deadline_guard(self):
        d=self.preparation();record=o.propagate_onset(d)
        self.assertEqual(record["origin"],"intervention_onset")
        self.assertNotEqual(record["onset_draw"],asdict(d.draw))
        kwargs={"expected_ids":["synthetic:0"],"calibration_roster":["calibration:0","calibration:1"]}
        draws,digest=o.reconcile_onsets([d],[record],**kwargs)
        self.assertEqual(asdict(draws[0]),record["onset_draw"])
        self.assertEqual(digest,q.digest([record]))
        result=o.conditional_deadline({"status":"POINT_ONLY"},[d],[record],1.,(0,1,10),
                                      force_verification_sha256="synthetic",**kwargs)
        self.assertEqual(result["status"],"POINT_ONLY")
        self.assertEqual(result["fixture_decision"]["status"],"INCONCLUSIVE")
        self.assertEqual(result["onset_inventory_sha256"],digest)
        with self.assertRaises(ValueError):o.reconcile_onsets([d.draw],[record],**kwargs)

    def test_rehashed_onset_substitutions_fail(self):
        d=self.preparation();record=o.propagate_onset(d)
        kwargs={"expected_ids":["synthetic:0"],"calibration_roster":["calibration:0","calibration:1"]}
        for key,value in (("origin","preparation_origin"),("onset_draw",asdict(d.draw)),
                          ("history",[[.8,0.]]),("preparation_sha256","a"*64)):
            altered=copy.deepcopy(record);altered[key]=value
            altered["sha256"]=q.digest({k:v for k,v in altered.items() if k!="sha256"})
            with self.assertRaises(ValueError):o.reconcile_onsets([d],[altered],**kwargs)
        with self.assertRaises(ValueError):o.reconcile_onsets([d],[],**kwargs)
        with self.assertRaises(ValueError):o.reconcile_onsets([d],[record],expected_ids=["synthetic:0","other"],
                                                              calibration_roster=kwargs["calibration_roster"])
        with self.assertRaises(ValueError):o.PreparationDraw("x",("calibration:0",),d.draw,())
        with self.assertRaises(ValueError):o.PreparationDraw("x",("confirmation:0",),d.draw,((.1,1),))


if __name__=="__main__":
    unittest.main()
