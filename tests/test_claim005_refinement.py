"""Step 6.7f synthetic proof-enclosure and provenance regression tests."""
from dataclasses import asdict, replace
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product
from math import comb
import copy
import hashlib
import json
from pathlib import Path
import random
import unittest

from experiments import claim005_displacement as d
from experiments import claim005_feasibility as s
from experiments import claim005_refinement as r
from experiments import claim005_onset as o
from experiments import claim005_pilot as p
from experiments import claim005_qualification as q
from experiments import claim005_trainer as t


def point(x):
    return q.Interval(x,x)


class DisplacementTests(unittest.TestCase):
    def test_sqrt_upper(self):
        for x in (Q(0),Q(1,10**40),Q(2),Q(64),Q(10**55,7),Q(1,300)):
            bound=d.sqrt_up(x)
            self.assertGreaterEqual(bound*bound,x)
            self.assertTrue(bound==0 or (bound-Q(1,10**12))**2<x)
        with self.assertRaises(ValueError):d.sqrt_up(-1)

    def test_bound_roster_and_tied_token(self):
        shape=d.BoundShape(4,context=3,layers=1,width=2,heads=1,mlp=3)
        caps=dict.fromkeys(d.roster(shape),0.);caps["token"]=2.;caps["final.b"]=3.
        delta=dict.fromkeys(caps,0.);delta["token"]=.25
        # With zero real LN gains and zero other tensors, output is
        # final bias times the tied embedding.
        mag,diff=d.logit_bounds(shape,caps,delta)
        self.assertEqual(mag,Q(6));self.assertEqual(diff,Q(3,4))
        zero=d.logit_bounds(shape,caps,dict.fromkeys(caps,0.))
        self.assertEqual(zero[1],0)
        with self.assertRaises(ValueError):d.logit_bounds(shape,{},delta)
        with self.assertRaises(ValueError):d.BoundShape(4,width=3,heads=2)

    def test_ce_and_step_guards(self):
        shape=d.BoundShape(len(p.vocabulary()))
        tiny=dict.fromkeys(d.roster(shape),.01)
        broad={k:8. if k.endswith(".g") else .5 if k.endswith(".b") else 3. for k in tiny}
        self.assertEqual(d.conditional_gap(shape,tiny,.001,0.)["raw_gap"],0.)
        self.assertLess(d.conditional_gap(shape,tiny,.001,.3)["raw_gap"],.00001)
        self.assertEqual(d.conditional_gap(shape,broad,.001,.3)["raw_gap"],1.)
        g=d.ce_gradient_caps(shape,tiny);self.assertEqual(set(g),set(tiny))
        self.assertTrue(all(v>=0 for v in g.values()))
        v=d.conditional_gap(shape,tiny,.001,.3,ordinary_caps=g,withdrawal_caps=g)
        self.assertTrue(v["used_supplied_gradient_caps"])
        self.assertFalse(v["population_support_established"]);self.assertFalse(v["float32_enclosed"])
        with self.assertRaises(ValueError):d.conditional_gap(shape,tiny,.001,.3,ordinary_caps=g)
        with self.assertRaises(ValueError):d.conditional_gap(shape,tiny,.001,-.3)


class RulerTests(unittest.TestCase):
    def test_joint_enclosure_high_precision(self):
        box=s.AffineBox(q.Interval(.08,.12),q.Interval(.88,.92))
        H=("a","b","c"); c=s.contrast(H,"a",1.4)
        raw={(h,u):q.Interval(.48+.02*i-.01*u,.481+.02*i-.01*u)
             for i,h in enumerate(H) for u in (0.,1.,1.4)}
        result=r.tight_ruler(raw,box,c,floor=.05,dt=.01,subdivisions=8)
        iv=result["interval"]; rng=random.Random(56)
        with localcontext() as ctx:
            ctx.prec=80
            for _ in range(200):
                a=Decimal.from_float(rng.uniform(.08,.12))
                raw_d={k:Decimal.from_float(rng.uniform(*[row.lo,row.hi])) for k,row in raw.items()}
                actual=sum((Decimal(v.numerator)/Decimal(v.denominator)*(raw_d[k]-a).ln() for k,v in c.items()),Decimal(0))/Decimal.from_float(.01)
                self.assertLessEqual(Decimal.from_float(iv.lo),actual)
                self.assertLessEqual(actual,Decimal.from_float(iv.hi))
        old=s.joint_log_contrast(raw,box,c,floor=.05,dt=.01)
        self.assertGreaterEqual(iv.lo,old.lo);self.assertLessEqual(iv.hi,old.hi)
        self.assertIsNone(result["coverage"])

    def test_fixed_anchor_and_degenerate_contrast(self):
        box=s.AffineBox(point(.10),point(.90))
        raw={"a":point(.61),"b":point(.60)}
        c={"a":Q(1),"b":Q(-1)}
        a=r.tight_ruler(raw,box,c,floor=.05,dt=.01)["interval"]
        with localcontext() as ctx:
            ctx.prec=80
            value=((Decimal.from_float(.61)-Decimal.from_float(.1))/(Decimal.from_float(.60)-Decimal.from_float(.1))).ln()/Decimal.from_float(.01)
            self.assertLessEqual(Decimal.from_float(a.lo),value)
            self.assertLessEqual(value,Decimal.from_float(a.hi))
        self.assertEqual(r.tight_ruler(raw,box,{},floor=.05,dt=.01)["interval"],point(0.))
        with self.assertRaises(ValueError):r.tight_ruler(raw,box,{"a":1},floor=.05,dt=.01)
        with self.assertRaises(ValueError):r.tight_ruler({"a":point(.01),"b":point(.6)},box,c,floor=.05,dt=.01)


    def test_fixed_ruler_excess_includes_outward_binary64_rounding(self):
        # Astra:S6.7f-01: exact contrast log(2). Compare certificates
        # to rational bounds on the actual log, not to rounded math.log.
        box=s.AffineBox(point(0.),point(1.))
        raw={"a":point(.5),"b":point(.25)}
        c={"a":Q(1),"b":Q(-1)}
        result=r.tight_ruler(raw,box,c,floor=.05,dt=1)
        iv=result["interval"]
        l,u=s.log_bounds(Q(2))
        self.assertLessEqual(Q(iv.lo),l)
        self.assertLessEqual(u,Q(iv.hi))
        self.assertGreaterEqual(Q(result["lower_excess_upper_bound"]),u-Q(iv.lo))
        self.assertGreaterEqual(Q(result["upper_excess_upper_bound"]),Q(iv.hi)-l)

    def test_intersection_preserves_exact_integer_time_step(self):
        # Astra:S6.7f-02: an accepted integer is not necessarily
        # exactly representable in binary64. Test both contrast signs.
        box=s.AffineBox(point(0.),point(1.))
        raw={"a":q.Interval(.5,.51),"b":point(.25)}
        for dt in (2**53+1,2**53+3):
            for sign in (1,-1):
                c={"a":Q(sign),"b":Q(-sign)}
                iv=r.tight_ruler(raw,box,c,floor=.05,dt=dt)["interval"]
                for x in (.5,.51):
                    l,u=s.log_bounds(Q(x)/Q(.25))
                    if sign==-1:l,u=-u,-l
                    self.assertLessEqual(Q(iv.lo),l/dt)
                    self.assertLessEqual(u/dt,Q(iv.hi))


class ProvenanceTests(unittest.TestCase):
    def test_complete_sampling_frame_bound(self):
        draw=o.PreparationDraw("draw:0",("calibration:0","calibration:0"),
             p.JointDraw(1,1,.1,1,1,.5,.95,.2),((.8,.1),(.3,.2)))
        record=o.propagate_onset(draw)
        kw={"fit_sha256":"1"*64,"resampling_spec_sha256":"2"*64}
        a=r.onset_frame(["draw:0"],["calibration:0","calibration:1"],**kw)
        b=r.onset_frame(["draw:0"],["calibration:0","calibration:2"],**kw)
        sa,ha=r.bound_onsets([draw],[record],a,expected_frame_sha256=a["sha256"])
        sb,hb=r.bound_onsets([draw],[record],b,expected_frame_sha256=b["sha256"])
        self.assertEqual(sa,sb);self.assertNotEqual(ha,hb)
        with self.assertRaises(ValueError):r.bound_onsets([draw],[record],b,expected_frame_sha256=a["sha256"])
        with self.assertRaises(ValueError):r.bound_onsets([draw],[],a,expected_frame_sha256=a["sha256"])
        alt=copy.deepcopy(record);alt["origin"]="preparation_origin"
        alt["sha256"]=q.digest({k:v for k,v in alt.items() if k!="sha256"})
        with self.assertRaises(ValueError):r.bound_onsets([draw],[alt],a,expected_frame_sha256=a["sha256"])
        bound=r.bound_deadline({"status":"POINT_ONLY"},[draw],[record],a,1.,(0,1,10),
                               expected_frame_sha256=a["sha256"],force_verification_sha256="synthetic")
        self.assertEqual(bound["status"],"POINT_ONLY")
        self.assertEqual(bound["onset_inventory_sha256"],ha)

    def test_block_duplication_and_frozen_analysis(self):
        assignments={f"b:{i}":q.digest(["assignment",i]) for i in range(5)}
        design={"lo":0.,"hi":1.,"null":.5,"delta":.05,"tail":"above","stakes":[1.]}
        frame=r.block_frame(assignments,"a"*64,design=design)
        rows=[r.BlockSummary(k,v,q.digest(["evidence",k]),point(1.)) for k,v in assignments.items()]
        call=lambda x:r.block_product(x,frame,expected_frame_sha256=frame["sha256"])
        self.assertTrue(call(rows)["candidate_rejects"])
        self.assertEqual(call(rows)["status"],"POINT_ONLY")
        self.assertEqual(call(rows),call(rows[::-1]))
        for bad in (rows[:-1],[rows[0]]*5,
                    rows[:-1]+[replace(rows[-1],evidence_sha256=rows[0].evidence_sha256)],
                    rows[:-1]+[replace(rows[-1],assignment_sha256="b"*64)]):
            with self.assertRaises(ValueError):call(bad)
        alt=r.block_frame(assignments,"a"*64,design={**design,"stakes":[.5]})
        with self.assertRaises(ValueError):r.block_product(rows,alt,expected_frame_sha256=frame["sha256"])


class ProductTests(unittest.TestCase):
    def test_mixture_null_exact_binomial(self):
        for n,mu,tail in product((4,8,16),(.25,.5,.75),("above","below")):
            if tail=="above" and mu>.5 or tail=="below" and mu<.5:continue
            prob=Q(0);m=Q(mu);delta=.05
            for k in range(n+1):
                rows=[point(0.)]*(n-k)+[point(1.)]*k
                if r.fractional_product(rows,0.,1.,.5,delta,tail=tail,stakes=(1.,.5,.25)):
                    prob+=comb(n,k)*m**k*(1-m)**(n-k)
                self.assertEqual(r.fractional_product(rows,0.,1.,.5,delta,tail=tail,stakes=(1.,)),
                                 s.product_mean_rejects(rows,0.,1.,.5,delta,tail=tail))
            self.assertLessEqual(prob,Q(delta))
        # Interval covering true outcome cannot turn a non-reject into
        # a reject by conservative endpoint selection.
        self.assertFalse(r.fractional_product([q.Interval(0.,1.)]*20,0.,1.,.5,.05,tail="above",stakes=(1.,.5)))
        with self.assertRaises(ValueError):r.fractional_product([point(1.1)],0.,1.,.5,.05,tail="above",stakes=(1.,))
        with self.assertRaises(ValueError):r.fractional_product([point(1.)],0.,1.,.5,.05,tail="above",stakes=(1.,1.))

    def test_noise_cliff_and_relative_tolerance(self):
        R=s.support_radius(s.contrast(("a","b","c"),"a",.3),.05,.01)
        self.assertFalse(r.balanced_growth(R,.05,6.,.05/2220,1.)["positive_growth"])
        self.assertTrue(r.balanced_growth(R,.05,6.,.05/2220,.5)["positive_growth"])
        self.assertGreater(s._ideal_product_n(R,.015,.05/2220),s._ideal_product_n(R,.05,.05/2220))
        # Independent small exact enumeration of the synthetic mixture
        # power count interval against the direct point-row helper.
        n=12;mu=.0;noise=.125
        fixture=r.mixture_power(n,2.,mu,noise,.05,.05,(1.,.5))
        mass=0
        for k in range(n+1):
            rows=[point(mu-noise)]*(n-k)+[point(mu+noise)]*k
            if all(r.fractional_product(rows,-2.,2.,null,.05,tail=tail,stakes=(1.,.5))
                   for null,tail in ((-.05,"above"),(.05,"below"))):
                mass+=comb(n,k)
        self.assertEqual(int(fixture["accepted_binomial_mass_numerator"]),mass)

    def test_initial_report_preserved_and_correction_narrow(self):
        path=Path(r.__file__).with_name("claim005_refinement_initial_report.json")
        data=path.read_bytes()
        self.assertEqual(hashlib.sha256(data).hexdigest(),
                         "9d104b7bd29862286c76cfa30310240ac1f366fd19d8a92896434ee222314e7e")
        initial=json.loads(data)
        corrected=json.loads(path.with_name("claim005_refinement_report.json").read_text())
        # No change to the conditional intervals, power calculations,
        # feasibility conclusions, or other bound inputs.
        for old,new in zip(initial["conditional_ruler"],corrected["conditional_ruler"],strict=True):
            for key in ("lower_excess_upper_bound","upper_excess_upper_bound"):
                self.assertGreaterEqual(new["new"][key],old["new"][key])
                new["new"][key]=old["new"][key]
        self.assertEqual(set(initial["source_sha256"]),set(corrected["source_sha256"]))
        for key in initial["source_sha256"]:
            if key!="claim005_refinement.py":
                self.assertEqual(initial["source_sha256"][key],corrected["source_sha256"][key])
        corrected["source_sha256"]=initial["source_sha256"]
        corrected["sha256"]=initial["sha256"]
        self.assertEqual(initial,corrected)

    def test_report_replay_and_scope(self):
        report=json.loads(Path(r.__file__).with_name("claim005_refinement_report.json").read_text())
        self.assertEqual(report,r.build_report())
        self.assertEqual(report["sha256"],q.digest({k:v for k,v in report.items() if k!="sha256"}))
        self.assertEqual(report["status"],"POWER_NOT_ESTABLISHED")
        self.assertIsNone(report["actual_registered_n"]);self.assertFalse(report["product_method_adopted"])
        self.assertFalse(report["empirical_execution_authorized"]);self.assertFalse(t.EXECUTION_AUTHORIZED)
        for row in report["conditional_ruler"]:
            self.assertLess(row["new"]["interval"]["hi"],row["old"]["hi"])
        for row in report["single_contrast_synthetic_power"]:
            prob=Q(int(row["accepted_binomial_mass_numerator"]),2**row["denominator_power_of_two"])
            if row["mean"]>.05:self.assertLessEqual(prob,Q(row["per_tail_error"]))
        self.assertTrue(all(row["raw_gap"]==1. for row in report["conditional_displacement"]
                            if row["hypothetical_envelope"]=="illustrative_norm_scale"))


if __name__=="__main__":
    unittest.main()
