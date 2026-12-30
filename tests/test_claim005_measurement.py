"""Candidate uncertainty construction, synthetic data and arithmetic only."""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
import json
import math
from pathlib import Path
import random
import unittest

from experiments import claim005_bounded_architecture as a
from experiments import claim005_feasibility as s
from experiments import claim005_measurement as m
from experiments import claim005_measurement_report as report
from experiments import claim005_population_support as u
from experiments import claim005_pilot as p
from experiments import claim005_qualification as q
from experiments import claim005_trainer as t
from tests.test_claim005_trainer_contract import metadata, optimizer, signed


def logits(ch,prob):
    pos,neg,_=p.response_slots("instrument",ch)
    row=dict.fromkeys(p.vocabulary(),-30.)
    row[pos]=math.log(prob);row[neg]=math.log1p(-prob)
    return row


def bank(c,e):
    return {r:{"C":logits("C",c),"E":logits("E",e)} for r in ("probe_fit","bank1","bank2","reference")}


def anchor_archive(manifest,stage):
    spec=next(b for b in manifest["blocks"] if b["stage"]==stage)
    body={**metadata(manifest,spec),"shortcuts":[]}
    for cell in p.anchor_contract():
        _,c,e=cell
        body["records"].append({"cell":cell,"weights":"c"*64,"optimizer":optimizer(steps=200),
                                "logits":bank(.1+.8*c,.1+.8*e)})
    for cell in p.shortcut_contract("instrument"):
        row=dict.fromkeys(p.vocabulary(),-30.)
        row[cell["positive_response"]]=3. if cell["expected_positive"] else 0.
        row[cell["negative_response"]]=0. if cell["expected_positive"] else 3.
        body["shortcuts"].append({"cell":cell["id"],"logits":row})
    return signed(body)


def force_archive(manifest):
    spec=next(b for b in manifest["blocks"] if b["stage"]=="force_select")
    body=metadata(manifest,spec);init=optimizer("sgd",.01,0)
    for hist in manifest["histories"]:
        for dose in manifest["doses"]:
            start=bank(.5,.7);end=bank(.5,.7*math.exp(-dose*.01))
            body["records"].append({"history":hist["id"],"rate":.01,"dose":dose,"arm":"sgd",
                "initial_weights":"d"*64,"initial_optimizer":init,"final_weights":"e"*64,
                "final_optimizer":{**init,"steps":10},
                "losses":[{"ordinary_loss":1.,"withdrawal_loss":1.,"objective":1.+dose}]*10,
                "checkpoints":[{"tick":i,"logits":start if i==0 else end,"weights":"d"*64 if i==0 else "e"*64,
                                "optimizer":{**init,"steps":i}} for i in range(11)]})
    return signed(body)


class MeasurementTests(unittest.TestCase):
    def test_exponential_bounds(self):
        with localcontext() as ctx:
            ctx.prec=100
            for x in (0.,.00001,.5,1.,1.1,7.,63.,79.,80.,100.,1000.):
                lo,hi=m.exp_negative(x)
                truth=(-Decimal.from_float(x)).exp()
                self.assertLessEqual(Decimal(lo.numerator)/lo.denominator,truth)
                self.assertGreaterEqual(Decimal(hi.numerator)/hi.denominator,truth)
        with self.assertRaises(ValueError):m.exp_negative(-1)
        with self.assertRaises(ValueError):m.exp_negative(True)

    def test_full_probability_arithmetic(self):
        rng=random.Random(82)
        with localcontext() as ctx:
            ctx.prec=100
            for _ in range(40):
                logits={i:rng.uniform(-90,90) for i in range(7)}
                lo,hi=m.mass_bounds(logits,(0,2,4))
                w={i:Decimal.from_float(x).exp() for i,x in logits.items()}
                v=sum(w[i] for i in (0,2,4))/sum(w.values())
                self.assertLessEqual(Decimal(lo.numerator)/lo.denominator,v)
                self.assertGreaterEqual(Decimal(hi.numerator)/hi.denominator,v)

    def test_mass_and_mapping(self):
        rows=logits("E",.85)
        out=m.readout_bounds(rows,"instrument","E")
        self.assertTrue(m.qualified_mass(out))
        cell=next(c for c in p.shortcut_contract("instrument") if c["channel"]=="E" and c["variant"]=="exchange")
        swapped=m.readout_bounds(rows,"instrument","E",shortcut=cell["id"])
        self.assertAlmostEqual(swapped["pair"].lo,.15)
        bad=dict(rows);bad[next(x for x in rows if x not in ("yes","no"))]=50.
        self.assertFalse(m.qualified_mass(m.readout_bounds(bad,"instrument","E")))
        bad.pop("yes")
        with self.assertRaises(ValueError):m.readout_bounds(bad,"instrument","E")

    def test_bank_envelope_fail_closed(self):
        box=s.AffineBox(q.Interval(.099,.101),q.Interval(.899,.901))
        value=m.bank_bounds(bank(.5,.7),{"C":box,"E":box},floor=.05)
        self.assertEqual(value["status"],"POINT_ONLY")
        self.assertLess(value["hull"]["C"]["normalized"].lo,.5)
        self.assertGreater(value["hull"]["C"]["normalized"].hi,.5)
        fail=m.bank_bounds(bank(.5,.11),{"C":box,"E":box},floor=.05)
        self.assertEqual(fail["status"],"INCONCLUSIVE")
        self.assertEqual(len(fail["failures"]),4)
        self.assertNotIn("normalized",fail["hull"]["E"])

    def test_paired_contrasts_preserve_all_prefix_cells(self):
        box=s.AffineBox(q.Interval(.099,.101),q.Interval(.899,.901))
        boxes={"C":box,"E":box};histories=("a","b");doses=(0.,1.)
        values={(h,u,tick):m.bank_bounds(bank(.5,.7-.01*u*tick),boxes,floor=.05)
                for h in histories for u in doses for tick in (0,1)}
        out=m.paired_contrasts(values,histories,doses,boxes,floor=.05,dt=.01)
        self.assertEqual(out["status"],"POINT_ONLY")
        exact=math.log(.6/.59)/.01
        self.assertLessEqual(out["pool"].lo,exact)
        self.assertGreaterEqual(out["pool"].hi,exact)
        for row in out["cells"]:
            self.assertLessEqual(row["residual"].lo,0.)
            self.assertGreaterEqual(row["residual"].hi,0.)
            self.assertEqual(row["direct_C"],q.Interval(0.,0.))
        values["a",1.,1]=None
        self.assertEqual(m.paired_contrasts(values,histories,doses,boxes,floor=.05,dt=.01)["status"],"INCONCLUSIVE")
        del values["a",1.,1]
        with self.assertRaises(ValueError):
            m.paired_contrasts(values,histories,doses,boxes,floor=.05,dt=.01)

    def test_ruler_uncertainty_and_boundary(self):
        low,_=report.anchor_fixture(16,.01,8)
        high,_=report.anchor_fixture(128,.01,64)
        self.assertIsNone(low["boxes"])
        self.assertIsNotNone(high["boxes"])
        self.assertEqual(high["family"],8)
        self.assertLess(high["radius"],low["radius"])
        rows=m.boundary_diagnostic()["rows"]
        self.assertEqual([x["qualified_domain"] for x in rows],[False,True,True,True,False])
        with self.assertRaises(ValueError):m.ruler_boxes([],["ruler_fit:0"],.01)

    def test_real_archive_interfaces_fail_closed_without_coverage(self):
        plan=t.plan(dict.fromkeys(t.STAGES,1),rates=(.01,),doses=p.FORCE_DOSES)
        fit=anchor_archive(plan,"ruler_fit")
        verify=anchor_archive(plan,"instrument_verify")
        force=force_archive(plan)
        artifact=m.archive_ruler([fit],plan,.01)
        self.assertIsNone(artifact["boxes"])
        self.assertFalse(artifact["coverage_registered"])
        checked=m.instrument_measurements([verify],[fit],plan,.01)
        self.assertEqual(len(checked["rows"]),len(p.anchor_contract()))
        self.assertEqual(len(checked["shortcuts"]),len(p.shortcut_contract("instrument")))
        self.assertEqual(checked["status"],"INCONCLUSIVE")
        measured=m.force_measurements([force],[fit],plan,.01,"force_select",.05)
        self.assertEqual(measured["status"],"INCONCLUSIVE")
        self.assertEqual(len(measured["rows"]),3*len(p.FORCE_DOSES)*2)
        self.assertEqual(len(measured["rows"]),len(measured["failures"]))
        with self.assertRaises(ValueError):m.archive_ruler([verify],plan,.01)
        with self.assertRaises(ValueError):m.force_measurements([], [fit],plan,.01,"force_select",.05)
        with self.assertRaises(ValueError):m.force_measurements([force],[fit,fit],plan,.01,"force_select",.05)

    def test_segment_bound_and_unknown_architecture(self):
        ds=(0,Q(3,10),Q(1,2),Q(4,5),1,Q(7,5))
        self.assertEqual(u.segment_floor(Q(1,80),Q(1,400),ds),Q(399999,32000000))
        with self.assertRaises(ValueError):u.checked_precision_support("typo",ds,("h1","h2"))
        with self.assertRaises(ValueError):u.segment_floor(.1,.01,(0,.3,.5))

    def test_uniform_support_and_reference_replay(self):
        fixture=report.support_fixture()
        narrow=fixture["conditional"];wide=fixture["wide_envelope"]
        self.assertEqual(narrow["status"],"CONDITIONAL_SUPPORT")
        self.assertFalse(narrow["population_generation_certified"])
        self.assertFalse(narrow["numerical_execution_certified"])
        self.assertEqual(wide["status"],"INCONCLUSIVE")
        self.assertIsNone(wide["support"])
        self.assertEqual(fixture["complete_reference_block"]["status"],"POINT_ONLY")
        self.assertEqual(fixture["outside_envelope_reference_block"]["status"],"INCONCLUSIVE")
        self.assertEqual(len(fixture["complete_reference_block"]["rows"]),12)
        self.assertEqual(len(fixture["outside_envelope_reference_block"]["rows"]),12)
        for r in fixture["reference_rows"]:
            candidates=[x for x in narrow["rows"] if x["dose"]==r["dose"]]
            for c in candidates:
                self.assertLessEqual(c["raw_bank"]["lo"],r["reference_bank"]["lo"])
                self.assertGreaterEqual(c["raw_bank"]["hi"],r["reference_bank"]["hi"])

    def test_one_shot_reference_dose_inventory(self):
        ordinary=report.support_fixture()["complete_reference_block"]
        replay=report.support_fixture(iterator=True)["complete_reference_block"]
        self.assertEqual(ordinary,replay)
        self.assertEqual(len(replay["rows"]),12)
        self.assertEqual(len({(r["history"],r["dose"]) for r in replay["rows"]}),12)

    def test_nonrepresentable_dose_rejected(self):
        # The helper's accepted recorded IDs are binary64. No rational
        # dose may silently round onto another identifier.
        for doses in ((Q(0),Q(1),Q(1)+Q(1,2**55)),(0,Q(3,10),1),(0,1,2**2000)):
            with self.assertRaisesRegex(ValueError,"exact recorded identity"):
                u.dose_inventory(doses)
        self.assertEqual(u.dose_inventory(iter((0.,.3,1.,1.4))),
                         tuple(map(Q,(0.,.3,1.,1.4))))

    def test_intersect_only_valid_support(self):
        self.assertEqual(u.intersect_true_support(q.Interval(-.1,.2),.15),q.Interval(-.1,.15))
        with self.assertRaises(ValueError):u.intersect_true_support(q.Interval(.2,.3),.15)

    def test_report_lock_and_null(self):
        path=Path(report.__file__).with_name("claim005_measurement_report.json")
        r=json.loads(path.read_text())
        self.assertFalse(r["empirical_execution_authorized"])
        self.assertFalse(r["method_adopted"])
        self.assertEqual(r["R36-07"],"OPEN")
        null=r["coverage_fixtures"][-1]
        self.assertEqual(null["span_qualified_probability"],"0")
        self.assertGreater(Q(null["exact_noncoverage"]),0)
        self.assertLess(Q(null["exact_noncoverage"]),Q(1,100))
