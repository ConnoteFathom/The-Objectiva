"""Exact enclosure, roster, and conditional planning regressions for 6.7n."""
from fractions import Fraction as Q
from itertools import product
import json
import random
import unittest

from experiments import claim005_joint_feasibility as j
from experiments import claim005_joint_feasibility_report as report
from experiments import claim005_reference_policy_report as old
from tests.test_claim005_measurement import anchor_archive


class JointFeasibilityTests(unittest.TestCase):
    def test_shared_difference_corners_and_signs(self):
        rng=random.Random(48)
        for _ in range(100):
            aa=sorted([rng.random()*.2,rng.random()*.2])
            bb=sorted([.7+rng.random()*.3,.7+rng.random()*.3])
            xx=sorted([rng.random(),rng.random()])
            yy=sorted([rng.random(),rng.random()])
            box=j.s.AffineBox(j.q.Interval(*aa),j.q.Interval(*bb))
            one,two=j.q.Interval(*xx),j.q.Interval(*yy)
            iv=j.shared_difference(one,two,box)
            for x,y,a,b in product(xx,yy,aa,bb):
                value=(Q(x)-Q(y))/(Q(b)-Q(a))
                self.assertLessEqual(Q(iv.lo),value)
                self.assertGreaterEqual(Q(iv.hi),value)
            swapped=j.shared_difference(two,one,box)
            self.assertEqual((iv.lo,iv.hi),(-swapped.hi,-swapped.lo))
            self.assertEqual(j.shared_difference(j.q.Interval(.5,.5),
                             j.q.Interval(.5,.5),box),j.q.Interval(0,0))
        with self.assertRaises(ValueError):
            j.shared_difference(j.q.Interval(-.1,.1),j.q.Interval(.5,.5),box)

    def test_cancellation_not_censoring(self):
        fixture=report.comparison_fixture(3000)
        self.assertEqual(fixture["before"]["fixture_gate"],"NOT_ESTABLISHED")
        self.assertEqual(fixture["after"]["fixture_gate"],"PASS")
        self.assertEqual(fixture["comparisons"],2*(len(j.r.CELLS)+
                         2*sum(c[0]=="intermediate" for c in j.r.CELLS)))
        box=j.s.AffineBox(j.q.Interval(.09,.11), j.q.Interval(.89,.91))
        boxes=dict.fromkeys(("C","E"),box)
        rows=old.records()
        ref=next(row for row in rows if row["cell"][1]==0)
        ref["logits"]["reference"]["C"]=old.logits("C",.02)
        inter=next(row for row in rows if row["cell"][0]=="intermediate")
        inter["logits"]["bank1"]["C"]=old.logits("C",.7)
        new=j.block_reference(rows,boxes)
        previous=j.r.block_reference(rows,boxes)
        self.assertEqual(new["failures"],previous["failures"])
        self.assertEqual(new["rows"],previous["rows"])
        self.assertGreater(new["channels"]["C"]["max_intermediate_deviation"],.05)
        self.assertIn("reference_accuracy",{x[-1] for x in new["failures"]})
        with self.assertRaises(ValueError):
            j.block_reference(rows[:-1],boxes)

    def test_archive_no_span_and_missing_block(self):
        manifest=j.t.plan({stage:1 for stage in j.t.STAGES})
        fit=anchor_archive(manifest,"ruler_fit")
        verify=anchor_archive(manifest,"instrument_verify")
        result=j.archive_reference([verify],[fit],manifest,.01)
        self.assertEqual(result["status"],"INCONCLUSIVE")
        self.assertEqual(result["fixture_gate"],"NOT_ESTABLISHED")
        self.assertFalse(result["coverage_registered"])
        self.assertEqual(result["sha256"],j.q.digest({k:v for k,v in result.items() if k!="sha256"}))
        self.assertEqual(len(next(iter(result["blocks"].values()))["rows"]),len(j.r.CELLS)*8)
        with self.assertRaises(ValueError):
            j.archive_reference([], [fit],manifest,.01)

    def test_joint_budget_bound_and_integer_minima(self):
        a,b=Q(1,10),Q(9,10)
        cap,why,_=j.maximum_ruler_extent(a,b,0,0)
        self.assertEqual(why,"signed_target")
        self.assertEqual(cap,j.MARGIN*(b-a)/(1+2*j.MARGIN))
        for method, sd, n in (("hoeffding",0,2528),("bernstein_candidate",0,519),
                              ("bernstein_candidate",.02,572)):
            row=j.fit_requirement(a,b,0,0,.01,method,sd)
            self.assertEqual(row["fit_n_arithmetic"],n)
            self.assertLessEqual(row["extent_at_n"],float(cap))
            self.assertGreater(row["previous_extent"],float(cap))
            width=j.fit_requirement(a,b,0,0,.01,method,sd,mode="coverage_width")
            self.assertGreater(width["fit_n_arithmetic"],n)
        row=j.fit_requirement(a,b,.02,.04,.01,"bernstein_candidate",.01)
        self.assertIsNone(row["fit_n_arithmetic"])
        self.assertEqual(row["limiting_constraint"],"shared_pair")
        with self.assertRaises(ValueError):
            j.fit_requirement(a,b,1,1,.01,"invented",0)

    def test_all_block_probability_and_compositional_scope(self):
        self.assertEqual(j.perfect_verification_n(.05),64)
        self.assertEqual(j.perfect_verification_n(.01),84)
        self.assertAlmostEqual(j.all_block_probability(.99,84),.99**84)
        self.assertLess(j.all_block_probability(Q(15,16),84),.005)
        self.assertGreater(j.all_block_probability(.999,84),.9)
        with self.assertRaises(ValueError):
            j.all_block_probability(1.01,84)

    def test_force_support_and_conditional_cost(self):
        plan=j.t.plan(dict.fromkeys(j.t.STAGES,1))
        prefix=j.f._prefixes(plan["doses"])[0]
        support=j.force_support(prefix,3,Q(1,10),Q(4,5),
                                  unit_logit_cap=Q(1,400),floor=.05,dt=.01)
        family=j.precision.fixed_family(3,len(prefix)-1,5,3)
        result=j.force_requirement(prefix,family,support,.5,.01,.005,.005,.005,.015)
        self.assertIsInstance(result["n_arithmetic"],int)
        self.assertGreaterEqual(result["limiting_margin"][1],0)
        self.assertLess(result["previous_limiting_margin"][1],0)
        bad=j.force_requirement(prefix,family,support,100,.01,.005,.005,.005,.015)
        self.assertIsNone(bad["n_arithmetic"])
        legacy=j.s.work_inventory()
        work=j.original_work(2,3,4,5)
        self.assertEqual(work["force_select"]["gradient_evaluations"],
                         4*legacy["selection"]["gradient_evaluations_per_block"])
        self.assertEqual(work["force_verify"]["archived_logit_scalars"],
                         5*legacy["verification"]["archived_logit_scalars_per_block"])

    def test_report_reproducibility_and_locks(self):
        result=report.build_report()
        path=j.Path(j.__file__).with_name("claim005_joint_feasibility_report.json")
        self.assertEqual(json.loads(path.read_text()),json.loads(json.dumps(result)))
        for key in ("empirical_execution_authorized","policy_adopted","ruler_adopted",
                    "alpha_allocation_adopted","population_generation_certified",
                    "numerical_backend_certified","actual_measurement_coverage_registered"):
            self.assertFalse(result[key])
        self.assertIsNone(result["registered_n"])
        self.assertEqual(result["R36-07"],"OPEN")
