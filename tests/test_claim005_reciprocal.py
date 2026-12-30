"""Construction-only regressions; numeric point diagnostics are not proof."""
import json
import math
from pathlib import Path
import unittest

from experiments import claim005_reciprocal as r
from experiments import claim005_precision as p
from objectiva.dynamics import rhs

ROOT=Path(__file__).resolve().parents[1]/"experiments"


class ReciprocalTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report=json.loads((ROOT/"claim005_reciprocal_report.json").read_text())

    def test_accumulator_integral(self):
        self.assertAlmostEqual(r.simpson((0,.25,1),.5),1/3)
        with self.assertRaises(ValueError):
            r.simpson((1,2),1)
        with self.assertRaises(ValueError):
            r.exposure([(0,0,0)],[],1)

    def test_fixed_accumulator_holdout(self):
        a=self.report["accumulator_limit"]
        self.assertEqual(a["calibration_indices"],[0,1])
        self.assertEqual(a["held_out_indices"],[2,3,4,5])
        self.assertAlmostEqual(a["K"],2.182858,places=6)
        self.assertLess(a["predictions"][4],-.0006)
        self.assertEqual(a["targets"][4],0.)
        self.assertTrue(all(abs(x)==y for x,y in zip(a["signed_residuals"],a["absolute_residuals"])))

    def test_reciprocal_families(self):
        a=self.report["family_A"]["replays"][-1]
        b=self.report["family_B"]
        self.assertLess(max(map(abs,a["terminal_difference"][:2])),1e-8)
        self.assertLess(abs(a["external_exposure_difference"]),1e-8)
        self.assertGreater(abs(a["terminal_difference"][2]),.0004)
        self.assertAlmostEqual(a["terminal_difference"][2],a["objectiva_conditional_delta_A"],places=9)
        self.assertLess(abs(a["accumulator_conditional_delta"]),1e-8)
        self.assertLess(max(map(abs,b["terminal_difference"])),1e-10)
        self.assertGreater(abs(b["accumulator_conditional_delta"]),.0006)
        for row in (a,b):
            self.assertAlmostEqual(*row["cumulative_force"],places=12)
            self.assertGreater(min(row["minimum_forces"]),0)

    def test_dwell_exact_field(self):
        for t in (0.,.01,.16,1.):
            c,e,h=r.dwell_state(t)
            force=r.dwell_force(t)
            self.assertGreater(force,0)
            self.assertEqual(c,e)
            dc,de,da=rhs(r.a.P,(c,e,h),force)
            self.assertAlmostEqual(dc,de,places=14)
            self.assertEqual(da,0)
            self.assertAlmostEqual(dc,c*(r.a.P.alpha-(r.a.P.alpha+r.a.P.gamma)*c),places=14)

    def test_dwell_synthetic_separation(self):
        d=self.report["dwell"]
        self.assertLess(d["sharp_numerical_vs_analytical_max_difference"],1e-10)
        for row in d["width_rows"]:
            eps=row["epsilon"]
            self.assertAlmostEqual(row["dwell_conditional_loss"],eps*(-math.expm1(-.16))/4)
        e=d["width_rows"][1]
        self.assertGreater(e["dwell_max_sampled_CE_difference"],20*e["crossing_max_sampled_CE_difference"])
        self.assertFalse(self.report["empirical_execution_authorized"])

    def test_search_failure_accounting(self):
        rows=self.report["search_attempts"]
        self.assertEqual(len(rows),6)
        self.assertEqual(len({(x["c"],x["duration"]) for x in rows}),6)
        self.assertTrue(any(x["status"]=="SEARCH_FAILED" for x in rows))


class PrecisionTests(unittest.TestCase):
    def test_curvature_remainder(self):
        # Mixed slopes in a bank; entire dose range stays well above .2.
        d=.0025; z=(.1,-.1,.2); slope=(d,-d,d/2)
        def E(u):
            return sum(1/(1+math.exp(-x-u*y)) for x,y in zip(z,slope))/3
        for u in (.3,1.,1.4,4.,16.):
            actual=abs((math.log(E(0)/E(u))-u*math.log(E(0)/E(1)))/.01)
            self.assertLessEqual(actual,float(p.curvature_radius(d,u,.2,.01))+1e-13)
        self.assertEqual(p.curvature_radius(d,1,.2,.01),0)

    def test_multiplicity_and_arithmetic(self):
        family=p.fixed_family(3,5,5,3)
        self.assertEqual(family,1110)
        prefix=(0.,.3,.5,.8,1.,1.4)
        support=p.supports("original_box",prefix,("a","b","c"))
        result=p.required_n(prefix,family,support,1.,.01,.005,.005,.005)
        n=result["n"]
        self.assertGreater(n,800000)
        def margins(n):
            return p.gate_margins(n,prefix,family,support,1.,.01,.005,.005,.005)
        self.assertGreaterEqual(min(margins(n).values()),0)
        self.assertLess(min(margins(n-1).values()),0)

    def test_precision_cannot_fix_margin_slack(self):
        prefix=(0.,.3,1.)
        support=p.supports("linear_curvature",prefix,("a","b","c"))
        out=p.required_n(prefix,1110,support,.1,.01,.005,.005,.005)
        self.assertIsNone(out["n"])

    def test_curvature_never_enlarges_triangle(self):
        prefix=(0.,.3,1.,1.4,4.,16.)
        t=p.supports("linear_triangle",prefix,("a","b","c"))
        c=p.supports("linear_curvature",prefix,("a","b","c"))
        for u in t["residual"]:
            self.assertLessEqual(c["residual"][u],t["residual"][u])
        self.assertLess(c["residual"][1.],t["residual"][1.])

    def test_report_rejects_incompatible_signal(self):
        x=json.loads((ROOT/"claim005_precision_report.json").read_text())
        self.assertFalse(x["empirical_execution_authorized"])
        self.assertFalse(x["support_certified"])
        self.assertEqual(x["R36-07"],"OPEN")
        self.assertEqual(len(x["rows"]),len(x["supports"])*6*3)
        incompatible=[r for r in x["rows"] if not r[3]]
        self.assertTrue(incompatible)
        self.assertTrue(all(r[4][1] is None and r[5][1] is None for r in incompatible))
