import csv
import hashlib
import io
import json
import math
from fractions import Fraction as Q
from pathlib import Path
import unittest

from experiments import claim005_boundary as b
from experiments import claim005_ambiture as a
from objectiva.dynamics import rhs


class BoundaryExamination(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.r,cls.details=b.build_artifacts()
        cls.boundaries={x["manifest"]["name"]:x for x in cls.r["boundary_comparisons"]}

    def test_rounded_shape(self):
        eps=.05
        self.assertEqual(b.rounded_discrepancy(-eps,eps),0.)
        self.assertEqual(b.rounded_discrepancy(eps,eps),eps)
        self.assertEqual(b.rounded_discrepancy(0.,eps),eps/4)
        for i in range(-100,101):
            z=i/100
            for w in b.WIDTHS:
                expected=(0. if z<=-w else z if z>=w else (z+w)**2/(4*w)) if w else max(z,0)
                self.assertAlmostEqual(b.rounded_discrepancy(z,w),expected,places=14)
                self.assertGreaterEqual(b.smoothing_excess(z,w),0)
                self.assertLessEqual(b.smoothing_excess(z,w),w/4)
        self.assertEqual(b.rounded_rhs(a.P,(.5,.5,1),1,0),rhs(a.P,(.5,.5,1),1))

    def test_exact_boundary_accelerations(self):
        self.assertEqual(b.acceleration_at_boundary(a.P,Q(1,2),Q(1,20)),(Q(-1,40),Q(1,40),Q(-1,80)))
        for c in (Q(1,4),Q(1,2),Q(3,4)):
            dC,dE,dA=b.acceleration_at_boundary(a.P,c,Q(1,20))
            self.assertEqual(dC,8*c*(1-c)*dA)
            self.assertEqual(dE,-8*c*(1-c)*dA)

    def test_new_matched_pair(self):
        x=self.r["fourth_fixture"]
        self.assertEqual(x["initial"][0],.4)
        self.assertGreater(x["replays"]["objectiva"]["difference"],.0006)
        self.assertLess(max(x["matching_abs_CE"]),2e-11)
        self.assertAlmostEqual(*x["cumulative_force"],places=13)
        self.assertGreater(min(x["min_force"]),0)

    def test_all_five_old_controls_preserved(self):
        self.assertEqual(len(self.r["separated_region_controls"]),5)
        for row in self.r["separated_region_controls"]:
            for h in row["histories"]:
                self.assertGreater(h["sampled_min_abs_discrepancy"],.05)
                self.assertTrue(h["preparation_paths_identical"])
                self.assertTrue(h["release_paths_identical"])
        self.assertEqual(self.r["accepted_report_sha256"],
                         "b378a4e9e7940e258770ed902b7d00a965a90d3d92a885b3b546bd1b64da5b5c")

    def test_common_rate_and_gain_sensitivity(self):
        s=self.r["memory_rate_sweep"]
        roots=[row[0]["refined_rate"] for row in s["sampled_sign_reversals"]]
        for x,y in zip(roots,(.054676,.255010,.433558,.538343)):
            self.assertAlmostEqual(x,y,places=5)
        at03=next(x for x in s["probe_rates"] if x["rho"]==.03)
        self.assertTrue(all(v>0 for v in at03["deltas"][:4]))
        at1=next(x for x in s["probe_rates"] if x["rho"]==1.)
        self.assertTrue(all(v<0 for v in at1["deltas"][:4]))
        self.assertTrue(all(t>10*v for t,v in zip(s["objectiva_deltas"][:3],s["fixed_gain_max_same_sign"][:3])))
        cal=s["synthetic_calibration_only"]
        self.assertEqual(cal["calibration_indices"],[0,1])
        self.assertEqual(cal["held_out_indices"],[2,3,4,5])
        self.assertGreater(abs(cal["predicted_deltas"][4]),1e-4)
        self.assertEqual(s["objectiva_deltas"][4],0)
        self.assertGreater(s["common_same_positive_sign_rates"],0)

    def test_residual_sign_and_absolute_value(self):
        s=self.r["memory_rate_sweep"]
        targets=s["objectiva_deltas"]
        for key in ("synthetic_calibration_only","all_four_positive_oracle_only"):
            row=s[key]
            residuals=[v-t for v,t in zip(row["predicted_deltas"],targets)]
            self.assertEqual(row["signed_residuals"],residuals)
            self.assertEqual(row["absolute_residuals"],[abs(v) for v in residuals])
            self.assertLess(row["signed_residuals"][4],0)
            self.assertGreater(row["absolute_residuals"][4],0)

    def test_boundary_path_and_repeated_crossings(self):
        center=self.boundaries["offset_+0.000"]
        w=next(x for x in center["width_rows"] if x["epsilon"]==.05)
        for x,y in zip(center["sharp_final"],(.48904922,.45241871,1.)):
            self.assertAlmostEqual(x,y,places=7)
        for x,y in zip(w["rounded_final"],(.48896978,.45249422,.99942252)):
            self.assertAlmostEqual(x,y,places=7)
        self.assertGreater(w["checkpoint_max_abs_CE"],7e-5)
        rc=self.boundaries["repeated_crossings"]
        self.assertGreaterEqual(rc["sharp_sampled_sign_changes"],5)
        w=next(x for x in rc["width_rows"] if x["epsilon"]==.05)
        self.assertGreater(w["checkpoint_max_abs_CE"],2e-4)
        self.assertGreater(w["conditional_same_history_A_loss"],.001)
        self.assertEqual(len(self.boundaries),8)

    def test_resolution_and_analytical_bounds(self):
        for plan in self.boundaries.values():
            small=next(x for x in plan["width_rows"] if x["epsilon"]==.0001)
            self.assertLess(small["checkpoint_max_abs_CE"],1e-5)
            for w in plan["width_rows"]:
                self.assertGreaterEqual(w["conditional_same_history_A_loss"],0)
                self.assertLessEqual(w["conditional_same_history_A_loss"],w["conditional_analytical_bound"]+1e-10)
                self.assertLessEqual(w["checkpoint_max_abs_CE"],w["full_path_analytical_bound_evaluation"]+1e-10)
        for name in ("offset_-0.100","offset_+0.100"):
            w=next(x for x in self.boundaries[name]["width_rows"] if x["epsilon"]==.05)
            self.assertEqual(w["checkpoint_max_abs_CE"],0)
        self.assertEqual(b.trajectory_bound(a.P,0,1,1),0)
        self.assertTrue(0<=b.trajectory_bound(a.P,math.ulp(0.),.1,1)<=1)

    def test_complete_details_and_manifest(self):
        rate=list(csv.DictReader(io.StringIO(self.details["claim005_boundary_rate_grid.csv"])))
        self.assertEqual(len(rate),601)
        self.assertEqual([float(x["rho"]) for x in rate],list(b.RATES))
        paths=list(csv.DictReader(io.StringIO(self.details["claim005_boundary_paths.csv"])))
        for plan in self.boundaries.values():
            m=plan["manifest"]; name=m["name"]; digest=plan["manifest_sha256"]
            self.assertEqual(digest,hashlib.sha256(json.dumps(m,sort_keys=True,separators=(",",":")).encode()).hexdigest())
            x=[r for r in paths if r["fixture"]==name]
            n=8*len(m["amplitudes"])+1
            self.assertEqual(len(x),n*len(b.WIDTHS))
            for w in b.WIDTHS:
                y=[z for z in x if float(z["epsilon"])==w]
                self.assertEqual(len(y),n)
                self.assertTrue(all(z["manifest_sha256"]==digest for z in y))
                self.assertEqual(float(y[0]["time"]),0)
                self.assertAlmostEqual(float(y[-1]["time"]),m["duration"]*len(m["amplitudes"]))

    def test_replay_and_lock(self):
        root=Path(b.__file__).parent
        self.assertEqual(json.dumps(self.r,indent=2,sort_keys=True)+"\n",
                         (root/"claim005_boundary_report.json").read_text())
        for name,data in self.details.items():
            self.assertEqual(data.encode(),(root/name).read_bytes())
            self.assertEqual(hashlib.sha256(data.encode()).hexdigest(),self.r["detail_tables"][name]["sha256"])
        self.assertEqual(hashlib.sha256((root/"claim005_boundary_initial_report.json").read_bytes()).hexdigest(),
                         "f26ac6acc01854a56a145d809196531a40042bf2dc2093a23836204c17686ec7")
        for key in ("empirical_execution_authorized","new_width_registered","population_estimand_changed","formal_existence_verified"):
            self.assertFalse(self.r[key])
        self.assertIsNone(self.r["actual_registered_n"])

    def test_invalid_input(self):
        for eps in (-.1,1.1,math.inf,math.nan):
            with self.assertRaises(ValueError):
                b.smoothing_excess(0,eps)
        with self.assertRaises(ValueError):
            b.pulses((.5,.5,1),1,(-1,),1,8,.05)
        with self.assertRaises(ValueError):
            b.memory_delta((0,1),.1,1)
