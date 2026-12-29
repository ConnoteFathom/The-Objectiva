import json
import math
from fractions import Fraction as Q
from pathlib import Path
import unittest
from experiments import claim005_feedback_controls as f
from experiments import claim005_bounded_architecture as b
from experiments import claim005_pilot as p
from experiments import claim005_feasibility as s


class FeedbackControls(unittest.TestCase):
    def test_hard_update_matches_ce_projection(self):
        for state in (-1.99,-.1,0.,.1,1.99):
            for u in (0.,.5,1.5,16.):
                for feedback in (True,False):
                    w=((state/2,),(-state/2,))
                    target=0 if state>=0 or not feedback else 1
                    raw=b.reference_step(w,(((1.,),target),),(((1.,),1),),.1,u)
                    expected=max(-2.,min(2.,raw[0][0]-raw[1][0]))
                    self.assertAlmostEqual(f.hard_step(state,.1,u,2.,feedback=feedback),expected)
        with self.assertRaises(ValueError):
            f.hard_path(3.,.1,.5,2.,10,kick=(0,-2.))

    def test_positive_force_destinations_and_kick(self):
        positive=f.hard_path(.02,.1,.5,2.,1000)[-1]
        self.assertAlmostEqual(positive,math.log(2),places=10)
        self.assertEqual(f.hard_path(-.02,.1,.5,2.,1000)[-1],-2.)
        for start in (.02,-.02):
            self.assertEqual(f.hard_path(start,.1,1.5,2.,1000)[-1],-2.)
        self.assertEqual(f.hard_path(.02,.1,.5,.4,1000)[-1],.4)
        self.assertAlmostEqual(f.hard_path(-.02,.1,.5,2.,1000,feedback=False)[-1],math.log(2),places=10)
        self.assertAlmostEqual(f.hard_path(.02,.1,.5,2.,1000,kick=(500,-.1))[-1],positive,places=10)
        self.assertEqual(f.hard_path(.02,.1,.5,2.,1000,kick=(500,-1.))[-1],-2.)

    def test_fold_formula_and_local_coefficient(self):
        d=f.fold_parameters(.1);x=math.exp(d["s_c"])
        self.assertAlmostEqual((x-1)/(1+x*x),d["u_c"],places=15)
        self.assertAlmostEqual(d["p_c"],1/math.sqrt(2),places=15)
        self.assertAlmostEqual(d["local_passage_coefficient_updates"],52.8350800118,places=8)
        for shift in (-.3,-.01,0.,.01,.3):
            z=math.exp(d["s_c"]+shift)
            self.assertAlmostEqual(d["u_c"]-(z-1)/(1+z*z),
                                   d["u_c"]*(z-x)**2/(1+z*z),places=14)

    def test_smooth_passages_and_censor(self):
        r=[f.smooth_passage(e) for e in (1e-4,1e-6,1e-8)]
        self.assertEqual([x["updates"] for x in r],[5025,52577,528093])
        K=f.fold_parameters(.1)["local_passage_coefficient_updates"]
        self.assertGreater(abs(r[0]["normalized_passage"]-K),abs(r[-1]["normalized_passage"]-K))
        c=f.smooth_passage(1e-6,horizon=10)
        self.assertTrue(c["right_censored"]);self.assertIsNone(c["updates"])
        with self.assertRaises(ValueError):
            f.smooth_passage(0.)

    def test_identical_exponent_different_root(self):
        self.assertAlmostEqual(f.smooth_upper_readout(1),1/math.sqrt(2))
        self.assertGreater(f.smooth_upper_readout(.9),(1+math.sqrt(.1))/2)
        for ratio in (.25,.5,.9):
            prob=f.smooth_upper_readout(ratio);x=prob/(1-prob)
            self.assertAlmostEqual((x-1)/(1+x*x),ratio*f.fold_parameters(.1)["u_c"])

    def test_shared_draw_not_marginal_mix(self):
        D={"low":p.JointDraw(1,3,4,1,1,.01,.6,.4),
           "high":p.JointDraw(3,1,4,1,1,.01,.6,.4)}
        args=dict(sub_dose=.5,super_dose=.9,high_dose=5.,kick=.5)
        r=f.joint_profiles(D,**args)
        self.assertEqual(r["decision"],"POINT_ONLY")
        rows={x["member"]:x for x in r["rows"]}
        self.assertEqual(rows["high"]["high_force_to_critical_ratio"],"16/3")
        self.assertEqual(rows["low"]["high_force_to_critical_ratio"],"4")
        self.assertFalse(rows["low"]["feature1_strict_supercritical"])
        self.assertTrue(rows["high"]["feature1_strict_supercritical"])
        self.assertIsNone(rows["high"]["feature4_reduced_scalar_coefficient_only"])
        self.assertFalse(any(x["raw_threshold"]=="1" and x["kick_sufficient_bound"]=="3/4" for x in rows.values()))
        self.assertNotEqual(r["sha256"],f.joint_profiles(D,**{**args,"kick":.3})["sha256"])
        self.assertEqual(r["sha256"],f.joint_profiles(dict(reversed(tuple(D.items()))),**args)["sha256"])
        with self.assertRaises(ValueError):
            f.joint_profiles({},**args)
        # Equality does not count as return or a high force; no deadline.
        x=f.joint_signature(D["low"],Q(1,2),1,4,Q(1,4))
        self.assertFalse(x["feature1_strict_supercritical"])
        self.assertFalse(x["feature3_strict_small_kick"])
        self.assertIsNone(x["feature5_deadline_point_only"])

    def test_numeric_floor_no_relaxation(self):
        x=f.numerical_floor(Q(1,20),Q(1,20),1,Q(1,100000),Q(1,20))
        self.assertEqual(x["status"],"INCONCLUSIVE")
        self.assertEqual(x["registered_floor"],"1/20")
        self.assertEqual(x["computed_lower_bound"],"4999/100000")
        self.assertTrue(f.numerical_floor(Q(5001,100000),Q(8,10),1,
                                           Q(1,100000),Q(1,20))["conditional_domain_established"])
        self.assertFalse(f.numerical_floor(.6,1.,1.,.00001,.05)["conditional_domain_established"])
        old=float(b.log_rate_cap(0,0,1,Q(1,20),Q(1,100),numerical_raw_error=Q(1,100000)))
        adjusted=s._out(0,b.log_rate_cap(0,0,1,Q(4999,100000),Q(1,100),
                                            numerical_raw_error=Q(1,100000))).hi
        self.assertLess(old,math.log(.05001/.04999)/.01)
        self.assertGreaterEqual(adjusted,math.log(.05001/.04999)/.01)

    def test_geometry_cancellation(self):
        frame=b.FeatureFrame.build("a"*64,("t1","t2"),("p",),
                   {"t1":(2,),"t2":(-3,),"p":(2,)})
        r=f.frame_efficiency(frame)
        self.assertEqual(r["H"],"5");self.assertEqual(r["rows"][0]["signed_mean_over_H"],"0")
        orth=b.FeatureFrame.build("a"*64,("t",),("p",),{"t":(1,),"p":(-1,)})
        self.assertIsNone(f.frame_efficiency(orth)["rows"][0]["absolute_mean_over_H"])

    def test_report_and_lock(self):
        r=f.build_report()
        self.assertEqual(json.dumps(r,indent=2,sort_keys=True)+"\n",
            Path(f.__file__).with_name("claim005_feedback_controls_report.json").read_text())
        self.assertIsNone(r["actual_registered_n"])
        self.assertFalse(r["empirical_execution_authorized"])
        self.assertFalse(r["population_estimand_changed"])
        self.assertFalse(r["float32_certified"])
        self.assertEqual(r["status"],"POWER_NOT_ESTABLISHED")
        self.assertFalse(r["incompatible_marginal_pair"]["co_occurs_in_any_draw"])
