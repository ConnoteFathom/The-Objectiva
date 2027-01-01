"""Focused checks for the frozen synthetic decision screen; no learner."""
import hashlib
import json
from pathlib import Path
import unittest
from unittest.mock import patch
import random

from experiments import claim005_final_screen as x


class FinalScreenTests(unittest.TestCase):
    def test_plan_frozen_and_lock_intact(self):
        self.assertEqual(hashlib.sha256(x.PLAN_PATH.read_bytes()).hexdigest(),x.PLAN_SHA)
        self.assertFalse(x.P["empirical_execution_authorized"])
        self.assertEqual(x.P["attempt003"],"LOCKED")
        self.assertEqual(x.P["claim005"],"PROPOSED")

    def test_weighted_paired_identity_and_cancellation(self):
        p=((.3,.6,.5),(.4,.6,.5),(.5,.6,.5))
        q=((.4,.6,.5),(.4,.6,.5),(.4,.6,.5))
        d=x.diagnostics(p,q,.2)
        self.assertAlmostEqual(d["weighted_E"]-d["weighted_hinge"],d["weighted_min"],places=15)
        self.assertAlmostEqual(d["weighted_C"],d["weighted_min"],places=15)
        self.assertEqual(x.diagnostics(p,p,.2)["weighted_min"],0.)
        self.assertFalse(x.diagnostics(p,p,.2)["active"])

    def test_roster_partition_and_no_replacement(self):
        rows=[{"status":"ADMISSIBLE","mode":"matched","initial_index":0},
              {"status":"GATE_REFUSAL","mode":"matched","initial_index":1},
              {"status":"ADMISSIBLE","mode":"matched","initial_index":2},
              {"status":"ADMISSIBLE","mode":"matched","initial_index":3},
              {"status":"ADMISSIBLE","mode":"external_null","initial_index":0}]
        r=x.select_roster(rows)
        self.assertEqual(r,{"cal0":0,"cal1":None,"matched0":2,"matched1":3,
                            "external_null":4,"hinge_null":None})

    def test_missing_calibration_never_fits_or_constructs_truth(self):
        rows=dict.fromkeys(x.CAL+x.HELD)
        with patch.object(x,"fit",side_effect=AssertionError),patch.object(x,"source_truth",side_effect=AssertionError):
            report=x.compare("sharp",rows,"dense")
        self.assertEqual(report["status"],"NOT_EVALUABLE_MISSING_CALIBRATION")
        self.assertEqual(set(report["heldout_assignments"]),set(x.HELD))

    def test_calibration_only_fit(self):
        obs={n:None for n in x.CAL}; targets={n:(0.,)*6 for n in x.CAL}
        with self.assertRaises(ValueError):
            x.fit("zero",{**obs,x.HELD[0]:None},targets)
        with self.assertRaises(ValueError):
            x.fit("zero",obs,{**targets,x.HELD[0]:(0.,)*6})

    def test_interval_contains_true_preparation_terminal(self):
        initial=(.4,.43,.75);base=x.a.P.delta*(1-initial[2])*(1-initial[1])/x.a.P.beta
        row={"initial":initial,"base":base,"duration":.15,"amplitudes":[(0.,)*4,(0.,)*4]}
        for world in x.P["worlds"]:
            for cadence in ("sparse","dense"):
                obs,hidden=x.observe(world,row,x.FINE,cadence)
                for path,truth in zip(obs.paths,hidden):
                    lo,hi=x.terminal_interval(path,obs)
                    self.assertLessEqual(lo,truth[2]);self.assertGreaterEqual(hi,truth[2])
                    self.assertTrue(0<=lo<=hi<=1)

    def test_sparse_and_dense_observation_symmetry(self):
        initial=(.4,.43,.75);row={"initial":initial,"base":1.2,"duration":.15,"amplitudes":[(0.,)*4,(0.,)*4]}
        dense,_=x.observe("sharp",row,x.FINE,"dense")
        sparse,_=x.observe("sharp",row,x.FINE,"sparse")
        self.assertEqual(dense.paths[0][::32],sparse.paths[0])
        self.assertEqual(dense.paths[1][::32],sparse.paths[1])
        self.assertEqual(dense.base,sparse.base)

    def test_logit_noise_preserves_cube_and_shared_metadata(self):
        p=((.1,.9),(.2,.8),(.3,.7),(.4,.6))
        obs=x.Observation((p,p),.5,.9,.15,1.,1.4)
        noisy,_=x.perturb(obs,.001,random.Random(4))
        self.assertTrue(all(0<v<1 for path in noisy.paths for point in path for v in point))
        self.assertEqual(noisy.base,obs.base)
        self.assertEqual(noisy.dt,obs.dt)

    def test_history_replay_handles_five_sparse_pulses(self):
        p=((.4,.4),)*6
        obs=x.Observation((p,p),.6,.4,.15,1.,1.2)
        h=x.history_onsets(obs,"sharp",(1.,1.))
        self.assertEqual(h[0],h[1])
        self.assertTrue(all(0<=v<=1 for z in h for v in z))
        self.assertIsNotNone(x.forecast(obs,"sharp",(1.,1.),x.REL))
        self.assertIsNotNone(x.forecast(obs,"interval_relaxation",(1.,),x.REL))

    def test_nested_endpoint_forecast_equivalence(self):
        p=((.4,.4),)*6
        obs=x.Observation((p,p),.6,.4,.15,1.,1.2)
        q=(.8,.9)
        self.assertEqual(x.forecast(obs,"sharp",q,x.REL),x.forecast(obs,"dual",(*q,1.,.5,1.),x.REL))

    def test_closure_has_no_positive_on_missing_row(self):
        closure=x.close("sharp",dict.fromkeys(x.CAL+x.HELD),{"status":"NOT_EVALUABLE_MISSING_CALIBRATION"})
        self.assertIn("INCOMPLETE_REQUIRED_DESIGN_ROSTER",closure["failures"])
        self.assertIn("NO_CALIBRATED_COMPARISON",closure["failures"])

    def test_no_outcome_substitution(self):
        t=dict.fromkeys(x.HELD,(0.,)*6)
        y={**t,x.HELD[-1]:None}
        self.assertIsNone(x.rmse(y,t,x.HELD))
        self.assertIsNotNone(x.rmse(y,t,x.GROUPS["matched"]))
        self.assertTrue(all(v is None for v in x.pairs(0).values()))

    def test_report_inventory_and_provenance(self):
        path=x.ROOT/"claim005_final_screen_report.json"
        r=json.loads(path.read_text())
        self.assertEqual(r["plan_sha256"],x.PLAN_SHA)
        self.assertEqual(r["freeze_commit"],x.FREEZE)
        self.assertFalse(r["empirical_execution_authorized"])
        self.assertEqual(r["source_sha256"][Path(x.__file__).name],hashlib.sha256(Path(x.__file__).read_bytes()).hexdigest())
        for w,d in r["worlds"].items():
            self.assertEqual(len(d["attempts"]),48)
            self.assertEqual(set(d["roster"]),set(x.CAL+x.HELD))
            for n,i in d["roster"].items():
                if i is not None:self.assertEqual(d["attempts"][i]["status"],"ADMISSIBLE")
        if any(d["closure"]["failures"] for d in r["worlds"].values()):
            self.assertEqual(r["decision"],"INADEQUATE_DISCRIMINATION_FOR_THIS_SCREEN")


if __name__=="__main__":
    unittest.main()
