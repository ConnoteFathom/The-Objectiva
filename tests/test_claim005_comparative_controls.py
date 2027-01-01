"""Synthetic controls only. Never starts a learner or opens the execution lock."""
import unittest
import json
from pathlib import Path
from unittest.mock import patch

from experiments import claim005_comparative_controls as w


class ComparativeControlsTests(unittest.TestCase):
    def test_shared_observation_cadence_and_frozen_matching(self):
        name="matched_0.15"; world="autonomous_external"
        schedule,status=w.design(world,name)
        self.assertEqual(status,"AUTONOMOUS_MATCHED")
        self.assertAlmostEqual(sum(schedule[1]),0.,places=14)
        for steps in (w.PRE,w.FINE_PRE):
            obs,hidden,status=w.preparation(world,name,steps)
            self.assertEqual(len(obs.paths[0]),4*w.OBS+1)
            self.assertEqual(obs.dt,1/w.OBS)
            self.assertLess(max(abs(x-y) for x,y in zip(obs.paths[0][-1],obs.paths[1][-1])),1e-6)
            self.assertEqual(len(hidden),2)

    def test_terminal_reconstruction_no_hidden_state_and_no_clipping(self):
        # Exact linear local slope. The estimator must use only sampled C/E.
        c,e,A,dt=.4,.3,.7,1e-4
        dc=w.a.P.alpha*A*c*(1-c)-w.a.P.gamma*e*c
        path=tuple((c-i*dt*dc,e) for i in (3,2,1,0))
        self.assertAlmostEqual(w.terminal_latent(path,dt),A,places=10)
        with self.assertRaises(ValueError):
            w.terminal_latent(((.1,e),(.2,e),(.3,e),(.4,e)),dt)

    def test_bounded_accumulator_all_initial_boundaries(self):
        for a0 in (0.,.3,1.):
            self.assertEqual(w.squash(a0,0),a0)
            for z in (-1e6,-1,1,1e6):
                self.assertGreaterEqual(w.squash(a0,z),0)
                self.assertLessEqual(w.squash(a0,z),1)

    def test_autonomous_source_has_no_c_derivative_jump(self):
        world="autonomous_external"; name="matched_0.15"
        obs,h,_=w.preparation(world,name,w.PRE)
        _,kind,p=w.WORLDS[world]
        base=w.v.fixture_rows()[name]["base_force"]
        for path,latent in zip(obs.paths,h):
            s=(*path[-1],*latent)
            self.assertEqual(w.field(s,kind,p,obs.eref,obs.a0,base)[0],
                             w.field(s,kind,p,obs.eref,obs.a0,0.)[0])
        self.assertIsNotNone(w.truth(world,name,w.PRE,w.REL))

    def test_fit_rejects_heldout_inputs_and_truth(self):
        good=dict.fromkeys(w.CAL,(0.,)*6)
        extras={**good,w.HELD[0]:(0.,)*6}
        with self.assertRaises(ValueError):
            w.fit("zero",extras,good)
        with self.assertRaises(ValueError):
            w.fit("zero",good,extras)

    def test_fit_uses_same_continuous_optimizer_and_keeps_refusals(self):
        inputs=dict.fromkeys(w.CAL,object()); truth=dict.fromkeys(w.CAL,(.47,)*6)
        def fake(obs,kind,p,steps):
            return None if p[0]>.8 else (p[0],)*6
        with patch.object(w,"forecast",side_effect=fake):
            result=w.fit("bounded_accumulator",inputs,truth)
        self.assertLess(abs(result["parameters"][0]-.47),.02)
        self.assertGreater(result["invalid_trial_counts"][w.CAL[0]],0)
        self.assertGreater(result["illustrative_penalized_calibration"],result["calibration_loss"])

    def test_generic_predictor_does_not_call_objectiva(self):
        obs=w.preparation("autonomous_external",w.CAL[0],w.PRE)[0]
        with patch.object(w.a,"rhs",side_effect=AssertionError("shared coupling")):
            self.assertEqual(len(w.forecast(obs,"observable_history",(1.,2.,3.),w.REL)),6)
            self.assertEqual(len(w.forecast(obs,"terminal_drift",(),w.REL)),6)

    def test_nested_endpoint_equivalence(self):
        obs=w.preparation("autonomous_external",w.CAL[0],w.PRE)[0]
        p=(.83,.89,1.27,.84)
        for kind,params,weight in (("sharp",p[:2],1.),("external",p[2:],0.)):
            left=w.forecast(obs,kind,params,w.REL)
            right=w.forecast(obs,"dual",(*p,weight),w.REL)
            self.assertIsNotNone(left)
            self.assertEqual(left,right)

    def test_conditional_discontinuity_is_not_autonomous(self):
        name="matched_0.15"
        jumps=[]
        for world in ("conditional_external","autonomous_external"):
            o,h,_=w.preparation(world,name,w.FINE_PRE)
            d=w.discontinuity(world,name,o,h,w.design(world,name)[0])
            jumps.append(max(abs(row["C_derivative_jump"]) for row in d))
        self.assertGreater(jumps[0],1e-3)
        self.assertEqual(jumps[1],0.)

    def test_report_roster_and_authorization(self):
        p=Path(w.__file__).with_name("claim005_comparative_controls_report.json")
        report=json.loads(p.read_text())
        self.assertFalse(report["execution_authorized"])
        self.assertEqual(report["R36-07"],"OPEN")
        self.assertEqual(report["claim005"],"PROPOSED")
        self.assertEqual(report["attempt003"],"LOCKED")
        for world,data in report["worlds"].items():
            self.assertEqual(set(data["preparation"]),set(w.ROSTER))
            self.assertEqual(set(data["families"]),set(w.BOUNDS))
            self.assertEqual(set(data["refined_truth"]),set(w.HELD))
            for family,f in data["families"].items():
                self.assertEqual(set(f["rows"]),set(w.HELD))
                if f["heldout_invalid"]:
                    self.assertTrue(f["heldout_loss"] is None or f["refined_heldout_loss"] is None)
        import hashlib
        self.assertEqual(report["source_sha256"][Path(w.__file__).name],
                         hashlib.sha256(Path(w.__file__).read_bytes()).hexdigest())

    def test_complete_roster_and_power_budget(self):
        good=dict.fromkeys(w.HELD,(0.,)*6)
        missing={**good,w.CONTROLS[0]:None}
        self.assertIsNone(w.loss(missing,good,w.HELD))
        self.assertIsNone(w.loss(missing,good,w.CONTROLS))
        self.assertIsNone(w.power_budget(0))
        self.assertGreater(w.power_budget(.0001)["0.003"],w.power_budget(.001)["0.003"])


if __name__=="__main__":
    unittest.main()
