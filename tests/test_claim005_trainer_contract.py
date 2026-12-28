import json
import math
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from experiments import claim005_trainer as t
from experiments import claim005_force_design as f
from experiments import claim005_pilot as p
from experiments import claim005_qualification as q


def point(x):return q.Interval(x,x)


class TrainerContract(unittest.TestCase):
    def test_scaffold_balance_and_disjoint(self):
        for part in q.PARTITIONS:
            rows=t.scaffold(part)
            self.assertEqual(len(rows),72)
            self.assertEqual(len([r for r in rows if r["channel"]=="C"]),36)
            heldout={tuple(c["prompt"]) for c in p.shortcut_contract(part)}
            self.assertFalse(any(r["prompt"] in heldout for r in rows))
            for ch in ("C","E"):
                for marker in ("absent","correct","conflict"):
                    for exchange in (True,False):
                        group=[r for r in rows if (r["channel"],r["marker"],r["exchange"])==(ch,marker,exchange)]
                        self.assertEqual(len(group),6)
                        self.assertEqual(sum(r["truth"] for r in group),3)
            x,y=t.training_parts([r["tokens"] for r in rows])
            for row,prefix,target in zip(rows,x,y):
                self.assertEqual(prefix,p.encoded(row["prompt"])[:-1])
                self.assertEqual(p.vocabulary()[target],row["answer"])

    def test_plan_freezes_role_and_initialization(self):
        r=t.plan(dict.fromkeys(t.STAGES,2))
        self.assertEqual(len(r["blocks"]),8)
        self.assertEqual(len({b["seed"] for b in r["blocks"]}),8)
        self.assertEqual(t.validate_plan(json.loads(json.dumps(r)))["sha256"],r["sha256"])
        self.assertEqual(len(r["anchor_cells"]),101)
        self.assertEqual(len(r["shortcut_cells"]),72)
        self.assertIsNone(r["actual_registered_n"])
        self.assertFalse(r["empirical_execution_authorized"])
        fixture=json.loads(Path(t.__file__).with_name("claim005_trainer_plan_fixture.json").read_text())
        self.assertEqual(t.validate_plan(fixture)["sha256"],fixture["sha256"])
        with self.assertRaises(ValueError):t.validate_plan({**r,"actual_registered_n":8})

    def test_execution_locked_before_backend_or_file_read(self):
        self.assertFalse(t.EXECUTION_AUTHORIZED)
        with self.assertRaises(PermissionError):t.collect_block({}, "not-assigned")
        with tempfile.TemporaryDirectory() as folder:
            missing=Path(folder)/"missing.json";out=Path(folder)/"out.json"
            result=subprocess.run([sys.executable,"-m","experiments.claim005_trainer","collect",
                                   "--plan",str(missing),"--block","x","--out",str(out)],capture_output=True,text=True)
            self.assertNotEqual(result.returncode,0)
            self.assertIn("No empirical execution is authorized",result.stderr)
            self.assertFalse(out.exists())

    def test_forecast_saturation_and_joint_draws(self):
        times=(0,.25,.5,.75,1.)
        draws=[f.MechanicsDraw(.95,.9,40.,0.,.05,.95),f.MechanicsDraw(.95,.9,0.,0.,.05,.95)]
        out=f.mechanics_profiles(draws,1,times,times)
        q.validate_checkpoints(p.frozen_forecast(out),times,forecast=True,time_grid=times)
        self.assertEqual(out["draw_count"],2)
        self.assertEqual(out["time"][-1],.5)
        self.assertLess(out["raw_paths"][0][-1][1],.05)
        self.assertEqual(out["draw_paths"][0][-1][1],0)
        with self.assertRaises(ValueError):p.normalize(out["raw_paths"][0][-1][1],.05,.95)
        with self.assertRaises(ValueError):f.mechanics_profiles([],1,times,times)

    def test_paired_forecasts_calibration_lineages(self):
        m=f.MechanicsDraw(.95,.9,1,0,.05,.95)
        state=p.normalize(m.raw_e,m.absent,m.established)
        d=f.PairedDraw("draw1",("calibration:0","calibration:0"),
                       p.JointDraw(1,1,4,1,1,m.c,state,.5),m)
        times=(0,.25,.5,.75,1.)
        out=f.paired_forecasts([d],["calibration:0","calibration:1"],1,times,times)
        self.assertEqual(out["ode"]["draw_count"],out["training_mechanics"]["draw_count"])
        self.assertEqual(out["ode"]["trajectory"][0],out["training_mechanics"]["trajectory"][0])
        with self.assertRaises(ValueError):f.paired_forecasts([d,d],["calibration:0","calibration:1"],1,times,times)
        with self.assertRaises(ValueError):f.paired_forecasts([d],["calibration:0","confirmation:1"],1,times,times)

    def test_archive_ruler_and_measurement_contract(self):
        manifest=t.plan(dict.fromkeys(t.STAGES,1),rates=(.01,),doses=p.FORCE_DOSES)
        def archive(stage):
            spec=next(b for b in manifest["blocks"] if b["stage"]==stage)
            result={"plan_sha256":manifest["sha256"],"block":spec,"records":[],"shortcuts":[]}
            def logits(prob,ch):
                a,b,_=p.response_slots("instrument",ch)
                row=dict.fromkeys(p.vocabulary(),-30.)
                row[a]=math.log(prob);row[b]=math.log1p(-prob)
                return row
            for cell in p.anchor_contract():
                _,c,e=cell
                # exact same endpoint logits in every independent synthetic block
                raw={ch:logits(.1+.8*v,ch) for ch,v in (("C",c),("E",e))}
                result["records"].append({"cell":cell,"logits":{role:raw for role in ("probe_fit","bank1","bank2","reference")}})
            for cell in p.shortcut_contract("instrument"):
                row=dict.fromkeys(p.vocabulary(),-30.)
                row[cell["positive_response"]]=3. if cell["expected_positive"] else 0.
                row[cell["negative_response"]]=0. if cell["expected_positive"] else 3.
                result["shortcuts"].append({"cell":cell["id"],"logits":row})
            return {**result,"sha256":q.digest(result)}
        fit=archive("ruler_fit");verify=archive("instrument_verify")
        ruler=t.fit_ruler([fit],["ruler_fit:0"],manifest)
        self.assertAlmostEqual(ruler["ruler"]["C"][0],.1)
        self.assertAlmostEqual(ruler["ruler"]["C"][1],.9)
        with self.assertRaises(ValueError):t.fit_ruler([verify],["instrument_verify:0"],manifest)
        with self.assertRaises(ValueError):t.validate_archive({**fit,"records":fit["records"][:-1]},manifest)
        anchor={}
        for row in verify["records"]:
            out=t.measure(row["logits"],ruler["ruler"])
            self.assertEqual(out["status"],"POINT_ONLY")
            for role in ("probe_fit","bank1","bank2","reference"):
                for ch in ("C","E"):
                    scores=out["readouts"][role][ch]
                    anchor["instrument_verify:0",*row["cell"],role,ch]=(point(out["scores"][role][ch]),
                                                                  point(scores["pair_mass"]),point(scores["rival_mass"]))
        shortcuts={}
        for row in verify["shortcuts"]:
            out=p.shortcut_readout(row["logits"],"instrument",row["cell"])
            shortcuts["instrument_verify:0",row["cell"]]=tuple(point(out[k]) for k in ("pair","pair_mass","rival_mass"))
        # One block cannot confirm even perfect point-fixture observations.
        result=t.verify_instrument([verify],manifest,ruler,anchor,shortcuts)
        self.assertEqual(result["status"],"NOT_ESTABLISHED")
        self.assertEqual(result["shortcut"]["status"],"PASS")
        anchor.pop(next(iter(anchor)))
        with self.assertRaises(ValueError):t.verify_instrument([verify],manifest,ruler,anchor,shortcuts)

    def test_force_archive_reconciles_roster_and_readout(self):
        manifest=t.plan(dict.fromkeys(t.STAGES,1),rates=(.01,),doses=p.FORCE_DOSES)
        spec=next(b for b in manifest["blocks"] if b["stage"]=="force_select")
        ruler={"C":[0.,1.],"E":[0.,1.]}
        artifact={"ruler":ruler,"sha256":q.digest(ruler),"plan_sha256":manifest["sha256"]}
        def logits(ch,prob):
            a,b,_=p.response_slots("instrument",ch)
            row=dict.fromkeys(p.vocabulary(),-30.);row[a]=math.log(prob);row[b]=math.log1p(-prob)
            return row
        def bank(c,e):
            return {role:{"C":logits("C",c),"E":logits("E",e)} for role in ("probe_fit","bank1","bank2","reference")}
        initial={"kind":"sgd","lr":.01,"steps":0,"m_norm":0.,"v_norm":0.}
        final={**initial,"steps":10}
        body={"plan_sha256":manifest["sha256"],"block":spec,"selected_rate":None,"records":[]}
        intervals={}
        for h in manifest["histories"]:
            for u in manifest["doses"]:
                start=bank(.5,.9);end=bank(.5,.9*math.exp(-u*.1))
                body["records"].append({"history":h["id"],"rate":.01,"dose":u,"arm":"sgd",
                   "initial_weights":"fixture","initial_optimizer":initial,"final_optimizer":final,
                   "losses":[{}]*10,"checkpoints":[{"tick":0,"logits":start},{"tick":10,"logits":end}]})
                for tick,obs in ((0,start),(10,end)):
                    vals=t.measure(obs,ruler)["scores"]["bank1"]
                    intervals[h["id"],.01,u,tick]=(point(vals["C"]),point(vals["E"]))
        archive={**body,"sha256":q.digest(body)}
        rows=t.force_rows(archive,manifest,artifact,intervals)
        self.assertEqual(len(rows[.01]),3*len(manifest["doses"]))
        with self.assertRaises(ValueError):
            t.evaluate_force_stage([archive],manifest,artifact,{spec["block"]:intervals},floor=.5)
        intervals.pop(next(iter(intervals)))
        with self.assertRaises(ValueError):t.force_rows(archive,manifest,artifact,intervals)
        body["records"]=body["records"][:-1]
        with self.assertRaises(ValueError):t.validate_archive({**body,"sha256":q.digest(body)},manifest)
    def test_variance_bound_and_no_equivalence_from_small_n(self):
        low=f.empirical_bound([1.]*1024,-4,4,4)
        high=f.empirical_bound([0.,2.]*512,-4,4,4)
        self.assertLess(low["hi"]-low["lo"],high["hi"]-high["lo"])
        with self.assertRaises(ValueError):f.empirical_bound([5,0],-4,4,4)
        with self.assertRaises(ValueError):f.empirical_bound([1],-4,4,4)

    def test_history_equivalence_noise_fixture(self):
        histories=("near_asis","near_gone");doses=(0.,.3,1.,1.4)
        def fixture(n,ks):
            blocks=[f"force_select:{i}" for i in range(n)]
            rows=[]
            for i,b in enumerate(blocks):
                for h,k in zip(histories,ks):
                    for u in doses:
                        # Deterministic balanced log-readout error: per-row residual
                        # may exceed old .05 while block mean remains common.
                        e=.98*math.exp(-k*u*.1+(0 if u==0 else (-1 if i%2 else 1)*.005))
                        rows.append(f.ForceRow(b,h,u,point(.5),point(.98),point(.5),point(e),.01))
            return blocks,rows
        b,r=fixture(256,(1,1))
        small=f.qualify(r,b,histories,doses,floor=.8)
        self.assertEqual(small["status"],"NOT_ESTABLISHED")
        b,r=fixture(8192,(1,1))
        good=f.qualify(r,b,histories,doses,floor=.8)
        self.assertEqual(good["status"],"PASS")
        self.assertEqual(good["kappa"]["n"],8192)
        self.assertEqual(good["paired_history_differences"][0]["interval"]["n"],8192)
        with self.assertRaises(ValueError):f.qualify(r[:-1],b,histories,doses,floor=.8)
        # 40% discrepancy, not compatible merely because zero is not rejected.
        b,r=fixture(8192,(.8,1.2))
        bad=f.qualify(r,b,histories,doses,floor=.8)
        self.assertNotEqual(bad["status"],"PASS")
        self.assertFalse(bad["paired_history_differences"][0]["equivalent"])
        self.assertEqual(f.qualify(r,b,histories,doses,floor=.95)["status"],"INCONCLUSIVE")

    def test_rate_selection_and_high_force_no_extrapolation(self):
        blocks=["force_select:0","force_select:1"]
        rows=[f.ForceRow(b,"h",u,point(.5),point(.9),point(.5),point(.9*math.exp(-u*.1)),.01)
              for b in blocks for u in (0.,1.)]
        selected=f.select_rate({.01:rows},blocks,["h"],(0.,1.),(.01,),floor=.5)
        self.assertIsNone(selected["selected_rate"])
        with self.assertRaises(ValueError):
            f.select_rate({.1:rows},blocks,["h"],(0.,1.),(.1,),floor=.5)
        with self.assertRaises(ValueError):f.verify_selected(selected,rows,blocks,["h"],(0.,1.),floor=.5)
        draw=p.JointDraw(1,1,4,1,1,.1,.8,.5)
        self.assertEqual(f.qualified_high_force({"status":"PASS","qualified_doses":[0,1,4],
                            "verification_blocks":["b"]},[draw],.8,(0,1,2,3))["status"],"INCONCLUSIVE")
        self.assertEqual(f.qualified_high_force({"status":"PASS","qualified_doses":[0,1,4,8],
                            "verification_blocks":["b"]},[draw],.8,(0,1,2,3))["raw_dose"],8)


if __name__=="__main__":unittest.main()
