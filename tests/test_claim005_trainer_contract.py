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


def optimizer(kind="adamw",lr=.001,steps=100):
    return {"kind":kind,"lr":lr,"steps":steps,"moment_hash":"a"*64,"m_norm":0.,"v_norm":0.}


def metadata(manifest,spec):
    return {"plan_sha256":manifest["sha256"],"block":spec,"selected_rate":None,"records":[],
            "initialization_before_scaffold":"a"*64,"initialization_after_scaffold":"b"*64,
            "scaffold_optimizer":optimizer(),"runtime":{"python":"fixture","numpy":"fixture",
            "platform":"fixture","cpu":"","dtype":"float32","backend":{"fixture":True},
            "thread_environment":t.THREADS}}


def signed(body):return {**{k:v for k,v in body.items() if k!="sha256"},
                        "sha256":q.digest({k:v for k,v in body.items() if k!="sha256"})}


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
        fixture=json.loads(Path(t.__file__).with_name("claim005_trainer_plan_second_corrective_fixture.json").read_text())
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
            result={**metadata(manifest,spec),"shortcuts":[]}
            def logits(prob,ch):
                a,b,_=p.response_slots("instrument",ch)
                row=dict.fromkeys(p.vocabulary(),-30.)
                row[a]=math.log(prob);row[b]=math.log1p(-prob)
                return row
            for cell in p.anchor_contract():
                _,c,e=cell
                # exact same endpoint logits in every independent synthetic block
                raw={ch:logits(.1+.8*v,ch) for ch,v in (("C",c),("E",e))}
                result["records"].append({"cell":cell,"weights":"c"*64,"optimizer":optimizer(steps=200),"logits":{role:raw for role in ("probe_fit","bank1","bank2","reference")}})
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
        self.assertEqual(result["status"],"POINT_ONLY")
        self.assertEqual(result["fixture_gate"],"NOT_ESTABLISHED")
        self.assertEqual(result["shortcut"]["status"],"PASS")
        # Rehashed metadata/measurement omissions cannot survive validation.
        import copy
        for key in ("runtime","scaffold_optimizer","initialization_after_scaffold"):
            bad=copy.deepcopy(fit);bad.pop(key)
            with self.assertRaises(ValueError):t.validate_archive(signed(bad),manifest)
        bad=copy.deepcopy(fit);bad["records"][0].pop("logits")
        with self.assertRaises(ValueError):t.validate_archive(signed(bad),manifest)
        bad=copy.deepcopy(fit);bad["shortcuts"][0]["logits"].pop(p.vocabulary()[0])
        with self.assertRaises(ValueError):t.validate_archive(signed(bad),manifest)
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
        initial=optimizer("sgd",.01,0)
        final={**initial,"steps":10}
        body=metadata(manifest,spec)
        intervals={}
        for h in manifest["histories"]:
            for u in manifest["doses"]:
                start=bank(.5,.9);end=bank(.5,.9*math.exp(-u*.01))
                body["records"].append({"history":h["id"],"rate":.01,"dose":u,"arm":"sgd",
                   "initial_weights":"d"*64,"initial_optimizer":initial,"final_optimizer":final,
                   "final_weights":"e"*64,"losses":[{"ordinary_loss":1.,"withdrawal_loss":1.,"objective":1.+u}]*10,
                   "checkpoints":[{"tick":tick,"logits":start if tick==0 else end,
                                   "weights":"d"*64 if tick==0 else "e"*64,
                                   "optimizer":{**initial,"steps":tick}} for tick in range(11)]})
                for tick,obs in ((0,start),(1,end)):
                    vals=t.measure(obs,ruler)["scores"]["bank1"]
                    intervals[h["id"],.01,u,tick]=(point(vals["C"]),point(vals["E"]))
        archive={**body,"sha256":q.digest(body)}
        rows=t.force_rows(archive,manifest,artifact,intervals)
        self.assertEqual(rows["status"],"POINT_ONLY")
        self.assertEqual(len(rows["rows_by_rate"][.01]),3*len(manifest["doses"]))
        import copy
        for field in ("losses","final_weights","final_optimizer"):
            bad=copy.deepcopy(archive);bad["records"][0].pop(field)
            with self.assertRaises(ValueError):t.validate_archive(signed(bad),manifest)
        bad=copy.deepcopy(archive);bad["records"][0]["checkpoints"].pop(1)
        with self.assertRaises(ValueError):t.validate_archive(signed(bad),manifest)
        bad=copy.deepcopy(archive);bad["records"][0]["losses"][0]["objective"]=999
        with self.assertRaises(ValueError):t.validate_archive(signed(bad),manifest)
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
        # Astra's positive control (synthetic score rows, no model learning).
        # Use the earlier .1 clock explicitly for this replay.
        doses=(0.,.3,.5,.8,1.,1.4)
        histories=("h1","h2","h3")
        def fixture(stage,n,k,rate):
            blocks=[f"{stage}:{i}" for i in range(n)]
            rows=[f.ForceRow(b,h,u,point(.5),point(.98),point(.5),point(.98*math.exp(-k*u*.1)),rate)
                  for b in blocks for h in histories for u in doses]
            return blocks,rows
        sb,sr=fixture("force_select",4096,1.,.01)
        vb,vr=fixture("force_verify",4096,1.,.01)
        selection=f.select_rate({.01:sr},sb,histories,doses,(.01,),floor=.84,dt=.1)
        self.assertEqual(selection["selected_rate"],.01)
        kwargs={"floor":.84,"dt":.1,"selection_rows_by_rate":{.01:sr},"selection_blocks":sb,"rates":(.01,)}
        verified=f.verify_selected(selection,vr,vb,histories,doses,**kwargs)
        self.assertEqual(verified["status"],"PASS")
        empty={"selection_blocks":[],"selected_rate":.01,"results":{}}
        with self.assertRaises(ValueError):f.verify_selected(empty,vr,vb,histories,doses,**kwargs)
        with self.assertRaises(ValueError):f.verify_selected(selection,vr,vb,histories,doses,floor=.84)
        changed={**selection,"selected_rate":.1}
        with self.assertRaises(ValueError):f.verify_selected(changed,vr,vb,histories,doses,**kwargs)
        draw=p.JointDraw(1,1,4,1,1,.1,.8,.5)
        from dataclasses import replace
        for k in (1.,8.):
            plan=f.qualified_high_force(verified,[replace(draw,kappa=k)],.8,(0,1,2,3),
                                        force_verification_sha256=verified["sha256"])
            self.assertEqual(plan["status"],"INCONCLUSIVE")
        # With a small delta the same verified conversion supports a
        # conditional schedule. The calculation uses the verification lower bound.
        plan=f.qualified_high_force(verified,[replace(draw,delta=.1)],.8,(0,1,2,3,10),
                                    force_verification_sha256=verified["sha256"])
        self.assertEqual(plan["status"],"PASS")
        self.assertLess(plan["conservative_rate"],plan["raw_dose"]-.1)
        self.assertEqual(f.qualified_high_force(verified,[draw],.8,(0,10))["status"],"INCONCLUSIVE")
        # Astra:S6.7d-04: same verified force, same onset draw, same schedule;
        # only the supplied bound changes. No false time-zero or t=1 PASS.
        onset=p.JointDraw(1,1,.1,1,1,.5,.999,.2)
        schedule=(0,1,10)
        def schedule_for(ds,upper,times=schedule):
            return f.qualified_high_force(verified,ds,upper,times,
                                          force_verification_sha256=verified["sha256"])
        valid=schedule_for([onset],.999)
        self.assertEqual(valid["status"],"PASS")
        self.assertEqual(valid["scheduled_deadline"],10)
        self.assertEqual(valid["raw_dose"],.5)
        evidence=valid["planning_inputs"]
        self.assertEqual(evidence["initial_upper"],.999)
        self.assertEqual(evidence["max_draw_e"],.999)
        self.assertEqual(evidence["schedule"],list(schedule))
        self.assertEqual(evidence["joint_draw_sha256"],valid["joint_draw_sha256"])
        self.assertEqual(evidence["force_verification_sha256"],verified["sha256"])
        self.assertEqual(valid["planning_inputs_sha256"],q.digest(evidence))
        for upper in (.11,.10,math.nextafter(.999,0.),float("nan"),1.01):
            with self.subTest(upper=upper):
                bad=schedule_for([onset],upper)
                self.assertEqual(bad["status"],"INCONCLUSIVE")
                self.assertNotIn("scheduled_deadline",bad)
        # The maximum, not a mean or the first draw, determines correspondence.
        self.assertEqual(schedule_for([replace(onset,e=.1),onset],.1)["status"],"INCONCLUSIVE")
        # Equality at the tolerance remains a valid non-strict time-zero result.
        zero=schedule_for([replace(onset,e=.1)],.1)
        self.assertEqual(zero["status"],"PASS")
        self.assertEqual(zero["scheduled_deadline"],0)
        self.assertNotEqual(zero["planning_inputs_sha256"],valid["planning_inputs_sha256"])
        self.assertEqual(schedule_for([replace(onset,e=.1)],.11)["scheduled_deadline"],1)

    def test_first_update_prefix_retains_lower_doses(self):
        # Large-dose responses cross the floor; all records remain assigned.
        blocks=[f"force_select:{i}" for i in range(16384)]
        doses=(0.,.3,1.,1.4,4.,16.)
        rows=[f.ForceRow(b,"h",u,point(.5),point(.98),point(.5),
                        point(.98*math.exp(-u*.01) if u<=1.4 else .5),.01)
              for b in blocks for u in doses]
        # A high fixed floor narrows the bounded range in this synthetic control.
        result=f.qualify_prefixes(rows,blocks,["h"],doses,floor=.95,dt=.01)
        self.assertEqual(result["status"],"PASS")
        self.assertEqual(result["qualified_doses"],[0.,.3,1.,1.4])
        self.assertEqual(result["prefix_results"][-1]["result"]["status"],"INCONCLUSIVE")
        with self.assertRaises(ValueError):f.qualify_prefixes(rows[:-1],blocks,["h"],doses,floor=.95)


if __name__=="__main__":unittest.main()
