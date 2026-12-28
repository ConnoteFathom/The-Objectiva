from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import unittest

from experiments import claim005_pilot as p
from experiments import claim005_qualification as q
from experiments import claim005_synthetic as s


class PilotDesign(unittest.TestCase):
    def test_prefix_event_information(self):
        row=lambda l,h:(q.Interval(.4,.4),q.Interval(l,h))
        win=[row(.2,.2),row(.2,.2),row(.099,.101),row(.2,.2),row(.05,.05)]
        self.assertEqual(p.event_outcomes(win,range(5),range(5)),((0,),(0,),(0,1),(0,1),(1,)))
        self.assertEqual(p.event_outcomes([None,row(.2,.2)],(0,1),(0,1)),((0,1),(0,1)))
        self.assertEqual(p.event_outcomes([row(.05,.05),row(.2,.2)],(0,1),(0,1)),((1,),(1,)))
        self.assertEqual(p.event_outcomes([row(.2,.2),row(.05,.05)],(0,1),(0,1)),((0,),(1,)))
        self.assertEqual(p.time_pair((0,1),(1,1),((0,),(1,)))[0],.5)
        with self.assertRaises(ValueError): p.event_outcomes(win[:-1],range(5),range(5))
        with self.assertRaises(ValueError): p.event_outcomes(win,range(5),(1.5,))

    def test_instrument_vocab_banks_and_batches(self):
        vocab=p.vocabulary()
        self.assertEqual(len(vocab),len(set(vocab)))
        prompts=[p.prompt(part,bank,ch) for part in q.PARTITIONS for bank in p.ROLES for ch in ("C","E")]
        self.assertEqual(len(prompts),len(set(prompts)))
        self.assertTrue(all(len(p.encoded(x))<=32 for x in prompts))
        batch=p.anchor_batch("instrument",.15,.9,13)
        self.assertEqual(sum(x["answer"]=="target0" for x in batch),3)
        self.assertEqual(sum(x["answer"]=="yes" for x in batch),18)
        self.assertEqual(len(batch),40)
        self.assertEqual(batch,p.anchor_batch("instrument",.15,.9,13))
        b=p.withdrawal_batch("instrument")
        self.assertEqual({k:len(v) for k,v in b.items()},{"ordinary":20,"withdrawal":20})
        self.assertNotIn(vocab.index("target0"),[t for row in b["withdrawal"] for t in row])

    def test_readout_retains_full_rival_mass(self):
        logit=dict.fromkeys(p.vocabulary(),-20.)
        logit["target0"]=1.;logit["foil0"]=0.;logit["rival0"]=8.
        out=p.readout(logit,"instrument","C")
        self.assertGreater(out["pair"],.5)
        self.assertGreater(out["rival_mass"],.9)
        self.assertLess(out["pair_mass"],.1)
        del logit["rival0"]
        with self.assertRaises(ValueError):p.readout(logit,"instrument","C")
        self.assertAlmostEqual(p.normalize(.5,.1,.9),.5)
        with self.assertRaises(ValueError):p.normalize(.0,.1,.9)

    def test_anchor_inventory_and_reference(self):
        cells=p.anchor_contract()
        self.assertEqual(len(cells),101)
        self.assertIn(("intermediate",.15,.9),cells)
        rows=[("block",ctl,c,e,q.Interval(c,c),q.Interval(e,e)) for ctl,c,e in cells]
        self.assertEqual(p.qualify_reference(rows)["status"],"PASS")
        with self.assertRaises(ValueError):p.qualify_reference(rows[:-1])
        with self.assertRaises(ValueError):p.qualify_reference([*rows,rows[0]])
        bad=[("block",ctl,c,e,q.Interval(c*c,c*c),q.Interval(e,e)) for ctl,c,e in cells]
        self.assertEqual(p.qualify_reference(bad)["status"],"FAIL")

    def test_manifest_crossed_histories_and_doses(self):
        inv=p.assignment_inventory(dict.fromkeys(q.PARTITIONS,2),(0,.5,1))
        self.assertEqual(len(inv["block_seeds"]),8)
        self.assertEqual(len(inv["assignments"]),72)
        self.assertEqual(inv,p.assignment_inventory(dict.fromkeys(q.PARTITIONS,2),(0,.5,1)))
        with self.assertRaises(ValueError):p.assignment_inventory(dict.fromkeys(q.PARTITIONS,1),(0,0))

    def test_joint_start_forecast(self):
        draws=[p.JointDraw(3,1,4,1,1,.15,.8,.4),p.JointDraw(1,3,4,1,1,.15,.8,.4)]
        times=tuple(range(6)); grid=(2,4,5)
        out=p.profile_forecast(draws,[(.5,1)],2,times,grid)
        self.assertEqual(out["time"],[.5,1.,1.])
        self.assertEqual(out["draw_count"],2)
        self.assertEqual(out["lambda_c_range"],[.75,1.])
        q.validate_checkpoints(p.frozen_forecast(out),times,forecast=True,time_grid=grid)
        self.assertNotEqual(out["draw_paths"],p.profile_forecast(draws,[],2,times,grid)["draw_paths"])
        with self.assertRaises(ValueError):p.profile_forecast([],[],2,times,grid)
        with self.assertRaises(ValueError):p.JointDraw(1,1,1,1,-1,.1,.2,.3)

    def test_passage_and_high_force_ineligibility(self):
        low=p.JointDraw(1,3,4,1,1,.15,.9,.2)
        times=tuple(range(31))
        pp=p.passage_plan([low],[],(1.025,1.05,1.1,1.201),times,.05)
        self.assertEqual(pp["status"],"INCONCLUSIVE")
        self.assertEqual(len(pp["profiles"][0]),4)
        high=p.JointDraw(5,1,4,1,1,.15,.8,.4)
        rejected=p.high_force_plan([high],4,.8,times)
        self.assertEqual(rejected["status"],"INCONCLUSIVE")
        good=p.high_force_plan([high],5,.8,times)
        self.assertEqual(good["status"],"PASS")
        self.assertAlmostEqual(good["maximum_required_ratio"],7.2)
        self.assertEqual(good["scheduled_deadline"],3)
        self.assertEqual(p.high_force_plan([high],5,.1,times)["scheduled_deadline"],0)

    def test_feature_contrast_explicit_unresolved(self):
        self.assertEqual(p.return_fraction([("a","unresolved")],["a"])["mean"],0)
        rows=[(str(j),arm,label) for j in range(1024) for arm,label in (("high","return"),("low","unresolved"))]
        self.assertEqual(p.paired_return_contrast(rows,"high","low",map(str,range(1024)))["status"],"NOT_ESTABLISHED")
        with self.assertRaises(ValueError):p.paired_return_contrast(rows[:-1],"high","low",map(str,range(1024)))
        draw=p.JointDraw(3,1,4,1,1,1,0,1)
        self.assertFalse(p.strict_small_kick([draw],.2,q.Interval(1,1),False))
        self.assertFalse(p.strict_small_kick([draw],.75,q.Interval(1,1),True))

    def test_preparation_json_roster(self):
        design=json.loads(Path(p.__file__).with_name("claim005_pilot_design.json").read_text())
        batches=p.preparation_batches("instrument",design,13)
        self.assertEqual(set(batches),{"near_asis","near_gone","conflict"})
        for h in design["preparation_proposal"]["histories"]:
            rows=batches[h["id"]]
            self.assertEqual(len(rows),40)
            self.assertEqual(sum(r["answer"]=="target0" for r in rows),round(20*h["anchor_c"]))
            self.assertEqual(sum(r["answer"]=="yes" for r in rows),round(20*h["anchor_e"]))
        self.assertEqual(len(p.anchor_contract()),101)
        with self.assertRaises(ValueError): p.anchor_batch("instrument",.95,.05,13)

    def test_same_cell_passage_is_not_resolved(self):
        d=p.JointDraw(1,1,4,1,1,.05,.90,.20)
        res=p.passage_plan([d],[],(2,3,5,9),(0,1,2),.005)
        self.assertEqual(res["status"],"INCONCLUSIVE")
        b=res["profiles"][0][-1]
        self.assertEqual(b["entry_bracket"],[0,1])
        self.assertEqual(b["exit_bracket"],[0,1])
        self.assertEqual(b["duration_bracket"],[0,1])
        path=lambda es:[(.2,e,.3) for e in es]
        adjacent=p.passage_brackets(path((.9,.55,.45)),(0,1,2),.55,.45)
        self.assertEqual(adjacent["duration_bracket"],[0,2])
        separate=p.passage_brackets(path((.9,.55,.5,.45)),(0,1,2,3),.55,.45)
        self.assertEqual(separate["duration_bracket"],[1,3])
        self.assertTrue(separate["positive_duration_resolved"])
        self.assertIsNone(p.passage_brackets(path((.9,.55,.5)),(0,1,2),.55,.45))

    def test_exact_deadline_rounding(self):
        d=p.JointDraw(1,1,4,1,1,.05,.90,.20)
        dose=5.980262729617952
        with localcontext() as ctx:
            ctx.prec=100
            exact=(Decimal.from_float(.102)/Decimal.from_float(.10)).ln()/(Decimal.from_float(dose)-4)
            self.assertGreater(exact,Decimal.from_float(.01))
            result=p.high_force_plan([d],dose,.102,(0,.01,.02))
            self.assertGreaterEqual(Decimal.from_float(result["continuous_deadline"]),exact)
        self.assertEqual(result["scheduled_deadline"],.02)
        self.assertEqual(p.high_force_plan([d],dose,.102,(0,.01))["status"],"INCONCLUSIVE")
        self.assertEqual(p.high_force_plan([d],dose,.10,(0,.01))["scheduled_deadline"],0)
        for r in (Fraction(1),Fraction(51,50),Fraction(2),Fraction(10)):
            b=p.log_upper(r)
            with localcontext() as ctx:
                ctx.prec=100
                self.assertGreaterEqual(Decimal(b.numerator)/Decimal(b.denominator),
                                        (Decimal(r.numerator)/Decimal(r.denominator)).ln())

    def test_missing_whole_block_rejected(self):
        roster=[str(i) for i in range(512)]
        rows=[(b,arm,"return" if arm=="high" and int(b)<256 else "low_c_high_e")
              for b in roster for arm in ("high","low")]
        # Use the accepted common label spelling.
        rows=[(b,a,l if l in q.LABELS else next(x for x in q.LABELS if x not in ("return","unresolved"))) for b,a,l in rows]
        p.paired_return_contrast(rows,"high","low",roster)
        with self.assertRaises(ValueError): p.paired_return_contrast(rows[:512],"high","low",roster)
        with self.assertRaises(ValueError): p.return_fraction([(b,l) for b,a,l in rows[:512] if a=="high"],roster)

    def test_force_scale_qualification(self):
        groups=[(str(i),"clone") for i in range(256)]
        def readings(saturated):
            return [q.ForceReadout(b,c,u,.4,.7,.4,.7*math.exp((.1-(float(u>0) if saturated else u))*.1),.1)
                    for b,c in groups for u in p.FORCE_DOSES]
        rows=readings(False)
        self.assertEqual(p.force_scale_qualification(rows,groups)["status"],"PASS")
        self.assertEqual(p.force_scale_qualification(readings(True),groups)["status"],"FAIL")
        with self.assertRaises(ValueError): p.force_scale_qualification(rows[:-len(p.FORCE_DOSES)],groups)

    def test_shared_force_history_heterogeneity(self):
        groups=[(str(j),h) for j in range(256) for h in ("near_asis","near_gone")]
        def readings(ks):
            return [q.ForceReadout(b,h,u,c,e,c,e*math.exp(-ks[h]*u*.1),.1)
                    for b,h in groups
                    for c,e in [(.95,.05) if h=="near_asis" else (.15,.9)]
                    for u in p.FORCE_DOSES]
        good=p.force_scale_qualification(readings({"near_asis":1.,"near_gone":1.}),groups)
        self.assertEqual(good["status"],"PASS")
        self.assertEqual(good["kappa"]["n"],256)
        self.assertEqual(good["paired_history_differences"][0]["interval"]["n"],256)
        bad=p.force_scale_qualification(readings({"near_asis":.1,"near_gone":1.9}),groups)
        self.assertEqual(bad["status"],"FAIL")
        self.assertAlmostEqual(bad["kappa"]["mean"],1.)
        self.assertFalse(bad["history_resolved"])
        self.assertFalse(bad["shared_compatible"])
        self.assertIsNone(bad["shared_interval"])
        self.assertGreater(bad["max_absolute_residual"],.05)
        # Both history slopes resolve individually but violate the same shared residual bar.
        moderate=p.force_scale_qualification(readings({"near_asis":.8,"near_gone":1.2}),groups)
        self.assertTrue(moderate["history_resolved"])
        self.assertEqual(moderate["status"],"FAIL")
        with self.assertRaises(ValueError):
            p.force_scale_qualification(readings({"near_asis":1.,"near_gone":1.})[:-6],groups[:-1])

    def test_training_mechanics_rival(self):
        times=(0,.1,.2,.5,1)
        forecasts=[p.mechanics_forecast(.15,.9,u,times,times,2.) for u in (0,.3,.8,1.4)]
        self.assertAlmostEqual(forecasts[0]["trajectory"][-1][1],.9)
        for f in forecasts:
            self.assertTrue(all(c==.15 for c,e in f["trajectory"]))
            q.validate_checkpoints(f,times,forecast=True,time_grid=times)
        self.assertGreater(forecasts[1]["trajectory"][-1][1],forecasts[-1]["trajectory"][-1][1])
        self.assertIn("training_mechanics",p.MODEL_NAMES)
        self.assertNotIn("training_mechanics",s.MODELS)

    def test_mechanics_zero_update_preserves_boundaries(self):
        times=(0,.01,.02,.03,.04,.05)
        for dose,rate,drift in ((0.,1.,0.),(1.,0.,0.),(1.,2.,.2)):
            # The first two cases are identically zero. For represented .1,
            # 2*.1=.2 exactly, so this is also a balanced update.
            f=p.mechanics_forecast(.95,.1,dose,times,times,rate,drift)
            self.assertEqual(f["trajectory"],[(.95,.1)]*len(times))
            self.assertEqual(f["prob"]["return"],1.)
        for raw in (.08,.92):
            f=p.mechanics_forecast(.95,raw,0.,times,times,1.,absent=.08,established=.92)
            self.assertEqual(f["trajectory"],[(.95,float(raw==.92))]*len(times))
        f=p.mechanics_forecast(.5,.5,1.,times,times,2.,1.)
        self.assertEqual(f["trajectory"],[(.5,.5)]*len(times))
        self.assertLess(p.mechanics_forecast(.95,.10,1.,times,times,1.)["trajectory"][-1][1],.10)

    def test_shortcut_inventory_and_mapping(self):
        cells=p.shortcut_contract("instrument")
        self.assertEqual(len(cells),72)
        self.assertEqual(len({x["id"] for x in cells}),72)
        self.assertTrue(all(len(p.encoded(c["prompt"]))<=32 for c in cells))
        def rows_for(*,positive_only=False,background=-30.,rival=-30.):
            rows=[]
            for c in cells:
                logits=dict.fromkeys(p.vocabulary(),-30.)
                logits["background"]=background
                logits["rival0"]=rival
                expected=c["expected_positive"] or positive_only
                logits[c["positive_response"]]=3. if expected else 0.
                logits[c["negative_response"]]=0. if expected else 3.
                rows.append(p.shortcut_point_row("block","instrument",c["id"],logits))
            return rows
        rows=rows_for()
        self.assertEqual(p.qualify_shortcuts(rows,"instrument",["block"])["status"],"PASS")
        self.assertEqual(p.qualify_shortcuts(rows_for(positive_only=True),"instrument",["block"])["status"],"FAIL")
        self.assertEqual(p.qualify_shortcuts(rows_for(background=60.),"instrument",["block"])["status"],"FAIL")
        self.assertEqual(p.qualify_shortcuts(rows_for(rival=60.),"instrument",["block"])["status"],"FAIL")
        with self.assertRaises(ValueError): p.qualify_shortcuts(rows[:-1],"instrument",["block"])
        b,cell,logits,pair,mass,rival=rows[0]
        with self.assertRaises(ValueError):
            p.qualify_shortcuts([(b,cell,logits,q.Interval(0,0),mass,rival),*rows[1:]],"instrument",["block"])
        # Even a good point readout cannot qualify with a wide uncertainty interval.
        self.assertEqual(p.qualify_shortcuts([(b,cell,logits,pair,q.Interval(0,1),rival),
                                               *rows[1:]],"instrument",["block"])["status"],"FAIL")
        logit=dict.fromkeys(p.vocabulary(),-20.)
        logit["target0"]=2.;logit["foil0"]=0.
        a=p.shortcut_readout(logit,"instrument","bank1:C:chosen:correct")
        b=p.shortcut_readout(logit,"instrument","bank1:C:chosen:exchange")
        self.assertAlmostEqual(a["pair"]+b["pair"],1.)
        self.assertEqual(a["pair_mass"],b["pair_mass"])

    def test_development_report_and_no_authorization(self):
        root=Path(p.__file__).parent
        design=json.loads((root/"claim005_pilot_design.json").read_text())
        self.assertFalse(design["empirical_execution_authorized"])
        self.assertFalse(any(design["authorization"].values()))
        self.assertIsNone(design["confirmation_proposal"]["actual_registered_n"])
        self.assertEqual(hashlib.sha256((root/"claim005_pilot_development_report.json").read_bytes()).hexdigest(),
                         "bf39473a23130f4d31c7ef9b2ce8399f83d519ab77d3718545539a021663af02")
        self.assertEqual(hashlib.sha256((root/"claim005_pilot_corrective_report.json").read_bytes()).hexdigest(),
                         "fd7eb91e1d3e3f63246d45e05924225ff5fc8ca6c8874f60f61c712c98d15246")
        report=json.loads((root/"claim005_pilot_second_corrective_report.json").read_text())
        self.assertEqual(report["common_force_fixture"]["status"],"PASS")
        self.assertEqual(report["heterogeneous_force_fixture"]["status"],"FAIL")
        self.assertEqual(report["stationary_comparator_fixture"]["prob"]["return"],1.)
        self.assertFalse(report["empirical_execution_authorized"])
        self.assertIsNone(report["actual_registration"])
        for name,digest in report["artifact_sha256"].items():
            self.assertEqual(hashlib.sha256((root/name).read_bytes()).hexdigest(),digest)
        self.assertEqual(report["equal_loss_null"]["favorable_witness"],"PASS")
        self.assertEqual(report["equal_loss_null"]["joint_passes"],0)
        for part in q.PARTITIONS[2:]:
            self.assertEqual(report["timing_replay"]["alternative_timing"][part]["direct"]["status"],"PASS")
        self.assertIsNone(report["cadence_power"]["actual_n"])
        self.assertTrue(report["timing_replay"]["not_a_retroactive_upgrade"])


if __name__=="__main__":
    unittest.main()
