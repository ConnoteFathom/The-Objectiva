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
        self.assertEqual(p.return_fraction([("a","unresolved")])["mean"],0)
        rows=[(str(j),arm,label) for j in range(1024) for arm,label in (("high","return"),("low","unresolved"))]
        self.assertEqual(p.paired_return_contrast(rows,"high","low")["status"],"NOT_ESTABLISHED")
        with self.assertRaises(ValueError):p.paired_return_contrast(rows[:-1],"high","low")
        draw=p.JointDraw(3,1,4,1,1,1,0,1)
        self.assertFalse(p.strict_small_kick([draw],.2,q.Interval(1,1),False))
        self.assertFalse(p.strict_small_kick([draw],.75,q.Interval(1,1),True))

    def test_development_report_and_no_authorization(self):
        root=Path(p.__file__).parent
        design=json.loads((root/"claim005_pilot_design.json").read_text())
        self.assertFalse(design["empirical_execution_authorized"])
        self.assertFalse(any(design["authorization"].values()))
        self.assertIsNone(design["confirmation_proposal"]["actual_registered_n"])
        report=json.loads((root/"claim005_pilot_development_report.json").read_text())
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
