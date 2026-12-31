"""Pre-execution tests only: synthetic readings and journal fixtures."""
from fractions import Fraction as Q
import io
import json
import math
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from experiments import claim005_nominal_preflight as n
from experiments import claim005_bounded_backend as b
from experiments import claim005_bounded_architecture as arch
from experiments import claim005_measurement as m
from experiments import claim005_feasibility as s
from experiments import claim005_qualification as q
from experiments import claim005_pilot as p


def point(x):
    return q.Interval(x,x)


def raw(x):
    return {"pair":point(x),"pair_mass":point(.9),"rival_mass":point(0.)}


def shortcut_fixture():
    return {"shortcut:"+x["id"]:raw(.9 if x["expected_positive"] else .1)
            for x in p.shortcut_contract("instrument")}


def anchor_fixture():
    return {f"{n._anchor(C,E)}:{ctl}:{role}:{ch}":raw(.1+.8*value)
            for ctl,C,E in n.r.CELLS for role in n.ROLES for ch,value in (("C",C),("E",E))}


class NominalPreflightTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan=n.plan()

    def test_complete_locked_plan(self):
        plan=self.plan
        self.assertEqual(plan["counts"],{"tasks":235,"steps":13900,
                                         "readouts":14080,"logit_scalars":1013760})
        self.assertIsNone(n.authorization.AUTHORIZATION)
        self.assertEqual(plan["execution_gate"],"SEPARATE_REVIEWED_AUTHORIZATION_REQUIRED")
        self.assertEqual(len(n._read_roster(plan)),14080)
        self.assertEqual(plan["sha256"],n.sha({k:v for k,v in plan.items() if k!="sha256"}))
        self.assertTrue(all(Q(x["lr"])*(1+Q(x["dose"]))<=2 for x in plan["tasks"]))
        self.assertEqual(len([x for x in plan["tasks"] if x["id"].startswith("force:")]),150)
        for task in plan["tasks"]:
            if task["id"].startswith("force:"):
                self.assertEqual([x["tick"] for x in task["checkpoints"]],list(range(11)))
        with tempfile.TemporaryDirectory() as d:
            out=Path(d)/"never-created"
            with patch.object(b,"step",side_effect=AssertionError("training must not start")):
                with self.assertRaises(PermissionError):n.run(out)
            self.assertFalse(out.exists())

    @staticmethod
    def authorization_record(plan):
        return {"schema":"claim005-nominal-authorization-v1","scope":n.SCOPE,
                "maintainer":"Connor M. Craven","decision":"AUTHOR_AUTHORIZED_EXECUTION",
                "plan_sha256":plan["sha256"],"approval_reference":"ARTIFICIAL_UNIT_TEST_ONLY"}

    def test_authorization_is_separate_and_stale_record_rejected(self):
        record=self.authorization_record(self.plan)
        with patch.object(n.authorization,"AUTHORIZATION",record):
            self.assertEqual(n.plan(),self.plan)
        record["plan_sha256"]="0"*64
        with tempfile.TemporaryDirectory() as d:
            out=Path(d)/"never-created"
            with patch.object(n.authorization,"AUTHORIZATION",record),patch.object(n,"Budget",side_effect=AssertionError("budget must not start")),patch.object(b,"step",side_effect=AssertionError("training must not start")):
                with self.assertRaises(PermissionError):n.run(out)
            self.assertFalse(out.exists())

    def test_full_vocab_numeric_enclosure(self):
        # Artificial logits with unequal designated classes, including a rival.
        z=[(-3+(i%5))*b.LOGIT_SCALE for i in range(n.K)]
        idx={v:i for i,v in enumerate(n.c.VOCAB)}
        a,neg,rivals=p.response_slots("instrument","C")
        z[idx[a]]=2*b.LOGIT_SCALE;z[idx[neg]]=b.LOGIT_SCALE
        updates=4100;eps=2*n.ROOT*updates*b.STEP_ERROR
        exact={k:(Q(v,b.LOGIT_SCALE)-eps,Q(v,b.LOGIT_SCALE)+eps) for k,v in zip(n.c.VOCAB,z)}
        got=n.readout(iter(z),updates,"ordinary:reference:C")
        expected={"pair":m.box_mass({a:exact[a],neg:exact[neg]},(a,)),
                  "pair_mass":m.box_mass(exact,(a,neg)),"rival_mass":m.box_mass(exact,rivals)}
        for key,iv in expected.items():
            # Bounds can differ by tiny exponential enclosure slack.
            self.assertLessEqual(Q(got[key].lo),iv[1])
            self.assertGreaterEqual(Q(got[key].hi),iv[0])
            self.assertLess(abs(float(iv[0])-got[key].lo),1e-12)
            self.assertLess(abs(float(iv[1])-got[key].hi),1e-12)
        with self.assertRaises(ValueError):n.readout(z[:-1],updates,"ordinary:reference:C")
        with self.assertRaises(ValueError):n.readout(z,updates+11,"ordinary:reference:C")
        # Directly evaluate probabilities at two extreme exact-real corners.
        from decimal import Decimal,localcontext
        with localcontext() as ctx:
            ctx.prec=90
            def d(x):return Decimal(x.numerator)/Decimal(x.denominator)
            for group,key in (({a,neg},"pair_mass"),(set(rivals),"rival_mass")):
                for high in (False,True):
                    vals={k:d(pair[int(high if k in group else not high)]) for k,pair in exact.items()}
                    shift=max(vals.values())
                    ex={k:(v-shift).exp() for k,v in vals.items()}
                    y=sum(ex[k] for k in group)/sum(ex.values())
                    self.assertLessEqual(Decimal(got[key].lo),y)
                    self.assertGreaterEqual(Decimal(got[key].hi),y)

    def test_shortcut_no_go_and_complete_anchor(self):
        sc=shortcut_fixture()
        self.assertEqual(n._shortcut(sc)["status"],"NECESSARY_PASS")
        first=next(iter(sc));sc[first]["pair_mass"]=point(.49)
        self.assertEqual(n._shortcut(sc)["status"],"NO_GO")
        sc.pop(first)
        self.assertEqual(n._shortcut(sc)["status"],"INCOMPLETE")
        a=anchor_fixture()
        report,boxes=n._anchors(a)
        self.assertEqual(report["status"],"NECESSARY_PASS")
        self.assertEqual(set(boxes),{"C","E"})
        self.assertEqual(report["population_confidence_gate"],"NOT_APPLICABLE_NOT_PASSED")
        a["anchor:0.0:0.0:ordinary:reference:C"]=raw(.25)
        self.assertEqual(n._anchors(a)[0]["status"],"NO_GO")
        a.pop("anchor:0.0:0.0:ordinary:reference:C")
        self.assertEqual(n._anchors(a)[0]["status"],"INCOMPLETE")

    def test_deterministic_force_equivalence_uses_all_margins(self):
        hs=["a","b"];rates=[.001];doses=[0.,1.]
        manifest={"rates":rates,"doses":doses,"histories":hs}
        boxes={ch:s.AffineBox(point(.1),point(.9)) for ch in ("C","E")}
        values={}
        for h in hs:
            for u in doses:
                for tick in range(11):
                    for role in n.ROLES:
                        stem=f"{n._force(h,.001,u)}:{tick}:{role}"
                        values[stem+":C"]=raw(.5)
                        values[stem+":E"]=raw(.1+.8*.8*math.exp(-u*.01*tick))
        score=n._force_score(values,manifest,boxes)
        self.assertEqual(score["status"],"NECESSARY_PASS")
        self.assertEqual(score["statistical_force_gate"],"NOT_APPLICABLE_NOT_PASSED")
        # A late floor failure is preserved even if first-update contrasts pass.
        key="force:a:0.001:1.0:10:reference:E"
        values[key]=raw(.101)
        score=n._force_score(values,manifest,boxes)
        self.assertEqual(score["status"],"NO_GO")
        self.assertTrue(score["all_rate_prefix_results"][0]["first_update_necessary_pass"])
        self.assertFalse(score["all_rate_prefix_results"][0]["all_ticks_domain_mass_pass"])
        values.pop(key)
        self.assertEqual(n._force_score(values,manifest,boxes)["status"],"INCOMPLETE")

    def test_journal_integrity_and_no_success_on_prefix(self):
        # An artificial head-state journal with no instrument probes or real
        # training. No assertion about authenticity of its step transitions.
        frame={"features":[],"probes":{}}
        task={"id":"artificial","phase":"force","parent":None,"steps":1,
              "checkpoints":[{"tick":1,"reads":[]}]}
        manifest={"frame_sha256":arch.digest(frame),"tasks":[task],"sha256":"1"*64}
        w=n._zero();digest=n._digest_head(w)
        f=io.BytesIO();journal=n.Journal(f)
        journal.append("start",{"task":"artificial","tick":0,"head_sha256":digest})
        journal.append("step",{"task":"artificial","tick":1,"head_sha256":digest,"local_error":"0"})
        payload=n._checkpoint(w,task,task["checkpoints"][0],frame,1)
        journal.append("checkpoint",payload)
        prefix=f.getvalue()
        self.assertEqual(n.evaluate_journal(io.BytesIO(prefix),manifest,frame)["status"],
                         "ABORTED_OR_INCOMPLETE_NO_GO")
        with self.assertRaises(ValueError):n.evaluate_journal(io.BytesIO(prefix[:-1]),manifest,frame)
        corrupted=prefix.replace(b'"local_error":"0"',b'"local_error":"1"')
        with self.assertRaises(ValueError):n.evaluate_journal(io.BytesIO(corrupted),manifest,frame)
        journal.append("finish",{"reason":"completed"})
        self.assertNotEqual(n.evaluate_journal(io.BytesIO(f.getvalue()),manifest,frame)["status"],
                            "NECESSARY_CONDITIONS_ONLY_PASS")
        f2=io.BytesIO();j2=n.Journal(f2)
        j2.append("start",{"task":"artificial","tick":0,"head_sha256":digest})
        j2.append("finish",{"reason":"completed"})
        with self.assertRaises(ValueError):n.evaluate_journal(io.BytesIO(f2.getvalue()),manifest,frame)

    def test_synthetic_journal_writer_and_seal_round_trip(self):
        # Entirely mocked update on an artificial empty-readout task. This
        # exercises writer plumbing, not the proposed instrument or its SGD.
        from types import SimpleNamespace
        frame={"features":[],"probes":{},"train":{}}
        task={"id":"artificial","phase":"force","parent":None,"steps":1,
              "ordinary":"artificial","withdrawal":"artificial","lr":"1/8","dose":"0",
              "checkpoints":[{"tick":1,"reads":[]}]}
        manifest={"frame_sha256":arch.digest(frame),"tasks":[task],"sha256":"1"*64}
        with tempfile.TemporaryDirectory() as d:
            path=Path(d)/"fixture"
            with patch.object(n.authorization,"AUTHORIZATION",self.authorization_record(manifest)),patch.object(n,"plan",return_value=manifest),patch.object(b,"roster",return_value=frame),patch.object(n,"_batch",return_value=()),patch.object(b,"step",side_effect=lambda w,*args:(w,Q(0))) as step,patch.object(n.shutil,"disk_usage",return_value=SimpleNamespace(free=100_000_000_000)),patch.object(n,"_peak_ram",return_value=1_000_000):
                result=n.run(path)
                self.assertEqual(step.call_count,1)
                n.authorization.AUTHORIZATION=None  # relock; archive remains inspectable
                self.assertEqual(result["status"],"NO_GO")
                self.assertEqual(n.inspect(path)["resource_seal"],"INTERNALLY_CONSISTENT")
                self.assertEqual(n.inspect(path)["status"],"NO_GO")
                authpath=path/"authorization.json"
                saved=authpath.read_bytes()
                altered=json.loads(saved);altered["approval_reference"]="changed"
                authpath.write_text(json.dumps(altered))
                with self.assertRaises(ValueError):n.inspect(path)
                authpath.write_bytes(saved)
                report=json.loads((path/"report.json").read_text());report["status"]="NECESSARY_CONDITIONS_ONLY_PASS"
                (path/"report.json").write_text(json.dumps(report))
                with self.assertRaises(ValueError):n.inspect(path)

    def test_abort_and_missing_seal_fail_closed(self):
        with tempfile.TemporaryDirectory() as d:
            path=Path(d)
            (path/"plan.json").write_text(json.dumps(self.plan))
            (path/"journal.jsonl").write_bytes(b"")
            fake={"status":"NECESSARY_CONDITIONS_ONLY_PASS","journal_terminal":True}
            with patch.object(n,"plan",return_value=self.plan),patch.object(b,"roster",return_value={}),patch.object(n,"evaluate_journal",return_value=fake.copy()):
                self.assertEqual(n.inspect(path)["status"],"ABORTED_OR_INCOMPLETE_NO_GO")
            (path/"abort.json").write_text("{}")
            (path/"seal.json").write_text("{}")
            with patch.object(n,"plan",return_value=self.plan),patch.object(b,"roster",return_value={}),patch.object(n,"evaluate_journal",return_value=fake.copy()):
                self.assertEqual(n.inspect(path)["status"],"ABORTED_OR_INCOMPLETE_NO_GO")


if __name__=="__main__":
    unittest.main()
