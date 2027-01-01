"""Static plan correspondence and artificial-only tests for attempt 002."""
import ast
import copy
from fractions import Fraction as Q
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from experiments import claim005_nominal_preflight as old
from experiments import claim005_nominal_preflight_v2 as n
from experiments import claim005_nominal_timing_v2 as timing


class AnchorOnlyRevisionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # No trajectory, even when constructing the manifests.
        with patch.object(n.b,"step",side_effect=AssertionError("no training")):
            cls.old_plan=old.plan()
            cls.plan=n.plan()

    def test_only_anchor_schedule_changes(self):
        self.assertEqual(self.old_plan["sha256"],n.PRIOR_PLAN)
        self.assertEqual(self.plan["counts"],{"tasks":235,"steps":86800,
                                            "readouts":14080,"logit_scalars":1013760})
        self.assertEqual(self.plan["preparation"],{"scaffold_steps":4000,
                         "anchor_steps":1000,"history_steps":100,"max_lineage":5000})
        revised=copy.deepcopy(self.old_plan["tasks"])
        anchors=0
        for task in revised:
            if task["phase"]=="anchor":
                anchors+=1
                self.assertEqual(task["steps"],100)
                task["steps"]=task["checkpoints"][0]["tick"]=1000
        self.assertEqual(anchors,81)
        self.assertEqual(self.plan["tasks"],revised)
        for key in ("policy","ceiling","frame_sha256","vocabulary","width","scope",
                    "rates","doses","histories","clock","stop_rule","optimizer",
                    "initialization","architecture_candidate"):
            self.assertEqual(self.plan[key],self.old_plan[key],key)
        prior_sources=dict(self.old_plan["sources"])
        prior_sources.pop("claim005_nominal_preflight.py")
        revised_sources=dict(self.plan["sources"])
        revised_sources.pop("claim005_nominal_preflight_v2.py")
        self.assertEqual(prior_sources,revised_sources)
        self.assertNotEqual(self.plan["sha256"],self.old_plan["sha256"])
        self.assertEqual(self.plan["sha256"],n.sha({k:v for k,v in self.plan.items() if k!="sha256"}))
        self.assertEqual(self.plan["prior_attempt"]["status"],"NO_GO")

    def test_unchanged_scoring_and_archive_functions(self):
        def functions(module):
            tree=ast.parse(Path(module.__file__).read_text())
            return {f.name:ast.dump(f,include_attributes=False)
                    for f in tree.body if isinstance(f,ast.FunctionDef)}
        a,b=functions(old),functions(n)
        self.assertEqual(set(a),set(b))
        changed={name for name in a if a[name]!=b[name]}
        self.assertEqual(changed,{"plan","plan_summary","readout","summarize",
                                  "_validate_authorization","run"})

    def test_lineage_enclosure_boundary(self):
        z=tuple(i%7*n.b.LOGIT_SCALE for i in range(n.K))
        probe="ordinary:reference:C"
        self.assertEqual(n.readout(z,4110,probe),old.readout(z,4110,probe))
        for key,iv in n.readout(z,5000,probe).items():
            point=n.readout(z,0,probe)[key]
            self.assertLessEqual(iv.lo,point.lo)
            self.assertGreaterEqual(iv.hi,point.hi)
        with self.assertRaises(ValueError):
            n.readout(z,5001,probe)

    def record(self,plan,path):
        return {"schema":"claim005-nominal-authorization-v2","scope":n.SCOPE,
                "maintainer":"Connor M. Craven","decision":"AUTHOR_AUTHORIZED_EXECUTION",
                "plan_sha256":plan["sha256"],"attempt_id":n.ATTEMPT_ID,
                "approval_reference":"ARTIFICIAL_TEST_ONLY","output_directory":str(path)}

    def test_locked_wrong_attempt_and_wrong_directory_rejected(self):
        self.assertIsNone(n.authorization.AUTHORIZATION)
        self.assertIsNone(old.authorization.AUTHORIZATION)
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/"attempt"
            record=self.record(self.plan,path)
            with patch.object(n,"plan",return_value=self.plan),patch.object(n,"Budget",side_effect=AssertionError("no resource start")),patch.object(n.b,"step",side_effect=AssertionError("no training")):
                for invalid in (None,{**record,"attempt_id":"attempt-001"},
                                {**record,"plan_sha256":n.PRIOR_PLAN},
                                {**record,"schema":"claim005-nominal-authorization-v1"},
                                {**record,"output_directory":"relative"}):
                    with patch.object(n.authorization,"AUTHORIZATION",invalid):
                        with self.assertRaises(PermissionError):n.run(path)
                with patch.object(n.authorization,"AUTHORIZATION",record):
                    with self.assertRaises(PermissionError):n.run(Path(tmp)/"another")
                    self.assertFalse(path.exists())
                    path.mkdir()
                    with self.assertRaises(FileExistsError):n.run(path)
            self.assertFalse((Path(tmp)/"another").exists())

    def test_v2_synthetic_seal_survives_relock_and_move(self):
        # All updates mocked; no real training or probe evaluation.
        frame={"features":[],"probes":{},"train":{}}
        task={"id":"artificial","phase":"force","parent":None,"steps":1,
              "ordinary":"artificial","withdrawal":"artificial","lr":"1/8","dose":"0",
              "checkpoints":[{"tick":1,"reads":[]}]}
        manifest={"frame_sha256":n.arch.digest(frame),"tasks":[task],"sha256":"1"*64}
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/"fixture"
            record=self.record(manifest,path)
            with patch.object(n,"plan",return_value=manifest),patch.object(n.b,"roster",return_value=frame),patch.object(n,"_batch",return_value=()),patch.object(n.b,"step",side_effect=lambda w,*args:(w,Q(0))) as step,patch.object(n.shutil,"disk_usage",return_value=SimpleNamespace(free=100_000_000_000)),patch.object(n,"_peak_ram",return_value=1_000_000):
                with patch.object(n.authorization,"AUTHORIZATION",record):
                    result=n.run(path)
                    self.assertEqual(step.call_count,1)
                    with self.assertRaises(FileExistsError):n.run(path)
                moved=Path(tmp)/"moved"
                path.rename(moved)
                self.assertIsNone(n.authorization.AUTHORIZATION)
                self.assertEqual(result["attempt_id"],n.ATTEMPT_ID)
                self.assertEqual(result["status"],"NO_GO")
                self.assertEqual(n.inspect(moved)["resource_seal"],"INTERNALLY_CONSISTENT")
                self.assertEqual(n.inspect(moved)["status"],"NO_GO")
                auth=moved/"authorization.json"
                obj=json.loads(auth.read_text())
                obj["output_directory"]=str(moved)
                auth.write_text(json.dumps(obj))
                with self.assertRaises(ValueError):n.inspect(moved)


class ArtificialTimingTests(unittest.TestCase):
    def test_timing_has_no_plan_frame_or_trajectory(self):
        seen=[]
        def fake(w,*args):
            seen.append(w)
            return ((0,)*n.c.WIDTH,)*n.K,Q(0)
        with patch.object(n,"plan",side_effect=AssertionError("no plan")),patch.object(n,"run",side_effect=AssertionError("no run")),patch.object(n.b,"roster",side_effect=AssertionError("no frame")),patch.object(n.c,"encode",side_effect=AssertionError("no frozen features")),patch.object(n.b,"step",side_effect=fake),patch.object(timing,"_synthetic_force_score",return_value=None):
            result=timing.benchmark(samples=1)
        self.assertEqual(len(seen),6)
        # Every input is a fresh artificial head, not the previous output.
        self.assertEqual(len(set(seen)),6)
        self.assertTrue(all(any(v for row in w for v in row) for w in seen))
        self.assertFalse(result["execution_authorized"])
        self.assertEqual(sum(result["steps"].values()),86800)
        self.assertEqual(result["checkpoint_groups"],1763)
        self.assertEqual(set(result["modes"]),{"tied","diverse"})

    def test_synthetic_force_fixture_is_complete(self):
        def fake(values,manifest,boxes,check):
            self.assertEqual(len(values),13200)
            self.assertEqual(len(manifest["histories"]),3)
            self.assertEqual(len(manifest["rates"]),5)
            self.assertEqual(len(manifest["doses"]),10)
            self.assertTrue(all(h.startswith("artificial-") for h in manifest["histories"]))
            return {"all_rate_prefix_results":[{}]*15}
        with patch.object(n,"_force_score",side_effect=fake):
            self.assertIsNone(timing._synthetic_force_score(lambda:None))


if __name__=="__main__":
    unittest.main()
