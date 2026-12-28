"""Synthetic decision-control regressions; no real-model or human data."""
import math
import unittest

from experiments import claim005_qualification as q
from experiments import claim005_synthetic as s


class Qualification(unittest.TestCase):
    def test_manifest_lineage_and_block_isolation(self):
        rows=[s.assign(p,0) for p in q.PARTITIONS]
        self.assertEqual(q.validate_manifest(rows),q.validate_manifest(list(reversed(rows))))
        old=rows[2]
        for altered in (
            q.Assignment("x","replication","x",old.ancestors,"P","D","s",1),
            q.Assignment("x","confirmation","x",old.ancestors,"P","D","s",1),
            q.Assignment("x","replication","x",("x",),old.prompt_family,"D","s",1),
            q.Assignment("x","replication","x",("x",),"P",old.descriptor,"s",1),
        ):
            with self.subTest(altered=altered),self.assertRaises(ValueError):
                q.validate_manifest([*rows,altered])

    def test_complete_frozen_roster(self):
        rows=[s.assign(p,0) for p in q.PARTITIONS]
        f=s.forecast_record([(1.,0.)]*len(s.TIMES))
        forecasts={r.run:{"ode":f} for r in rows[2:]}
        observed={r.run:s.observation_record([(1.,0.)]*len(s.TIMES)) for r in rows[2:]}
        mh,fh=q.validate_manifest(rows),q.digest(forecasts)
        def opens(fs,os,hash_=fh):
            return q.open_frozen(rows,fs,mh,hash_,os,schedule=s.TIMES,time_grid=s.TIME_GRID,models=("ode",))
        self.assertEqual(set(opens(forecasts,observed)),set(q.PARTITIONS[2:]))
        for bad in ({}, {**observed,"extra":1}):
            with self.assertRaises(ValueError):
                opens(forecasts,bad)
        with self.assertRaises(ValueError):
            opens({k:2 for k in forecasts},observed)
        key=rows[-1].run
        # Astra's actual counterexample: maliciously rehash the shortened
        # forecast or keep the assigned observation ID with only five slots.
        truncated={**forecasts,key:{"ode":{**f,"trajectory":f["trajectory"][:5]}}}
        with self.assertRaises(ValueError):
            opens(truncated,observed,q.digest(truncated))
        with self.assertRaises(ValueError):
            opens(forecasts,{**observed,key:s.observation_record([(1.,0.)]*5)})
        with self.assertRaises(ValueError):
            opens(forecasts,{**observed,key:{**observed[key],"times":s.TIMES[::-1]}})
        with self.assertRaises(ValueError):
            s.scored(s.observation_record([(1.,0.)]*5),f)
        with self.assertRaises(ValueError):
            s.scored(observed[key],{**f,"trajectory":f["trajectory"][:5]})

    def test_missing_checkpoint_preserves_window_and_loss_denominator(self):
        pred=s.forecast_record([(1.,0.)]*13)
        full=s.observation_record([(1.,0.)]*5+[(0.,1.)]*8)
        missing=s.observation_record([(1.,0.)]*5+[None]*8)
        self.assertAlmostEqual(s.scored(full,pred)["trajectory"].hi,8/13)
        self.assertAlmostEqual(s.scored(missing,pred)["trajectory"].hi,8/13)
        self.assertEqual(s.scored(missing,pred)["endpoint"],q.Interval(0,1))
        self.assertEqual(s.observation_window(missing)[1],"unresolved")
        self.assertEqual(s.observation_window(full)[1],"low_c_high_e")
        with self.assertRaises(ValueError):
            s.scored(s.observation_record([(1.,0.,1.)]*13),pred)

    def test_crossing_keeps_earliest_possible_crossing(self):
        t=tuple(range(6))
        seq=[(.5,e) for e in (.2,.2,.0999,.2,.2,.05)]
        window=s.intervals(seq,.005)
        self.assertEqual(s.crossing(window,t),(q.Interval(1,5),5))
        # The correct early crossing remains compatible.
        score=q.time_score((1.,1.),(2,5),q.Interval(1,5),5)
        self.assertEqual(score.lo,0)
        self.assertEqual(s.crossing(window[:-1],t[:-1]),(None,1))
        self.assertEqual(s.crossing([None,*window[1:]],t),(q.Interval(0,5),5))
        self.assertEqual(s.crossing([None,*window[1:-1]],t[:-1]),(None,None))
        self.assertEqual(q.time_score((1.,),(0,),None,None),q.Interval(0,1))

    def test_distinct_excess_requirement(self):
        doses=(2,2,2,9)
        p=q.Profile(1,1,(.1,)*4,"fold")
        times=[q.Interval(1/math.sqrt(u-1),1/math.sqrt(u-1)) for u in doses]
        self.assertEqual(q.slope_profile(doses,[p],times,.05)["status"],"INCONCLUSIVE")
        self.assertEqual(q.passage_eligibility(doses,[p],.05)["distinct_doses"],2)

    def test_shared_event_pairing(self):
        grid=(2.,4.)
        cross=q.Interval(1,4)
        p=(0.,1.)
        self.assertEqual(q.paired_time_contrast(p,p,grid,cross,4)[0],0)
        self.assertLess(q.time_score(p,grid,cross,4).lo-q.time_score(p,grid,cross,4).hi,0)
        score=q.time_score(p,grid,cross,4)
        rows=[("a",{m:{ch:score if ch=="time" else q.Interval(0,0)
                       for ch in ("time","c","e")} for m in ("a","b")})]
        result=q.comparative_gate(rows,"a",("b",),("time",),
                                  time_cases=[(grid,cross,4,{"a":p,"b":p})])
        self.assertEqual(result["comparisons"]["b"]["time"]["mean"],0)
        self.assertEqual(result["status"],"NOT_ESTABLISHED")
        with self.assertRaises(ValueError):
            q.comparative_gate(rows,"a",("b",),("time",),time_cases=[])
        with self.assertRaises(ValueError):
            q.comparative_gate(rows,"a",("b",),("time",),
                               time_cases=[(grid,cross,4,{"a":p,"b":(0.,0.)})])

    def test_violation_indicator_not_replicated_counterevidence(self):
        self.assertEqual(q.feature5([("a",q.Interval(.2,.2),True,q.Interval(.3,.3))])["status"],
                         "VIOLATION_INDICATOR")


    def test_anchors_discriminate_scale_and_exposure(self):
        self.assertEqual(q.qualify_anchors(s.anchors())["status"],"PASS")
        self.assertEqual(q.qualify_anchors(s.anchors("square"))["status"],"FAIL")
        self.assertEqual(q.qualify_anchors(s.anchors("exposure"))["status"],"FAIL")
        with self.assertRaises(ValueError):
            q.qualify_anchors([r for r in s.anchors() if r.control!="intermediate"])

    def test_force_isolation(self):
        good=q.qualify_force(s.force_rows())
        self.assertEqual(good["status"],"PASS")
        self.assertAlmostEqual(good["kappa"]["mean"],1.5)
        self.assertEqual(q.qualify_force(s.force_rows("rehearsal"))["status"],"FAIL")
        with self.assertRaises(ValueError):
            q.qualify_force([r for r in s.force_rows() if r.u!=0])

    def test_common_labels_and_root(self):
        win=[(q.Interval(.02,.04),q.Interval(.71,.73))]*5
        self.assertEqual(q.endpoint(win),"low_c_high_e")
        self.assertIs(q.root_match(win,q.Interval(.72,.72)),True)
        self.assertIs(q.root_match(win,q.Interval(.86,.86)),False)
        self.assertEqual(q.endpoint(win,True),"rival")
        self.assertEqual(q.endpoint(win,None),"unresolved")
        self.assertEqual(q.endpoint(win[:-1]),"unresolved")
        self.assertEqual(q.endpoint([(q.Interval(.01,.03),q.Interval(.49,.51))]*5),"unresolved")
        self.assertEqual(q.endpoint([(q.Interval(.95,.96),q.Interval(.01,.02))]*5),"return")

    def test_no_clipping(self):
        with self.assertRaises(ValueError):
            q.endpoint([(q.Interval(-.1,.01),q.Interval(.7,.8))]*5)
        with self.assertRaises(ValueError):
            q.Interval(.9,.1)

    def test_joint_success_rejects_disjoint_margins(self):
        result=q.feature2([(str(j),"low_c_high_e" if j%5 else "other",j%5!=1) for j in range(1000)])
        self.assertEqual(result["phenotype"]["status"],"PASS")
        self.assertEqual(result["root"]["status"],"PASS")
        self.assertNotEqual(result["joint"]["status"],"PASS")
        self.assertEqual(sum(result["contingency"].values()),1000)
        self.assertEqual(q.feature2([(str(j),"low_c_high_e",True) for j in range(256)])["status"],"PASS")
        self.assertEqual(q.feature2([])["status"],"INCONCLUSIVE")

    def test_deadline_boundary_and_informative_denominator(self):
        self.assertEqual(q.deadline(.10,1),0)
        self.assertEqual(q.deadline(.08,1),0)
        self.assertAlmostEqual(q.deadline(.20,1),math.log(2))
        with self.assertRaises(ValueError):
            q.deadline(.2,0)
        rows=[(str(j),q.Interval(.08,.08),True,None) for j in range(90)]
        rows += [(str(90+j),q.Interval(.2,.2),True,None) for j in range(10)]
        result=q.feature5(rows)
        self.assertEqual(result["counts"]["initially_satisfied"],90)
        self.assertEqual(result["counts"]["informative"],10)
        self.assertNotEqual(result["status"],"PASS")
        good=q.feature5([(str(j),q.Interval(.20,.21),True,q.Interval(.08,.09)) for j in range(256)])
        self.assertEqual(good["status"],"PASS")
        uncertain=q.feature5([("a",q.Interval(.09,.11),True,q.Interval(.05,.06))])
        self.assertEqual(uncertain["counts"]["initially_ambiguous"],1)

    def test_joint_threshold_and_censor(self):
        doses=(1.025,1.05,1.1,1.201)
        p=q.Profile(1,1,(.1,)*4,"fold")
        v=q.Profile(1.002,1,(.1,)*4,"fold")
        times=[q.Interval(1/math.sqrt(u-1)-.001,1/math.sqrt(u-1)+.001) for u in doses]
        self.assertEqual(q.slope_profile(doses,[p,v],times,.05)["status"],"WITHIN_SHAPE")
        self.assertEqual(q.slope_profile(doses,[p,q.Profile(1.02,1,(.1,)*4,"fold")],times,.05)["status"],"INCONCLUSIVE")
        self.assertEqual(q.slope_profile(doses,[p,q.Profile(1,1,(.001,.1,.1,.1),"fold")],times,.05)["status"],"INCONCLUSIVE")
        self.assertEqual(q.slope_profile(doses,[p,v],[*times[:-1],None],.05)["status"],"INCONCLUSIVE")
        self.assertEqual(q.slope_profile(doses,[p,v],[q.Interval(3,3)]*4,.05)["status"],"INCOMPATIBLE_SHAPE")

    def test_block_not_readout_replication(self):
        self.assertEqual(q.block_values([("a",0),("a",1),("b",1)]),[.5,1])
        self.assertEqual(q.fraction([("one",1)]*1000,.9,.8)["n"],1)

    def test_proper_score_and_censor(self):
        p={k:float(k=="rival") for k in q.LABELS}
        self.assertEqual(q.squared_brier(p,"rival"),0)
        self.assertEqual(q.squared_brier(p,"return"),1)
        with self.assertRaises(ValueError):
            q.squared_brier({k:1 for k in q.LABELS},"return")
        score=q.time_score((.2,.5,.8),(2,4,6),None,2)
        self.assertLess(score.lo,score.hi)
        with self.assertRaises(ValueError):
            q.time_score((.8,.5,.2),(2,4,6),None,2)

    def test_equal_rival_never_superior_and_positive(self):
        def rows(a,b,n):
            return [(str(j),{name:{ch:q.Interval(v,v) for ch in ("trajectory","endpoint","time","c","e")}
                            for name,v in (("a",a),("b",b))}) for j in range(n)]
        self.assertEqual(q.comparative_gate(rows(.02,.5,256),"a",("b",))["status"],"PASS")
        self.assertEqual(q.comparative_gate(rows(.02,.02,256),"a",("b",))["status"],"NOT_ESTABLISHED")
        with self.assertRaises(ValueError):
            q.comparative_gate(rows(.02,.5,256),"a",("b","c"))
        for channels in ((),("bogus",),("trajectory","trajectory")):
            with self.assertRaises(ValueError):
                q.comparative_gate(rows(.02,.5,256),"a",("b",),channels)

    def test_independent_generator_and_fit(self):
        h,u=s.HISTORIES[0],.8
        truth=s.independent_ode(h,u)
        good=s.ode_forecast(h,u,s.ODE_GRID[0])
        bad=s.ode_forecast(h,u,s.ODE_GRID[1])
        mae=lambda path: sum(abs(x-y) for a,b in zip(truth,path) for x,y in zip(a,b))
        self.assertLess(mae(good),mae(bad))
        self.assertLess(mae(good),.01)
        for m in s.RIVALS:
            a=s.rival_truth(m,h,u)
            b=s.rival_forecast(m,h,u,1.)
            self.assertLess(sum(abs(x-y) for p,r in zip(a,b) for x,y in zip(p,r)),1e-9)

    def test_preserved_reports_and_source_hashes(self):
        import hashlib
        import json
        from pathlib import Path
        root=Path(s.__file__).parent
        first=root/"claim005_synthetic_initial_report.json"
        summary=json.loads((root/"claim005_synthetic_initial_summary.json").read_text())
        initial=json.loads(first.read_text())
        self.assertEqual(hashlib.sha256(first.read_bytes()).hexdigest(),summary["report_sha256"])
        self.assertEqual((initial["passed"],initial["total"],initial["status"]),(21,24,"FAIL"))
        report=json.loads((root/"claim005_synthetic_report.json").read_text())
        self.assertEqual((report["passed"],report["total"],report["status"]),(25,25,"PASS"))
        self.assertFalse(report["empirical_authorized"])
        self.assertTrue(report["benchmarks"]["ode"]["trajectory_support"])
        self.assertFalse(report["benchmarks"]["ode"]["full_support"])
        self.assertEqual(hashlib.sha256((root/"claim005_synthetic_report.json").read_bytes()).hexdigest(),
                         "89754936d1bededde860813d4323f3d3afda9a7e45679bcc5f442036437f613b")
        corrected=json.loads((root/"claim005_synthetic_corrective_report.json").read_text())
        self.assertEqual(corrected["status"],"PASS")
        self.assertFalse(corrected["empirical_authorized"])
        self.assertTrue(corrected["benchmarks"]["ode"]["trajectory_support"])
        self.assertFalse(corrected["benchmarks"]["ode"]["full_support"])
        self.assertEqual(corrected["blocks_per_rival_partition"],corrected["blocks_per_ode_positive_partition"])
        for name,sha in corrected["artifact_sha256"].items():
            self.assertEqual(hashlib.sha256((root/name).read_bytes()).hexdigest(),sha)
        for bench in corrected["benchmarks"].values():
            self.assertEqual([r["raw_dose"] for r in bench["calibration_assignments"]],list(s.CAL_DOSES)*3)
            self.assertEqual([r["stratum"] for r in bench["calibration_assignments"]],
                             [f"history-{j}" for j in range(3) for _ in s.CAL_DOSES])
        self.assertTrue(all(not v["full_support"] for k,v in report["benchmarks"].items() if k!="ode"))

    def test_spec_frozen_synthetic_only(self):
        import json
        from pathlib import Path
        spec=json.loads((Path(s.__file__).parent/"claim005_qualification_spec.json").read_text())
        self.assertFalse(spec["empirical_execution_authorized"])
        self.assertIsNone(spec["empirical_preregistration"])
        self.assertEqual(spec["fixture_ode_positive_blocks_per_confirmatory_partition"],s.ODE_POSITIVE_BLOCKS)
        self.assertEqual(spec["fixture_rival_blocks_per_confirmatory_partition"],s.BLOCKS)
        self.assertEqual(spec["synthetic_checkpoint_schedule"],list(s.TIMES))
        self.assertEqual(spec["score_gate_blocks_per_partition"],s.MONTE_BLOCKS)
        self.assertEqual(spec["family_size_upper_bound"],q.FAMILY_SIZE)


if __name__=="__main__":
    unittest.main()
