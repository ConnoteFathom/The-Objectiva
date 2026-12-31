"""Review 49 structural controls; never execute an instrument model."""
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import unittest

from experiments import claim005_bounded_backend as b
from experiments import claim005_contextual_candidate as c

HERE=Path(c.__file__).parent


class ContextualCandidateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.old=b.roster()
        cls.new=b.roster(c.encode)
        cls.report=json.loads((HERE/"claim005_contextual_candidate_report.json").read_text())

    def test_old_obstructions_and_historical_report(self):
        result=c.old_exclusion(self.old)
        self.assertEqual(result,self.report["original_exclusion"])
        self.assertEqual(result["distinct_exchange_vectors"],
            {f"{role}:{ch}":1 for role in ("bank1","bank2","reference") for ch in ("C","E")})
        self.assertTrue(result["exchange_impossible"])
        self.assertTrue(result["pair_mass_impossible"])
        self.assertEqual(Q(result["max_norm_squared"]),Q(4159,4096))
        self.assertLess(Q(result["pair_mass_upper"]),Q(427608,1000000))
        self.assertEqual(hashlib.sha256((HERE/"claim005_bounded_backend_initial_report.json").read_bytes()).hexdigest(),
                         "7984aa23e73174b45af539f3eca1c4fc2191f7af6186b2c90721e9062169ebd8")

    def test_roster_geometry_and_interaction(self):
        self.assertEqual(self.new["train"],self.old["train"])
        self.assertEqual(self.new["probes"],self.old["probes"])
        features=dict(self.new["features"])
        for prefix,x in features.items():
            self.assertEqual(x,c.encode(prefix))
            self.assertEqual(len(x),c.WIDTH)
            self.assertLessEqual(sum(map(abs,x[:-1])),64)
            self.assertEqual(x[-1],64)
        for name,prefix in self.new["probes"].items():
            if not name.startswith("shortcut:") or not name.endswith(":correct"): continue
            exchanged=self.new["probes"][name.removesuffix(":correct")+":exchange"]
            i,sign,ctx=c.context(c._words(prefix))
            j,other,peer=c.context(c._words(exchanged))
            self.assertEqual((i,sign,ctx),(j,-other,peer))
            lo=c.BASE_WIDTH+i*len(c.VOCAB);hi=lo+len(c.VOCAB)
            self.assertEqual(features[prefix][lo:hi],tuple(-v for v in features[exchanged][lo:hi]))
            self.assertTrue(any(features[prefix][lo:hi]))
        self.assertEqual(max(Q(sum(v*v for v in x),64**2) for x in features.values()),
                         Q(self.report["max_norm_squared"]))

    def test_label_free_rank_and_pivot_inverse(self):
        caps=c.capacity(self.new)
        self.assertEqual(caps,self.report["capacity"])
        self.assertEqual(sorted(v["rank"] for v in caps.values()),[2,5])
        for v in caps.values():
            self.assertEqual(v["rank"],v["distinct_contexts"])
            self.assertTrue(v["all_probe_contexts_in_scaffold"])
            self.assertEqual(Q(v["arbitrary_pair_gap_2_weight_abs_bound"]),Q(64,5))
        self.assertEqual(c._ranks([(64,0),(64,0)]),(1,None))

    def test_nonexpansive_grid_and_wide_synthetic_primitive(self):
        # 3-class artificial input; not a scaffold, anchor or instrument prompt.
        width=c.WIDTH
        w=((0,)*width,)*3
        x=(8,)+(0,)*(width-2)+(64,)
        z=(-8,)+(0,)*(width-2)+(64,)
        new,err=b.step(w,[(x,0),(z,1)],[(x,2)],Q(1,8),Q(1))
        self.assertEqual(len(new[0]),width)
        self.assertLessEqual(err,b.STEP_ERROR)
        for k,row in enumerate(new):
            for j,v in enumerate(row):
                exact=-Q(1,8)*((Q(1,3)-(k==0))*Q(x[j],64)/2+
                                (Q(1,3)-(k==1))*Q(z[j],64)/2+
                                (Q(1,3)-(k==2))*Q(x[j],64))
                self.assertLessEqual(abs(Q(v,b.W_SCALE)-exact),err)
        import math
        n=72*width
        root=math.isqrt(n)+(math.isqrt(n)**2!=n)
        grid=[(Q(lr),Q(u)) for lr in c.t.LEARNING_RATES for u in c.t.DOSES]
        self.assertTrue(all(lr*(1+u)<=2 for lr,u in grid))
        self.assertEqual(b.error_budget(72,grid,width=width),root*len(grid)*b.STEP_ERROR)
        with self.assertRaises(ValueError):b.logits(w,(64,64))

    def test_regenerate_and_work_counts(self):
        self.assertEqual(c.build_report(),self.report)
        work=self.report["nominal_preflight_only_work"]
        self.assertEqual(work["sgd_steps"],11900)
        self.assertEqual(work["packed_point_logit_bytes"],8110080)
        self.assertEqual(self.report["execution"],"LOCKED")
        self.assertEqual(self.report["estimand"],"AUTHOR_DECISION_REQUIRED")


if __name__=="__main__":
    unittest.main()
