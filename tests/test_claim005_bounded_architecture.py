import json
import math
from fractions import Fraction as Q
from pathlib import Path
import random
import unittest
from dataclasses import replace
from experiments import claim005_bounded_architecture as b
from experiments import claim005_feasibility as s


class BoundedArchitecture(unittest.TestCase):
    def frame(self):
        return b.FeatureFrame.build("a"*64,("t1","t2"),("p1","p2"),
            {"t1":(1,0),"t2":(0,-1),"p1":(-1,0),"p2":(0,1)})

    def test_frame_geometry_and_binding(self):
        f=self.frame()
        self.assertEqual(f.augmented_gram,1)
        self.assertEqual(f.norm_squared_cap,2)
        self.assertEqual(b.linear_logit_gap(f,Q(1,1000),Q(3,10)),Q(3,5000))
        self.assertEqual(b.linear_logit_gap(f,1,0),0)
        reordered=b.FeatureFrame.build("a"*64,("t2","t1"),("p2","p1"),
                   {"p2":(0,1),"p1":(-1,0),"t2":(0,-1),"t1":(1,0)})
        self.assertEqual(f.sha256,reordered.sha256)
        self.assertNotEqual(f.sha256,replace(f,encoder_sha256="b"*64).sha256)
        changed=b.FeatureFrame.build("a"*64,("t1","t2"),("p1","p2"),
                   {"t1":(1,0),"t2":(0,-1),"p1":(1,0),"p2":(0,1)})
        self.assertNotEqual(f.sha256,changed.sha256)
        self.assertEqual(changed.augmented_gram,2)

    def test_invalid_frames(self):
        f=self.frame()
        for rows in (f.rows[:-1],f.rows+(f.rows[0],)):
            with self.assertRaises(ValueError):
                replace(f,rows=rows)
        with self.assertRaises(ValueError):
            replace(f,train=("p1","t1","t2"))
        for x,y in (((1,),(math.nan,)),((1,),(1,2))):
            with self.assertRaises(ValueError):
                b.FeatureFrame.build("a"*64,("t",),("p",),{"t":x,"p":y})

    def test_linear_reference_gap(self):
        f=self.frame();d=dict(f.rows);rng=random.Random(3827)
        ordinary=((tuple(map(float,d["t1"])),0),(tuple(map(float,d["t2"])),2))
        withdraw=((tuple(map(float,d["t1"])),1),(tuple(map(float,d["t2"])),0))
        for _ in range(20):
            w=tuple(tuple(rng.uniform(-3,3) for _ in range(3)) for _ in range(3))
            g=b.ce_gradient(w,withdraw)
            sham=b.reference_step(w,ordinary,withdraw,.01,0)
            for u in (.3,1,4,16):
                new=b.reference_step(w,ordinary,withdraw,.01,u)
                for i in f.probe:
                    x=tuple(map(float,d[i]))
                    z1,z0=b.logits(new,x),b.logits(sham,x)
                    pred=-.01*u*sum((a-c)*v for a,c,v in zip(g[0],g[1],x))
                    gap=(z1[0]-z1[1])-(z0[0]-z0[1])
                    self.assertAlmostEqual(gap,pred,places=12)
                    self.assertLessEqual(abs(gap),float(b.linear_logit_gap(f,.01,u))+1e-12)
                    p1=b.prob(z1[:2])[0];p0=b.prob(z0[:2])[0]
                    self.assertLessEqual(abs(p1-p0),float(b.linear_logit_gap(f,.01,u))/4+1e-12)

    def test_log_rate_identity_and_numerical_error(self):
        g=Q(1,1000)
        self.assertEqual(b.log_rate_cap(g,0,1,Q(1,10**12),Q(1,100)),Q(1,10))
        with self.assertRaises(ValueError):
            b.log_rate_cap(g,0,1,0,Q(1,100))
        self.assertGreater(b.log_rate_cap(g,0,1,Q(1,10000),Q(1,100),
                                         numerical_raw_error=Q(1,10000)),Q(1,10))

    def test_bank_log_rate(self):
        rng=random.Random(184)
        for _ in range(150):
            a=.1;span=.7;L=.05;dt=.01
            z=[rng.uniform(-1,1) for _ in range(5)];g=rng.uniform(0,.5)
            z1=[v+rng.uniform(-g,g) for v in z]
            raw=lambda zs:math.fsum(1/(1+math.exp(-x)) for x in zs)/len(zs)
            x,y=raw(z),raw(z1)
            self.assertTrue(a+span*L<=min(x,y)<=max(x,y)<=a+span)
            self.assertLessEqual(abs(math.log((x-a)/(y-a))/dt),
                                 float(b.log_rate_cap(g,a,span,L,dt))+1e-10)
        f=self.frame()
        self.assertLess(b.residual_radius(lambda u:b.linear_logit_gap(f,.001,u),.3,
                          absent_upper=.1,span_lower=.25,floor=.05,dt=.01),
                        s.support_radius(s.contrast(("a","b","c"),"a",.3),.05,.01))

    def test_projected_nonlinear_microfixture(self):
        rng=random.Random(820)
        def project(M,r):
            n=math.sqrt(sum(x*x for row in M for x in row))
            return [[x*min(1,r/n) for x in row] for row in M] if n else M
        def forward(W,U,V,x):
            a=[math.tanh(z) for z in b.logits(U,x)]
            return [c+d for c,d in zip(b.logits(W,x),b.logits(V,a))],a
        def grads(W,U,V,x,y):
            z,a=forward(W,U,V,x)
            e=[p-(j==y) for j,p in enumerate(b.prob(z))]
            gw=[[p*t for t in x] for p in e]
            gv=[[p*t for t in a] for p in e]
            gu=[[sum(e[j]*V[j][k] for j in range(3))*(1-a[k]**2)*t for t in x]
                for k in range(2)]
            return gw,gu,gv
        for _ in range(50):
            W,U,V=[project([[rng.uniform(-1,1) for _ in range(2)] for _ in range(h)],c)
                   for h,c in ((3,1),(2,.5),(3,.5))]
            ordinary=grads(W,U,V,(.4,1.),0)
            withdraw=grads(W,U,V,(-.5,1.),1)
            def step(u):
                return [project([[x-.01*(g+u*h) for x,g,h in zip(row,a,c)]
                                for row,a,c in zip(M,G,H)],cap)
                        for M,G,H,cap in zip((W,U,V),ordinary,withdraw,(1,.5,.5))]
            sham=step(0)
            for u in (.3,4,16):
                z,_=forward(*step(u),(.5,1.));z0,_=forward(*sham,(.5,1.))
                g=abs((z[0]-z[1])-(z0[0]-z0[1]))
                cap=b.nonlinear_logit_gap(.01,u,Q(5,4),2,Q(1,2),Q(1,2))
                self.assertLessEqual(g,float(cap)+1e-12)

    def test_force_toy_is_not_confirmation(self):
        r=b.force_toy()
        self.assertEqual(r["positive_history_dose_cells"],27)
        self.assertTrue(all(x["within_point_tolerance"] for x in r["rows"]))
        self.assertIsNone(r["statistical_gate_pass"])
        self.assertFalse(r["empirical_evidence"])
        self.assertAlmostEqual(r["pooled_unit_conversion"],.1400419755,places=9)
        self.assertAlmostEqual(r["rows"][-1]["maximum_point_residual"],.041823,places=6)

    def test_geometry_and_feedback(self):
        r={x["probe"]:x for x in b.geometry_toy()["rows"]}
        self.assertEqual(r["orthogonal-C"]["augmented_dot"],"0")
        self.assertAlmostEqual(r["orthogonal-C"]["dose_minus_sham_pair_logit"],0)
        self.assertAlmostEqual(r["E"]["dose_minus_sham_pair_logit"],
                               2*r["overlapping-C"]["dose_minus_sham_pair_logit"])
        a=b.build_report()["toy_open_closed_replay"]
        self.assertLess(a["negative_closed"][-1],.1)
        self.assertGreater(a["positive_closed"][-1],.9)
        self.assertGreater(a["negative_open"][-1],.9)
        self.assertGreater(a["positive_open"][-1],.9)

    def test_report_and_lock(self):
        path=Path(b.__file__).with_name("claim005_bounded_architecture_report.json")
        r=b.build_report()
        self.assertEqual(json.dumps(r,indent=2,sort_keys=True)+"\n",path.read_text())
        for k in ("empirical_execution_authorized","product_method_adopted",
                  "population_estimand_changed","actual_population_support_established",
                  "float32_certified"):
            self.assertFalse(r[k])
        self.assertIsNone(r["actual_registered_n"])
        self.assertEqual(r["status"],"POWER_NOT_ESTABLISHED")
        self.assertTrue(r["original_decoder_unchanged"])
