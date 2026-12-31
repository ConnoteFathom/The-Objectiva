"""Construction-only checks: artificial head arithmetic, real roster geometry."""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
import json
from pathlib import Path
import random
import unittest

from experiments import claim005_bounded_backend as b
from experiments import claim005_bounded_architecture as arch
from experiments import claim005_pilot as p


def dec(q):
    return Decimal(q.numerator)/Decimal(q.denominator)


class BoundedBackendTests(unittest.TestCase):
    def test_frozen_full_roster(self):
        frame=b.roster()
        self.assertEqual(frame["vocabulary"],p.vocabulary())
        self.assertEqual(len(frame["train"]),87)
        self.assertEqual(len(frame["probes"]),120)
        self.assertEqual(len(frame["features"]),163)
        self.assertEqual(sum(n for _,n in frame["train"]["scaffold"]),72)
        for prefix,x in frame["features"]:
            self.assertEqual(x,b.encode(prefix))
            self.assertLessEqual(sum(map(abs,x[:-1])),64)
            self.assertEqual(x[-1],64)
        self.assertEqual(arch.digest(frame),b.build_report()["frame_sha256"])
        self.assertFalse(b.EXECUTION_AUTHORIZED)

    def test_population_init_and_support(self):
        w=b.initial_head(0,3)
        self.assertEqual(w,b.initial_head(0,3))
        self.assertNotEqual(w,b.initial_head(1,3))
        self.assertTrue(all(abs(v)==b.JITTER*b.W_SCALE for row in w for v in row))
        with self.assertRaises(ValueError): b.initial_head(-1,3)
        with self.assertRaises(ValueError): b.encode(range(33))

    def test_full_softmax_enclosures(self):
        rng=random.Random(49)
        with localcontext() as ctx:
            ctx.prec=100
            for n in (2,3,8,72):
                for _ in range(4):
                    z=[rng.randrange(-100*b.LOGIT_SCALE,100*b.LOGIT_SCALE) for _ in range(n)]
                    actual=[(Decimal(v-max(z))/b.LOGIT_SCALE).exp() for v in z]
                    total=sum(actual)
                    for v,(lo,hi) in zip(actual,b.probabilities(z)):
                        self.assertLessEqual(Decimal(lo)/b.P_SCALE,v/total)
                        self.assertGreaterEqual(Decimal(hi)/b.P_SCALE,v/total)
                        self.assertLessEqual(Q(hi-lo,b.P_SCALE),Q(n+1,1<<70))

    def test_full_gradient_rounding_and_multiplicities(self):
        w=tuple((0,)*65 for _ in range(3))
        x=b.encode((1,2)); y=b.encode((3,2))
        ordinary=[(x,0),(x,0),(y,1)]
        withdrawal=[(x,2),(y,0)]
        lr,u=Q(1,8),Q(7,5)
        new,err=b.step(w,iter(ordinary),iter(withdrawal),lr,u)
        self.assertEqual((new,err),b.step(w,reversed(ordinary),reversed(withdrawal),lr,u))
        for k,row in enumerate(new):
            for j,v in enumerate(row):
                def grad(rows):
                    return sum((Q(1,3)-(k==target))*Q(z[j],64)
                               for z,target in rows)/len(rows)
                exact=-lr*(grad(ordinary)+u*grad(withdrawal))
                self.assertLessEqual(abs(Q(v,b.W_SCALE)-exact),err)
        self.assertLessEqual(err,b.STEP_ERROR)

    def test_nonzero_head_against_independent_decimal_gradient(self):
        rng=random.Random(50)
        w=tuple(tuple(rng.randrange(-b.W_SCALE,b.W_SCALE) for _ in range(65)) for _ in range(4))
        xs=[b.encode(tuple(rng.randrange(13) for _ in range(8))) for _ in range(3)]
        a=[(xs[0],1),(xs[1],2),(xs[1],3)]
        d=[(xs[2],0),(xs[1],2)]
        lr,u=Q(1,10),Q(16)
        new,err=b.step(w,a,d,lr,u)
        with localcontext() as ctx:
            ctx.prec=100
            def gradient(rows,k,j):
                total=Decimal(0)
                for x,target in rows:
                    z=b.logits(w,x); probs=[(Decimal(v-max(z))/b.LOGIT_SCALE).exp() for v in z]
                    total+=(probs[k]/sum(probs)-(k==target))*Decimal(x[j])/64
                return total/len(rows)
            for k,row in enumerate(new):
                for j,v in enumerate(row):
                    expected=Decimal(w[k][j])/b.W_SCALE-dec(lr)*(gradient(a,k,j)+dec(u)*gradient(d,k,j))
                    self.assertLessEqual(abs(Decimal(v)/b.W_SCALE-expected),dec(err)+Decimal("1e-90"))
        self.assertLessEqual(err,b.STEP_ERROR)

    def test_invalid_and_complete_archives(self):
        z=(-(1<<63),0,(1<<63)-1)
        self.assertEqual(z,b.unpack_logits(b.pack_logits(z,3),3))
        with self.assertRaises(ValueError): b.pack_logits(z,4)
        with self.assertRaises(ValueError): b.unpack_logits(b.pack_logits(z,3)[:-1],3)
        with self.assertRaises(ValueError): b.pack_logits((1<<63,0),2)
        with self.assertRaises(ValueError): b.step(((0,)*65,)*2,[],[],Q(1,4),0)
        with self.assertRaises(ValueError): b.gradient(((0,)*65,)*2,[(b.encode((1,)),2)])

    def test_error_budget_and_report_ceiling(self):
        steps=[(Q(1,8),0)]*200
        self.assertEqual(b.error_budget(72,steps),69*200*b.STEP_ERROR)
        self.assertEqual(b.error_budget(72,steps,initial_scatter=True),
                         69*(b.JITTER+200*b.STEP_ERROR))
        self.assertEqual(b.error_budget(72,[(Q(1,8),16)]*2),
                         69*b.STEP_ERROR*Q(17,8))
        report=b.build_report()
        self.assertEqual(report,json.loads(json.dumps(report)))
        self.assertEqual(report,json.loads(Path(b.__file__).with_name(
            "claim005_bounded_backend_report.json").read_text()))
        self.assertEqual(report["gate"]["collection"],"LOCKED")
        self.assertEqual(report["gate"]["anchor_accuracy"],"NOT_ESTABLISHED")

if __name__=="__main__":
    unittest.main()
