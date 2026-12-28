"""Dedicated optional-backend arithmetic checks. No experimental model run."""
import unittest
import numpy as np
from experiments import claim005_decoder as d
from experiments import claim005_trainer as t


class DecoderChecks(unittest.TestCase):
    def setUp(self):
        self.model=d.Decoder(d.Shape(vocab=7,context=5,layers=2,width=4,heads=2,mlp=6),17,"float64")
        self.x,self.length=d.pack([(1,2,3),(2,4)],0,7,5)
        self.target=np.array([4,5],dtype="int64")

    def test_all_parameter_families_gradient(self):
        model=self.model
        rng=np.random.default_rng(731)
        for arr in model.p.values():arr += rng.normal(0,.3,arr.shape)
        _,g=model.loss_grad(self.x,self.length,self.target)
        for name,arr in model.p.items():
            # Two representative entries and one largest analytic gradient
            # in every parameter tensor, including shared token embeddings.
            indices=[tuple(rng.integers(a) for a in arr.shape) for _ in range(2)]
            indices.append(np.unravel_index(np.argmax(np.abs(g[name])),arr.shape))
            for ix in indices:
                old=arr[ix];h=1e-5
                arr[ix]=old+h;lp=model.loss_grad(self.x,self.length,self.target)[0]
                arr[ix]=old-h;lm=model.loss_grad(self.x,self.length,self.target)[0]
                arr[ix]=old
                np.testing.assert_allclose(float(g[name][ix]),(lp-lm)/(2*h),
                                           rtol=2e-4,atol=2e-8,err_msg=f"{name} {ix}")

    def test_causal_and_right_padding(self):
        a,l=d.pack([(1,2)],0,7,5)
        # Read the same prefix with additional future tokens in the buffer.
        z=np.array([[1,2,3,6]],dtype="int64")
        np.testing.assert_allclose(self.model.logits(a,l),self.model.logits(z,l),atol=1e-12)
        np.testing.assert_allclose(self.model.logits(self.x,self.length)[1],
                                   self.model.logits(*d.pack([(2,4)],0,7,5))[0],atol=1e-12)
        with self.assertRaises(ValueError):d.pack([(1,0,3)],0,7,5)

    def test_full_vocab_ce_and_tied_weights(self):
        logits=self.model.logits(self.x,self.length)
        loss,g=self.model.loss_grad(self.x,self.length,self.target)
        calc=np.mean(np.log(np.exp(logits).sum(axis=1))-logits[np.arange(2),self.target])
        self.assertAlmostEqual(loss,calc)
        self.assertEqual(g["token"].shape,(7,4))
        self.assertNotIn("output.w",self.model.p)

    def test_stateless_sgd_and_weight_clone(self):
        model=self.model;original=model.digest()
        sham=model.clone();dose=model.clone()
        a=d.Optimizer(sham,"sgd",.02);b=d.Optimizer(dose,"sgd",.02)
        batch=(self.x,self.length,self.target)
        _,g=model.loss_grad(*batch)
        t._loss_step(sham,a,batch,batch,0.)
        t._loss_step(dose,b,batch,batch,2.)
        for name,v in model.p.items():
            np.testing.assert_allclose(sham.p[name],v-.02*g[name],atol=1e-12)
            np.testing.assert_allclose(dose.p[name],v-.06*g[name],atol=1e-12)
        self.assertEqual(original,model.digest())
        self.assertEqual(a.state()["m_norm"],0);self.assertEqual(b.state()["v_norm"],0)
        self.assertEqual(a.steps,1)

    def test_adam_retained_reset(self):
        model=self.model;opt=d.Optimizer(model,"adamw",.001)
        _,g=model.loss_grad(self.x,self.length,self.target);opt.step(model,g)
        self.assertGreater(opt.state()["m_norm"],0)
        retained=model.clone();reset=model.clone()
        a=opt.clone(retained);b=d.Optimizer(reset,"adamw",.001)
        self.assertEqual(a.state(),opt.state())
        self.assertEqual(b.steps,0)
        _,g=model.loss_grad(self.x,self.length,self.target)
        a.step(retained,g);b.step(reset,g)
        self.assertNotEqual(retained.digest(),reset.digest())
        self.assertEqual(opt.steps,1)

    def test_reproducible_float32_microfixture(self):
        s=d.Shape(vocab=7,context=5,layers=1,width=4,heads=2,mlp=6)
        a=d.Decoder(s,41);b=d.Decoder(s,41)
        self.assertEqual(a.digest(),b.digest())
        self.assertTrue(all(v.dtype==np.float32 for v in a.p.values()))
        self.assertNotEqual(a.digest(),d.Decoder(s,42).digest())
        batch=(self.x,self.length,self.target)
        oa=d.Optimizer(a,"adamw",.001);ob=d.Optimizer(b,"adamw",.001)
        t._train(a,oa,batch,2);t._train(b,ob,batch,2)
        self.assertEqual(a.digest(),b.digest())
        self.assertEqual(oa.state(),ob.state())
        self.assertTrue(all(v.dtype==np.float32 for v in a.p.values()))


if __name__=="__main__":
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(DecoderChecks)
    assigned=suite.countTestCases()
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    raise SystemExit(int(not assigned or result.testsRun!=assigned or bool(result.skipped) or not result.wasSuccessful()))
