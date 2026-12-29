"""Optional non-empirical decoder microfixtures for Step 6.7f."""
import unittest
import numpy as np

from experiments import claim005_decoder as decoder
from experiments import claim005_displacement as d


def norm_upper(x):
    # Enlarge measured float64 microfixture norms; this is a numerical
    # cross-check, not a certified norm computation or rounding proof.
    return float(np.linalg.norm(x))*1.000001+1e-12


class BoundChecks(unittest.TestCase):
    def test_microfixture_architecture_gradients_and_step(self):
        shape=decoder.Shape(7,context=4,layers=1,width=4,heads=2,mlp=6)
        bound_shape=d.BoundShape(**shape.__dict__)
        x,length=decoder.pack([(1,2,3),(2,4)],0,7,4)
        targets=np.array([2,3])
        for seed in (1,5,9):
            model=decoder.Decoder(shape,seed,dtype="float64")
            # Tiny deterministic arithmetic fixture, not proposed model.
            for k in model.p:
                model.p[k]*=.01
            self.assertEqual({k:v.shape for k,v in model.p.items()},d.roster(bound_shape))
            prepared={k:norm_upper(v) for k,v in model.p.items()}
            _,g0=model.loss_grad(x,length,targets)
            _,g1=model.loss_grad(x,length,targets[::-1])
            caps=d.ce_gradient_caps(bound_shape,prepared)
            for name in caps:
                self.assertLessEqual(float(np.linalg.norm(g0[name])),float(caps[name])+1e-12)
                self.assertLessEqual(float(np.linalg.norm(g1[name])),float(caps[name])+1e-12)
            for u in (.3,4.):
                sham=model.clone();dose=model.clone();lr=.001
                decoder.Optimizer(sham,"sgd",lr).step(sham,g0)
                decoder.Optimizer(dose,"sgd",lr).step(dose,{k:g0[k]+u*g1[k] for k in g0})
                cap={k:max(norm_upper(sham.p[k]),norm_upper(dose.p[k])) for k in g0}
                diff={k:norm_upper(sham.p[k]-dose.p[k]) for k in g0}
                M,D=d.logit_bounds(bound_shape,cap,diff)
                zs,zd=sham.logits(x,length),dose.logits(x,length)
                self.assertLessEqual(float(np.linalg.norm(zs,axis=1).max()),float(M)+1e-12)
                self.assertLessEqual(float(np.linalg.norm(zs-zd,axis=1).max()),float(D)+1e-12)
                pair=lambda z:1/(1+np.exp(-(z[:,1]-z[:,2])))
                observed=float(np.abs(pair(zs)-pair(zd)).max())
                cert=d.conditional_gap(bound_shape,prepared,lr,u)
                local=d.conditional_gap(bound_shape,prepared,lr,u,
                    ordinary_caps={k:norm_upper(v) for k,v in g0.items()},
                    withdrawal_caps={k:norm_upper(v) for k,v in g1.items()})
                self.assertLessEqual(observed,cert["raw_gap"]+1e-12)
                self.assertLessEqual(observed,local["raw_gap"]+1e-12)
                self.assertLess(cert["raw_gap"],1.)
                self.assertLessEqual(local["raw_gap"],cert["raw_gap"]+1e-12)


if __name__=="__main__":
    unittest.main(verbosity=2)
