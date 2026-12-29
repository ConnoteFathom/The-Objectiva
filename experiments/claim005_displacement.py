"""Step 6.7f: conditional one-update displacement bound, real arithmetic.

No model initialization, collection, NumPy import or empirical authorization.
Frobenius tensor caps and CE gradient bounds are conditional, not a
certificate of the prepared-weight population or of float32 roundoff.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt

from experiments import claim005_feasibility as s


@dataclass(frozen=True)
class BoundShape:
    vocab: int
    context: int = 32
    layers: int = 2
    width: int = 64
    heads: int = 4
    mlp: int = 128
    epsilon: float = 1e-5

    def __post_init__(self):
        ds = (self.vocab, self.context, self.layers, self.width, self.heads, self.mlp)
        if (any(type(v) is not int or v < 1 for v in ds) or self.vocab < 2
                or self.width % self.heads or not 0 < self.epsilon < 1):
            raise ValueError("invalid decoder shape")


def roster(shape):
    """Exact registered decoder tensor names and dimensions."""
    w = shape.width
    out = {"token": (shape.vocab, w), "position": (shape.context, w)}
    def ln(name):
        out[name+".g"] = out[name+".b"] = (w,)
    def linear(name, a, b):
        out[name+".w"] = (a, b)
        out[name+".b"] = (b,)
    for i in range(shape.layers):
        n = f"b{i}"
        ln(n+".ln1"); linear(n+".qkv", w, 3*w); linear(n+".out", w, w)
        ln(n+".ln2"); linear(n+".up", w, shape.mlp); linear(n+".down", shape.mlp, w)
    ln("final")
    return out


def sqrt_up(x):
    """Conservative rational sqrt, using integer ceiling (12 decimal places)."""
    x = Q(x)
    if x < 0:
        raise ValueError("negative squared bound")
    scale = 10**12
    z = isqrt((x.numerator * scale**2)//x.denominator)
    if z*z*x.denominator < x.numerator*scale**2:
        z += 1
    return Q(z, scale)


def caps(shape, values):
    if set(values) != set(roster(shape)):
        raise ValueError("incomplete tensor caps")
    out = {k: s._fraction(v) if not isinstance(v, Q) else v for k,v in values.items()}
    if any(v < 0 for v in out.values()):
        raise ValueError("negative tensor cap")
    return out


def logit_bounds(shape, magnitude, displacement):
    """Upper bounds on row L2 logit norm and difference for identical input.

    Each tensor's Frobenius norms in BOTH branches are <= magnitude, and
    Frobenius difference <= displacement. The second output is homogeneous
    linear in displacement for fixed magnitude. Exact rational operations;
    positive square roots are rounded upward. This is real-arithmetic
    analysis of the pinned architecture, not a float32 enclosure.
    """
    m, d = caps(shape, magnitude), caps(shape, displacement)
    sw = sqrt_up(shape.width)
    sh = sqrt_up(shape.heads)
    inv_eps = sqrt_up(1/s._fraction(shape.epsilon))
    inv_head = sqrt_up(Q(shape.heads,shape.width))
    def linear(x,n):
        a,b = x
        return (a*m[n+".w"]+m[n+".b"],
                b*m[n+".w"]+a*d[n+".w"]+d[n+".b"])
    def norm(x,n):
        # Normalized vector has norm <= sqrt(width). Its Jacobian
        # is the centered projection with singular values <= 1/sqrt(eps).
        return (sw*m[n+".g"]+m[n+".b"],
                x[1]*m[n+".g"]*inv_eps+sw*d[n+".g"]+d[n+".b"])
    def add(x,y):
        return x[0]+y[0],x[1]+y[1]
    y = m["token"]+m["position"], d["token"]+d["position"]
    for i in range(shape.layers):
        n=f"b{i}"
        a,b=linear(norm(y,n+".ln1"),n+".qkv")
        # Each head Q,K,V has norm <= a, difference <= b.
        # Score-vector L-infinity difference <= 2*a*b/sqrt(head_dim).
        # Softmax L-inf -> L1 Lipschitz <= 1, by its Jacobian and
        # mean absolute deviation <= square root of variance.
        ctx=(sh*a,sh*(b+2*a*a*b*inv_head))
        y=add(y,linear(ctx,n+".out"))
        a,b=linear(norm(y,n+".ln2"),n+".up")
        # |GELU(x)| <= |x| and |GELU'(x)| <= 5/2 for this tanh form.
        y=add(y,linear((a,Q(5,2)*b),n+".down"))
    a,b=norm(y,"final")
    # Tied output weights: both the embedding/input and the output
    # occurrence are included in the displacement.
    return a*m["token"],b*m["token"]+a*d["token"]


def ce_gradient_caps(shape, prepared_caps):
    """Per-tensor Frobenius bounds on the mean CE gradient at prepared weights.

    For each tensor the unit-direction derivative of the full logit
    map is bounded by the corresponding coefficient of the homogeneous
    displacement bound (take the infinitesimal limit of the cap envelope).
    Softmax-minus-one-hot L2 norm <= sqrt(2); the mean over arbitrary
    batch rows has the same bound. No training loss value is observed.
    """
    m=caps(shape,prepared_caps)
    g={}
    for name in m:
        direction=dict.fromkeys(m,Q(0)); direction[name]=Q(1)
        g[name]=sqrt_up(2)*logit_bounds(shape,m,direction)[1]
    return g


def conditional_gap(shape,prepared_caps,lr,dose,*,ordinary_caps=None,withdrawal_caps=None):
    """Bound raw pair probability difference of one matched SGD update.

    In exact real arithmetic theta_sham=theta-lr*g0 and
    theta_dose=theta-lr*(g0+u*g1), so the tensor displacement is at
    most lr*u*||g1||. By default both gradient caps come from CE.
    Supplied gradient caps must be independently justified; no observed
    maximum, certificate of population support, or rounding proof here.
    """
    lr,u=s._fraction(lr),s._fraction(dose)
    if lr<=0 or u<0 or (ordinary_caps is None)!=(withdrawal_caps is None):
        raise ValueError("invalid step or incomplete gradient caps")
    m=caps(shape,prepared_caps)
    if ordinary_caps is None:
        g0=g1=ce_gradient_caps(shape,m)
    else:
        g0,g1=caps(shape,ordinary_caps),caps(shape,withdrawal_caps)
    delta={k:lr*u*g1[k] for k in m}
    envelope={k:m[k]+lr*g0[k]+delta[k] for k in m}
    _,gap=logit_bounds(shape,envelope,delta)
    # Difference of two coordinates <= sqrt(2) * L2 difference;
    # conditional pair probability is sigmoid(logit gap), slope <= 1/4.
    raw=min(Q(1),sqrt_up(2)*gap/4)
    return {"raw_gap":s._out(0,raw).hi,
            "used_supplied_gradient_caps":ordinary_caps is not None,
            "scope":"conditional real-arithmetic norm bounds only",
            "population_support_established":False,"float32_enclosed":False}
