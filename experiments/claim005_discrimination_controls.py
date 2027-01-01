"""Review 59 synthetic point and exact-rational controls. No learner execution."""
from fractions import Fraction as Q
from itertools import product
import math
import json

from experiments.claim005_ambiture import P, _rk4, _state


def shared_ruler_contrast(readings, absent, established):
    """Enclose (II_h-II_0-I_h+I_0)/span with one genuinely shared ruler."""
    def box(x):
        a, b = map(Q, x)
        if not 0 <= a <= b <= 1:
            raise ValueError("probability interval required")
        return a, b

    q = tuple(map(box, readings))
    if len(q) != 4:
        raise ValueError("exactly four assigned readings required")
    a, b = box(absent), box(established)
    span = (b[0]-a[1], b[1]-a[0])
    if span[0] <= 0:
        raise ValueError("positive shared span unestablished")
    n = (q[0][0]-q[1][1]-q[2][1]+q[3][0],
         q[0][1]-q[1][0]-q[2][0]+q[3][1])
    corners = [x/d for x in n for d in span]
    return {"numerator": n, "span": span, "contrast": (min(corners), max(corners))}


def selection_null():
    """Exact enumeration: true states hold fixed, matching reuses noisy bank.

    Independent scoring removes this particular conditional *mean* bias;
    the individual scored contrasts can still vary.
    """
    left, right = Q(2, 5), Q(3, 5)
    noise = (-Q(1, 10), Q(1, 10))
    reuse, independent = [], []
    matches = 0
    for e, f in product(noise, repeat=2):
        if left+e != right+f:
            continue
        matches += 1
        for g, h in product(noise, repeat=2):
            final = (right+h)-(left+g)
            reuse.append(final-((right+f)-(left+e)))
        for u, v, g, h in product(noise, repeat=4):
            independent.append((right+h)-(right+v)-((left+g)-(left+u)))
    def stats(v):
        return {"mean": sum(v, Q(0))/len(v), "range": (min(v), max(v)),
                "positive_fraction": Q(sum(x > 0 for x in v), len(v))}
    return {"match_probability": Q(matches, 4), "true_contrast": Q(0),
            "reuse_matching_bank": stats(reuse),
            "independent_scoring_bank": stats(independent)}


def c_order_lower(c0, delta_a, t):
    """Point evaluation of review-59 analytical common-force lower bound.

    Fixed illustrative P, not a numerical certificate or screening threshold.
    """
    if not 0 < c0 < 1 or not 0 < delta_a <= 1 or not 0 <= t <= 1:
        raise ValueError("unsupported synthetic fixture")
    k = min(P.alpha, P.gamma)-P.eta
    integ = t if k == 0 else math.expm1(k*t)/k
    return P.alpha*c0*(1-c0)*delta_a*math.exp(-(P.alpha+P.gamma)*t)*integ


def release_control(force_i, force_ii, steps, horizon=0.1):
    """Fixed synthetic Astra fixture; independent unequal forcing allowed."""
    if type(steps) is not int or steps < 1 or not 0 < horizon <= 1:
        raise ValueError("invalid synthetic clock")
    if min(force_i, force_ii) < 0 or not all(map(math.isfinite, (force_i, force_ii))):
        raise ValueError("finite nonnegative force required")
    a, b = (0.25, 0.5, 0.75), (0.25, 0.5, 0.75048)
    da = b[2]-a[2]
    dt = horizon/steps
    for i in range(steps):
        a = _state(_rk4(P,a,lambda _:force_i,i*dt,dt,"objectiva",1.))
        b = _state(_rk4(P,b,lambda _:force_ii,i*dt,dt,"objectiva",1.))
    return {"difference": tuple(y-x for x,y in zip(a,b)),
            "C_lower_if_common_force": c_order_lower(0.25,da,horizon)
            if force_i == force_ii else None,
            "mode": "SYNTHETIC_POINT_ONLY_NOT_ENCLOSURE"}


def variance_sensitivity():
    """Illustrative single-contrast normal planning; no empirical variance/n."""
    ratios = (Q(1,20),Q(1,10),Q(1,5),Q(1,2),Q(1))
    # Deliberately rounded illustrative z-sum, not an adopted test.
    rows = [{"standardized_gap":r,"illustrative_heldout_blocks":
             math.ceil((Q(14,5)/r)**2)} for r in ratios]
    return {"rows":rows, "planning_seconds":24480,
            "illustrative_pair_seconds":(100,640),
            "max_all_pairs_before_other_overhead":(24480//640,24480//100),
            "heldout_if_equal_thirds":(24480//640//3,24480//100//3),
            "scope":"CONDITIONAL_NORMAL_APPROXIMATION_NOT_POWER_OR_REGISTERED_N"}


def report():
    return {"scope": "SYNTHETIC_ONLY", "execution_authorized": False,
            "selection_null": selection_null(),
            "variance_sensitivity": variance_sensitivity(),
            "release": [{"forces": [a,b], "steps": n,
                         **release_control(a,b,n)}
                        for a,b in ((0,0),(.02,.02),(1,1),(.02,0),(1,0))
                        for n in (32,128,512,2048)]}


if __name__ == "__main__":
    print(json.dumps(report(), default=str, indent=2, sort_keys=True))
