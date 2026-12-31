"""Step 6.7n: joint qualification feasibility, construction only.

All budgets are conditional arithmetic, not measured performance, registered
sample sizes, adoption of a statistical method, or permission to collect.
"""
from dataclasses import asdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from pathlib import Path
from statistics import fmean
import hashlib

from experiments import claim005_bounded_architecture as a
from experiments import claim005_feasibility as s
from experiments import claim005_force_design as f
from experiments import claim005_measurement as m
from experiments import claim005_population_support as u
from experiments import claim005_precision as precision
from experiments import claim005_qualification as q
from experiments import claim005_reference_policy as r
from experiments import claim005_trainer as t

METHOD = "shared-ruler-reference-candidate-v2"
BASE = "7b70e4ef5daf494abe633314279f1fb77deb86d8"
MARGIN = r.MARGIN
LIMIT = 10**9


def shared_difference(raw_one, raw_two, box):
    """Subtract on the common ruler before enclosing: (r1-r2)/(b-a).

    All four quotient corners are required (numerator can be negative or
    straddle zero). Raw intervals remain unit-domain, unlike signed ratios.
    """
    raw_one.unit()
    raw_two.unit()
    if not isinstance(box, s.AffineBox):
        raise ValueError("shared positive-span affine box required")
    num = Q(raw_one.lo)-Q(raw_two.hi), Q(raw_one.hi)-Q(raw_two.lo)
    den = (Q(box.established.lo)-Q(box.absent.hi),
           Q(box.established.hi)-Q(box.absent.lo))
    vals = [n/d for n, d in product(num, den)]
    return s._out(min(vals), max(vals))


def _refine_block(block, boxes):
    """Internal: only applied to freshly rebuilt 6.7m archive/fixture rows."""
    if boxes is None:
        return {**block, "legacy_channels": block["channels"], "shared_comparisons": []}
    raw = {}
    expected = {(cell, role, ch) for cell in r.CELLS for role in r.ROLES for ch, _ in r.CHANNELS}
    for row in block["rows"]:
        key = tuple(row["cell"]), row["role"], row["channel"]
        if key not in expected or key in raw:
            raise ValueError("wrong shared reference roster")
        raw[key] = q.Interval(**row["raw"]["pair"]).unit()
    if set(raw) != expected:
        raise ValueError("missing shared reference rows")
    comparisons = []
    channels = {}
    for ch, _ in r.CHANNELS:
        agreement, dev = [], []
        for cell in r.CELLS:
            pairs = [("bank1", "bank2")]
            if cell[0] == "intermediate":
                pairs.extend((bank, "reference") for bank in ("bank1", "bank2"))
            for one, two in pairs:
                iv = shared_difference(raw[cell, one, ch], raw[cell, two, ch], boxes[ch])
                comparisons.append({"cell": cell, "channel": ch, "one": one, "two": two,
                                    "difference": asdict(iv)})
                if two == "bank2":
                    agreement.append(r.max_abs(iv) <= MARGIN)
                else:
                    dev.append(r.max_abs(iv))
        channels[ch] = {**block["channels"][ch], "repeat_fraction": fmean(agreement),
                        "max_intermediate_deviation": float(max(dev))}
    return {**block, "channels": channels, "legacy_channels": block["channels"],
            "shared_comparisons": comparisons}


def block_reference(records, boxes):
    """A separate candidate; 6.7m and its reproducible report stay unchanged."""
    return _refine_block(r.block_reference(records, boxes), boxes)


def archive_reference(verification, fit, manifest, alpha):
    """Rebuild the original complete archive path, then refine comparisons.

    No external summary acceptance or adoption by the force qualification gate.
    """
    old = r.archive_reference(verification, fit, manifest, alpha)
    boxes = None if old["ruler"]["boxes"] is None else m._box_from_artifact(old["ruler"])
    blocks = {key: _refine_block(block, boxes) for key, block in old["blocks"].items()}
    body = {**{k: v for k, v in old.items() if k != "sha256"},
            "method": METHOD, "legacy_artifact_sha256": old["sha256"],
            "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "blocks": blocks, **r._summarize(blocks)}
    return {**body, "sha256": q.digest(body)}


def maximum_ruler_extent(a0, b0, scatter, pair_gap):
    """Sufficient budget for every complete raw interval on a verification block.

    Nominal means a0,b0, box within radius R of each, and every bank/level
    raw interval within scatter of its assigned affine target. Pair_gap is
    an independently stipulated bound on the complete raw difference range.
    R <= min((M D - scatter)/(1+2M), (D-pair_gap/M)/2, (D-1/4)/2).
    """
    a0, b0, scatter, pair_gap = map(m.rational, (a0, b0, scatter, pair_gap))
    if not 0 <= a0 < b0 <= 1 or not 0 <= scatter <= 1 or not 0 <= pair_gap <= 1:
        raise ValueError("invalid raw reference budget")
    D = b0-a0
    limits = {"signed_target": (MARGIN*D-scatter)/(1+2*MARGIN),
              "shared_pair": (D-pair_gap/MARGIN)/2,
              "minimum_span": (D-Q(1,4))/2}
    name = min(limits, key=limits.get)
    return limits[name], name, limits


@lru_cache(maxsize=64)
def _log_upper(x):
    return s.log_bounds(x)[1]


def fit_radius(n, method, alpha, sd=0):
    """Outward bound at stipulated sample endpoint SD, NOT population SD."""
    alpha, sd = map(m.rational, (alpha, sd))
    if type(n) is not int or n < 2 or not 0 < alpha < 1 or not 0 <= sd <= 1:
        raise ValueError("invalid fit-radius scenario")
    if method == "hoeffding":
        return r._sqrt_upper(_log_upper(8/alpha)/(2*n))
    if method == "bernstein_candidate":
        x = _log_upper(32/alpha)
        return r._sqrt_upper(2*sd*sd*x/n)+7*x/(3*(n-1))
    raise ValueError("unrecognized ruler method")


def _search(good, limit=LIMIT):
    if type(limit) is not int or limit < 2:
        raise ValueError("invalid arithmetic search limit")
    hi = 2
    while hi < limit and not good(hi):
        hi = min(2*hi, limit)
    if not good(hi):
        return None
    lo = 1
    while hi-lo > 1:
        mid = (hi+lo)//2
        if good(mid):
            hi = mid
        else:
            lo = mid
    return hi


def fit_requirement(a0, b0, scatter, pair_gap, alpha, method, sd=0,
                    *, mode="centered", fit_halfwidth=0, limit=LIMIT):
    """Two distinct scenarios: exact centered fit or coverage-width bound.

    Centered assumes point sample centers exactly at population anchor means,
    with all input endpoint slacks <= fit_halfwidth. Coverage-width assumes
    mean coverage and a sample endpoint mean interval width <= 2*fit_halfwidth;
    the whole ruler then lies within 2*radius+2*fit_halfwidth of that mean.
    Bernstein also requires an actual sample endpoint SD bound for all eight
    endpoints. Neither condition on observed SD is a probability bound on it.
    """
    a0, b0, scatter, pair_gap, alpha, sd, h = map(
        m.rational, (a0,b0,scatter,pair_gap,alpha,sd,fit_halfwidth))
    if h<0 or h>1 or mode not in ("centered","coverage_width"):
        raise ValueError("invalid fit-center scenario")
    cap, limiting, _ = maximum_ruler_extent(a0,b0,scatter,pair_gap)
    factor = 1 if mode == "centered" else 2
    # Validate method, alpha and SD even when the cap is impossible.
    fit_radius(2, method, alpha, sd)
    # Small explicit unit-range rounding allowance in addition to the
    # rational budget. The actual frozen rectangle must still be checked.
    rounding=Q(1,2**49)
    def extent(n):
        return factor*(fit_radius(n,method,alpha,sd)+h)+rounding
    n = _search(lambda n: extent(n) <= cap, limit)
    return {"fit_n_arithmetic": n, "mode": mode, "method": method,
            "sample_endpoint_sd_cap": float(sd), "fit_input_halfwidth": float(h),
            "max_extent": float(cap), "limiting_constraint": limiting,
            "rounding_allowance": float(rounding),
            "extent_at_n": None if n is None else s._out(0,extent(n)).hi,
            "previous_extent": None if n is None or n==2 else s._out(0,extent(n-1)).hi,
            "search_cap": limit, "sample_sd_probability_established": False}


def perfect_verification_n(alpha, limit=LIMIT):
    """Existing accuracy thresholds at perfect block accuracy; family four.

    Lower Hoeffding bound must be strictly > .80. Alpha here is an unadopted
    prospective allocation, or the existing .05 if passed explicitly.
    """
    alpha=m.rational(alpha)
    if not 0<alpha<1:
        raise ValueError("invalid verification alpha")
    x=_log_upper(8/alpha)
    return _search(lambda n: x/(2*n)<(1-Q(.80))**2, limit)


def all_block_probability(block_success, count):
    """Conditional joint success probability for iid verification blocks.

    block_success concerns ALL stipulated within-block requirements. No
    independence of prompts, banks, or cells and no inference from SD alone.
    """
    p=m.rational(block_success)
    if not 0<=p<=1 or type(count) is not int or count<1:
        raise ValueError("invalid all-block scenario")
    # Numerical display, not a probability-confidence calculation.
    # Avoid unbounded rational exponent storage for large planned cohorts.
    return float(p**count) if count<=10000 else float(p)**count


def sigmoid_rate_cap(unit_logit_cap, absent_upper, span_lower, floor, dt):
    """Exact upper bound on absolute unit-dose bank log displacement.

    Compare the lower endpoint bank to a common increase of every logit by
    d*u; the latter dominates the other bank even for mixed-sign steps.
    Along this monotone comparison the normalized lower floor holds.
    Jensen gives r' <= d*u*r*(1-r), and r*(1-r)/(r-a) decreases in r>a.
    At r=a+l, l=D*L, maximize (a+l)*(1-a-l) over 0<=a<=a_max.
    Clamp its maximizing probability 1/2 to that interval, rather than
    assuming the right endpoint is the maximum for every possible ruler.
    All calculations are exact rationals; no numerical backend is certified.
    """
    d,aa,D,L,delta=map(m.rational,(unit_logit_cap,absent_upper,span_lower,floor,dt))
    if d<0 or not 0<=aa<1 or not Q(1,4)<=D<=1 or aa+D>1 or not 0<L<1 or delta<=0:
        raise ValueError("invalid bank displacement premises")
    ell=D*L
    pstar=max(ell,min(Q(1,2),aa+ell))
    return d*pstar*(1-pstar)/(delta*ell)


def force_support(doses, histories, absent_upper, span_lower, *,
                  unit_logit_cap, floor, dt):
    """Conditional same-estimand support using the reviewed continuous-dose floor.

    The prepared population and numerical implementation must independently
    certify every premise. Not the operational range in the existing gate.
    """
    ds=u.dose_inventory(doses)
    if type(histories) is not int or histories<2:
        raise ValueError("complete history count required")
    aa,D,d,L,delta=map(m.rational,(absent_upper,span_lower,unit_logit_cap,floor,dt))
    if d<0 or not 0<L<1 or delta<=0 or not 0<=aa<1 or not Q(1,4)<=D<=1 or aa+D>1:
        raise ValueError("invalid force support")
    seg=u.segment_floor(D*L,d,ds)
    if seg<=0:
        raise ValueError("continuous-dose floor not certified even conditionally")
    B=_log_upper(1/L)/delta
    sigmoid=sigmoid_rate_cap(d,aa,D,L,delta)
    legacy_unit=min(B,a.log_rate_cap(d,aa,D,L,delta))
    def rate(v):
        return min(B,a.log_rate_cap(d*v,aa,D,L,delta),v*sigmoid)
    B1=rate(Q(1))
    def residual(v):
        return min(rate(v)+v*B1,precision.curvature_radius(d,v,seg,delta)
                   +v*Q(histories-1,histories)*2*B1, (1+v)*B)
    return {"unit":s._out(0,B1).hi,"history":s._out(0,2*B1).hi,
            "residual":{float(v):s._out(0,residual(v)).hi for v in ds if v>0},
            "dose_rate":{float(v):s._out(0,rate(v)).hi for v in ds if v>0},
            "segment_floor":str(seg),
            "legacy_unit":s._out(0,legacy_unit).hi,
            "sigmoid_unit_cap_exact":str(sigmoid),
            "sigmoid_unit_cap":s._out(0,sigmoid).hi}


def force_requirement(prefix, family, support, kappa, sd, slack,
                      direct_sd, direct_upper, alpha, limit=LIMIT):
    """Arithmetic sufficiency at stipulated endpoint moments and uniform ranges.

    Same mean residual, equivalence, direct-C margins and fixed family as
    6.7k. Allows comparison of prospective alpha splits; adopts neither
    the split nor the conditional replacement ranges.
    """
    kappa,sd,slack,direct_sd,direct_upper,alpha=map(
        m.rational,(kappa,sd,slack,direct_sd,direct_upper,alpha))
    if (kappa<=0 or min(sd,slack,direct_sd,direct_upper)<0 or not 0<alpha<1
        or type(family) is not int or family<1):
        raise ValueError("invalid force precision assumptions")
    if (("sigmoid_unit_cap_exact" in support and kappa>Q(support["sigmoid_unit_cap_exact"]))
        or any(kappa*Q(v)>Q(support["dose_rate"][v]) for v in prefix if v>0)):
        return {"n_arithmetic":None,"reason":"stipulated proportional mean exceeds conditional support"}
    x=_log_upper(4*family/alpha)
    def radius(n,width,stdev):
        return r._sqrt_upper(2*stdev*stdev*x/n)+7*Q(width)*x/(3*(n-1))
    def margins(n):
        k=kappa-slack-radius(n,2*Q(support["unit"]),sd)
        eq=Q(.1)*max(0,k)
        out={"positive_conversion":k,
             "history_equivalence":eq-slack-radius(n,2*Q(support["history"]),sd),
             "direct_C":MARGIN-direct_upper-radius(n,1,direct_sd)}
        for v in prefix:
            if v>0:
                out[f"residual_{v}"]=min(MARGIN,eq*Q(v))-slack-radius(
                    n,2*Q(support["residual"][v]),sd)
        return out
    def good(n):
        mm=margins(n)
        return mm["positive_conversion"]>0 and min(mm.values())>=0
    n=_search(good,limit)
    def limiting(n):
        key,value=min(margins(n).items(),key=lambda kv:kv[1])
        return [key,float(value)]
    return {"n_arithmetic":n,"family":family,"alpha":float(alpha),
            "limiting_margin":limiting(n if n is not None else limit),
            "previous_limiting_margin":limiting(n-1) if n is not None and n>2 else None,
            "search_cap":limit}


def original_work(fit, verify, selection, force_verify):
    """Existing original decoder schedule only; no timing or resource estimate.

    Count complete grids (not just promising prefixes), unique anchor
    preparation coordinates, and all full-vocabulary archive scalar slots.
    """
    counts=(fit,verify,selection,force_verify)
    if any(type(n) is not int or n<0 for n in counts):
        raise ValueError("invalid illustrative cohort count")
    cells=r.CELLS
    coords=len({tuple(cell[1:]) for cell in cells})
    anchor={"gradient_evaluations_per_block":t.SCAFFOLD_UPDATES+100*coords,
            "archived_logit_scalars_per_block":(len(cells)*8+
                len(t.p.shortcut_contract("instrument")))*len(t.p.vocabulary())}
    work=s.work_inventory()
    per_block=(anchor,anchor,work["selection"],work["verification"])
    return {stage:{"blocks":n,**{key.removesuffix("_per_block"):value*n
             for key,value in ops.items() if key!="branches_per_block"}}
            for stage,n,ops in zip(t.STAGES,counts,per_block)}
