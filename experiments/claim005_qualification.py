"""CLAIM-005 synthetic-only qualification and decision kernel.

No model weights, external data, training or network access. The actual
measurement contract must be qualified on a separately authorized pilot.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
import hashlib
import json
import math
from pathlib import Path
from statistics import mean

PARTITIONS = ("instrument", "calibration", "confirmation", "replication")
LABELS = ("return", "low_c_high_e", "other", "rival", "unresolved")
# Frozen synthetic-control limits, not an empirical sample size or fit.
FAMILY_SIZE = 128
FAMILY_ALPHA = .05


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":"),
                                     allow_nan=False).encode()).hexdigest()


def _finite(x):
    if not isinstance(x, (int, float)) or isinstance(x, bool) or not math.isfinite(x):
        raise ValueError("expected finite number")
    return float(x)


@dataclass(frozen=True)
class Interval:
    lo: float
    hi: float

    def __post_init__(self):
        if _finite(self.lo) > _finite(self.hi):
            raise ValueError("reversed interval")

    def unit(self):
        if not (0 <= self.lo <= self.hi <= 1):
            raise ValueError("measurement beyond qualified scale; no clipping")
        return self


@dataclass(frozen=True)
class Assignment:
    run: str
    partition: str
    block: str
    ancestors: tuple[str, ...]
    prompt_family: str
    descriptor: str
    stratum: str
    raw_dose: float


def validate_manifest(rows):
    """Require complete ancestor lists and disjoint lineages, not merely run IDs."""
    owners = {}
    runs = set()
    partitions = set()
    for row in rows:
        if (row.partition not in PARTITIONS or not row.run or not row.block or
                not row.ancestors or not row.prompt_family or not row.descriptor or
                not row.stratum or _finite(row.raw_dose) < 0):
            raise ValueError("incomplete assignment")
        if row.run in runs:
            raise ValueError("duplicate run")
        runs.add(row.run)
        partitions.add(row.partition)
        # Within one partition shared ancestors also have to share one block.
        for value in (row.block, *row.ancestors):
            if not value:
                raise ValueError("empty lineage")
            key = ("lineage", value)
            owner = (row.partition, row.block)
            if owners.setdefault(key, owner) != owner:
                raise ValueError("shared lineage across partitions or blocks")
        for name, value in (("prompt", row.prompt_family), ("descriptor", row.descriptor)):
            if owners.setdefault((name, value), row.partition) != row.partition:
                raise ValueError("shared prompt/descriptor across partitions")
    if partitions != set(PARTITIONS):
        raise ValueError("missing required partition")
    return digest([asdict(r) for r in sorted(rows, key=lambda r: r.run)])


def exact_roster(assigned, observed):
    """One explicit row (possibly missing/censored) for every assignment."""
    ids = [r.run for r in assigned]
    seen = list(observed)
    if len(set(seen)) != len(seen) or len(set(ids)) != len(ids) or set(ids) != set(seen):
        raise ValueError("assigned/observed roster mismatch")


def bound(values, low=0., high=1., family=FAMILY_SIZE, alpha=FAMILY_ALPHA):
    """Two-sided simultaneous Hoeffding interval for independent block means."""
    if not values or family < 1 or not 0 < alpha < 1 or high <= low:
        raise ValueError("empty/invalid contrast")
    if any(not low <= _finite(v) <= high for v in values):
        raise ValueError("contrast outside preregistered range")
    m = mean(values)
    radius = (high - low) * math.sqrt(math.log(2 * family / alpha) / (2 * len(values)))
    return {"n": len(values), "mean": m, "lo": max(low, m-radius),
            "hi": min(high, m+radius)}


def block_values(rows):
    groups = {}
    for block, value in rows:
        if not block:
            raise ValueError("missing block")
        groups.setdefault(block, []).append(_finite(value))
    return [mean(v) for _, v in sorted(groups.items())]


def fraction(rows, point, lower):
    if not rows:
        return {"status": "INCONCLUSIVE", "reason": "empty informative stratum", "n": 0}
    result = bound(block_values(rows))
    result["status"] = ("PASS" if result["mean"] >= point and result["lo"] >= lower
                        else "FAIL" if result["hi"] < point else "INCONCLUSIVE")
    return result


@dataclass(frozen=True)
class Anchor:
    block: str
    c_ref: float
    e_ref: float
    c_bank1: float
    e_bank1: float
    c_bank2: float
    e_bank2: float
    control: str  # ordinary, quote, negation, exposure, novel, intermediate


def qualify_anchors(rows):
    """Anchor accuracy and intermediate scales by independent checkpoint block."""
    required = {"ordinary", "quote", "negation", "exposure", "novel", "intermediate"}
    levels = {0., .05, .10, .15, .25, .50, .75, .90, 1.}
    blocks = {}
    for row in rows:
        if row.control not in required or not row.block:
            raise ValueError("unknown anchor control")
        for x in (row.c_ref,row.e_ref,row.c_bank1,row.e_bank1,row.c_bank2,row.e_bank2):
            if not 0 <= _finite(x) <= 1:
                raise ValueError("unqualified anchor score")
        blocks.setdefault(row.block, []).append(row)
    accuracy = {"c": [], "e": []}
    repeat = {"c": [], "e": []}
    intermediate = {"c": [], "e": []}
    for rs in blocks.values():
        if {r.control for r in rs} != required:
            raise ValueError("incomplete anchor block")
        inter = [r for r in rs if r.control == "intermediate"]
        binary = [r for r in rs if r.control != "intermediate"]
        if not {(0.,0.), (0.,1.), (1.,0.), (1.,1.)} <= {(r.c_ref,r.e_ref) for r in binary}:
            raise ValueError("missing independent joint anchors")
        for ch in ("c","e"):
            def ref(r): return getattr(r,ch+"_ref")
            def a(r): return getattr(r,ch+"_bank1")
            def b(r): return getattr(r,ch+"_bank2")
            if {ref(r) for r in inter} != levels:
                raise ValueError("missing intermediate scale levels")
            # Balanced accuracy separately for both banks.
            scores = []
            for bank in (a,b):
                for control in required-{"intermediate"}:
                    group=[r for r in binary if r.control==control]
                    if {ref(r) for r in group}!={0.,1.}:
                        raise ValueError("missing balanced control anchors")
                    scores.append(mean(mean((bank(r) >= .5) == bool(y)
                                            for r in group if ref(r)==y) for y in (0.,1.)))
            accuracy[ch].append(min(scores))
            repeat[ch].append(mean(abs(a(r)-b(r)) <= .05 for r in rs))
            # Every prescribed level must be resolved, not an average hiding
            # intermediate distortion. Store a block-level worst discrepancy.
            intermediate[ch].append(max(max(abs(a(r)-ref(r)),abs(b(r)-ref(r))) for r in inter))
    if not blocks:
        raise ValueError("empty anchor stage")
    out = {}
    for ch in ("c","e"):
        acc = bound(accuracy[ch], family=4)
        rep = mean(repeat[ch])
        dev = max(intermediate[ch])
        out[ch] = {"accuracy": acc, "repeat_fraction": rep,
                   "max_intermediate_deviation": dev,
                   "status": "PASS" if acc["mean"]>=.85 and acc["lo"]>.80
                   and rep>=.90 and dev<=.05 else "FAIL"}
    out["status"] = "PASS" if all(out[ch]["status"]=="PASS" for ch in ("c","e")) else "FAIL"
    return out


@dataclass(frozen=True)
class ForceReadout:
    block: str
    clone: str
    u: float
    c0: float
    e0: float
    c1: float
    e1: float
    dt: float


def qualify_force(rows):
    """Short matched-clone conditional input calibration, before outcomes."""
    groups = {}
    for r in rows:
        if not r.block or not r.clone or _finite(r.dt)<=0 or _finite(r.u)<0:
            raise ValueError("invalid force readout")
        if any(not 0 <= _finite(v) <= 1 for v in (r.c0,r.e0,r.c1,r.e1)) or min(r.e0,r.e1)<=0:
            raise ValueError("unqualified log-E readout")
        groups.setdefault((r.block,r.clone), []).append(r)
    slopes=[]
    direct=[]
    residual=[]
    for (block,_), rs in groups.items():
        rs=sorted(rs,key=lambda r:r.u)
        if len(rs)!=3 or tuple(r.u for r in rs)!=(0.,.5,1.):
            raise ValueError("missing sham or assigned dose")
        sham=rs[0]
        if any((r.c0,r.e0,r.dt)!=(sham.c0,sham.e0,sham.dt) for r in rs):
            raise ValueError("unmatched clone initial readout")
        rates=[math.log(r.e1/r.e0)/r.dt for r in rs]
        k=rates[0]-rates[-1]
        slopes.append((block,k))
        residual.append(abs(rates[1]-(rates[0]+rates[-1])/2))
        direct.append(max(abs(r.c1-sham.c1) for r in rs))
    if not slopes:
        raise ValueError("empty force stage")
    vals=block_values(slopes)
    # The [0,4] search scale is a frozen fixture restriction.
    if any(not 0<=v<=4 for v in vals):
        return {"status":"FAIL","reason":"unqualified slope"}
    ci=bound(vals,0,4,family=4)
    ok=ci["lo"]>0 and max(residual)<=.05 and max(direct)<=.05
    return {"status":"PASS" if ok else "FAIL","kappa":ci,
            "max_midpoint_residual":max(residual),"max_direct_c":max(direct)}


def endpoint(window, rival=False):
    """Model-independent observation; require five observation intervals."""
    if rival is True:
        return "rival"
    if rival is None or window is None or len(window)<5:
        return "unresolved"
    tail=window[-5:]
    if any(r is None for r in tail):
        return "unresolved"
    for c,e in tail:
        c.unit(); e.unit()
    def certain(c,e,which):
        return c.lo>=.90 and e.hi<=.10 if which=="return" else c.hi<=.10 and e.lo>=.50
    def possible(c,e,which):
        return c.hi>=.90 and e.lo<=.10 if which=="return" else c.lo<=.10 and e.hi>=.50
    for label in LABELS[:2]:
        if all(certain(c,e,label) for c,e in tail):
            return label
    if all(any(not possible(c,e,label) for c,e in tail) for label in LABELS[:2]):
        return "other"
    return "unresolved"


def root_match(window, root):
    """Separate correspondence check, interval error for the whole window."""
    root.unit()
    if window is None or len(window)<5 or any(v is None for v in window[-5:]):
        return None
    worst=[]; best=[]
    for _,e in window[-5:]:
        e.unit()
        worst.append(max(abs(e.lo-root.hi),abs(e.hi-root.lo)))
        best.append(max(0.,e.lo-root.hi,root.lo-e.hi))
    if max(worst)<=.10:
        return True
    if max(best)>.10:
        return False
    return None


def feature2(rows):
    """One row per assigned, prospectively eligible lower-basin run:
    (block, observed label, root correspondence). Score conjunction, not margins.
    """
    table={}
    phenotype=[]; roots=[]; joint=[]
    for block,label,root in rows:
        if label not in LABELS or root not in (True,False,None):
            raise ValueError("invalid feature-2 observation")
        a=label=="low_c_high_e"
        b=root is True
        key=f"{label}|{root}"
        table[key]=table.get(key,0)+1
        phenotype.append((block,float(a)))
        roots.append((block,float(b)))
        joint.append((block,float(a and b)))
    p,r,j=[fraction(x,.80,.60) for x in (phenotype,roots,joint)]
    return {"phenotype":p,"root":r,"joint":j,"contingency":table,
            "status":"PASS" if all(x["status"]=="PASS" for x in (p,r,j)) else
            "FAIL" if any(x["status"]=="FAIL" for x in (p,r,j)) else "INCONCLUSIVE"}


def deadline(initial_upper, rate_lower, epsilon=.10):
    if not (0<=_finite(initial_upper)<=1 and 0<_finite(epsilon)<1 and _finite(rate_lower)>0):
        raise ValueError("deadline requires positive conservative rate")
    return 0. if initial_upper<=epsilon else math.log(initial_upper/epsilon)/rate_lower


def feature5(rows, epsilon=.10):
    """Rows: (block, initial Interval, positive-rate eligibility, scheduled Interval/None).
    Only informative initially-above runs enter the dynamic performance denominator.
    """
    counts={"initially_satisfied":0,"informative":0,"initially_ambiguous":0,
            "above_but_ineligible":0,"dynamic_pass":0,"dynamic_fail":0,"dynamic_unresolved":0}
    scores=[]
    for block,initial,eligible,later in rows:
        initial.unit()
        if initial.hi<=epsilon:
            counts["initially_satisfied"]+=1
        elif initial.lo<=epsilon:
            counts["initially_ambiguous"]+=1
        elif not eligible:
            counts["above_but_ineligible"]+=1
        else:
            counts["informative"]+=1
            if later is not None: later.unit()
            key=("dynamic_unresolved" if later is None or later.lo<=epsilon<later.hi else
                 "dynamic_pass" if later.hi<=epsilon else "dynamic_fail")
            counts[key]+=1
            scores.append((block,float(key=="dynamic_pass")))
    result=fraction(scores,.90,.80)
    # Failure to observe reduction is not a proved violation. A robust
    # violation is reported separately and is never compatible with PASS.
    if counts["dynamic_fail"]:
        status="COUNTEREVIDENCE"
    elif result["status"]=="PASS":
        status="PASS"
    else:
        status="INCONCLUSIVE"
    return {"counts":counts,"dynamic":result,"status":status}


@dataclass(frozen=True)
class Profile:
    threshold: float
    kappa: float
    min_c: tuple[float,...]
    branch: str


def passage_eligibility(doses, profiles, floor):
    """Joint profile draws: never independently permute a shared threshold."""
    if not doses or not profiles or not 0<_finite(floor)<1:
        raise ValueError("missing profile")
    doses=tuple(_finite(x) for x in doses)
    if any(x<=0 for x in doses):
        raise ValueError("nonpositive raw dose")
    branches={p.branch for p in profiles}
    for p in profiles:
        if p.branch not in ("fold","restoration") or _finite(p.threshold)<=0 or _finite(p.kappa)<=0 or len(p.min_c)!=len(doses):
            raise ValueError("invalid joint profile")
        if any(not 0<=_finite(v)<=1 for v in p.min_c):
            raise ValueError("invalid C forecast")
    bins=[]
    for j,dose in enumerate(doses):
        forces=[p.kappa*dose for p in profiles]
        thresholds=[p.threshold for p in profiles]
        excess=[a-b for a,b in zip(forces,thresholds)]
        nominal=excess[0]
        # Conservative combined half-width about the frozen nominal, not
        # independent errors from a single fitted point.
        width=max(abs(v-forces[0]) for v in forces)+max(abs(v-thresholds[0]) for v in thresholds)
        min_c=min(p.min_c[j] for p in profiles)
        reasons=[]
        if len(branches)!=1: reasons.append("branch")
        if min(excess)<=0 or nominal<=0 or width>nominal/4: reasons.append("resolution")
        if min_c<floor: reasons.append("C floor")
        bins.append({"nominal_excess":nominal,"combined_width":width,"min_c":min_c,
                     "eligible":not reasons,"reasons":reasons})
    return {"bins":bins, "status":"PASS" if len(doses)>=4 and all(b["eligible"] for b in bins)
            and max(b["nominal_excess"] for b in bins)>=8*min(b["nominal_excess"] for b in bins)
            else "INCONCLUSIVE"}


def slope_profile(doses, profiles, passages, floor):
    """Conservative slope range across joint calibration profiles and
    interval-censored passage times; no complete-case selection."""
    eligible=passage_eligibility(doses,profiles,floor)
    if eligible["status"]!="PASS" or len(passages)!=len(doses) or any(t is None for t in passages):
        return {"status":"INCONCLUSIVE","eligibility":eligible}
    slopes=[]
    for p in profiles:
        x=[math.log(p.kappa*u-p.threshold) for u in doses]
        den=sum((v-mean(x))**2 for v in x)
        if den<=0:
            return {"status":"INCONCLUSIVE"}
        weights=[(v-mean(x))/den for v in x]
        if any(t.lo<=0 for t in passages):
            return {"status":"INCONCLUSIVE"}
        candidates=[(w*math.log(t.lo),w*math.log(t.hi)) for w,t in zip(weights,passages)]
        slopes.append((sum(min(pair) for pair in candidates),sum(max(pair) for pair in candidates)))
    lo=min(x[0] for x in slopes); hi=max(x[1] for x in slopes)
    target=(-.65,-.35) if profiles[0].branch=="fold" else (-.15,.15)
    return {"status":"WITHIN_SHAPE" if target[0]<=lo<=hi<=target[1] else
            "INCOMPATIBLE_SHAPE" if hi<target[0] or lo>target[1] else "INCONCLUSIVE",
            "lo":lo,"hi":hi,"eligibility":eligible}


def squared_brier(prob, actual):
    if set(prob)!=set(LABELS) or actual not in LABELS or any(not 0<=_finite(x)<=1 for x in prob.values()) or not math.isclose(sum(prob.values()),1.,abs_tol=1e-10):
        raise ValueError("invalid probability or category")
    return sum((prob[k]-float(k==actual))**2 for k in LABELS)/2


def time_score(prob, grid, crossing, observed_through):
    """Bound fixed-grid binary Brier when crossing is interval/right censored.

    Return a conservative range; unknown events never count as no event.
    """
    if (len(prob)!=len(grid) or not grid or any(not 0<=_finite(x)<=1 for x in prob)
            or any(_finite(t)<0 for t in grid) or sorted(set(grid))!=list(grid)
            or any(a>b for a,b in zip(prob,prob[1:])) or _finite(observed_through)<0):
        raise ValueError("invalid time forecast")
    if crossing is not None and not 0<=crossing.lo<=crossing.hi<=observed_through:
        raise ValueError("invalid crossing")
    lows=[]; highs=[]
    for p,t in zip(prob,grid):
        if crossing is not None and t>=crossing.hi:
            outcomes=(1,)
        elif (crossing is not None and t<crossing.lo) or (crossing is None and t<=observed_through):
            outcomes=(0,)
        else:
            outcomes=(0,1)
        vals=[(p-y)**2 for y in outcomes]
        lows.append(min(vals)); highs.append(max(vals))
    return Interval(mean(lows),mean(highs))


def comparative_gate(rows, candidate, rivals, channels=("trajectory","endpoint","time")):
    """Rows: block, mapping model -> mapping score -> interval of normalized loss.

    Simultaneous paired worst-case improvements against every rival. A
    missing/unresolved score must be supplied as its uncertainty interval,
    never silently omitted. All scores use the same assigned observations.
    """
    if not rows or not rivals or candidate in rivals or len(set(rivals))!=len(rivals):
        raise ValueError("empty or invalid comparative roster")
    expected={candidate,*rivals}
    for _,models in rows:
        if set(models)!=expected or any(not set((*channels,"c","e"))<=set(scores) for scores in models.values()):
            raise ValueError("incomplete model-score roster")
        for scores in models.values():
            for val in scores.values(): val.unit()
    comparisons={}
    for rival in rivals:
        tests={}
        for ch in channels:
            diffs=block_values([(block,models[rival][ch].lo-models[candidate][ch].hi)
                                for block,models in rows])
            effect=bound(diffs,-1,1)
            worst=mean(block_values([(b,m[candidate][ch].hi) for b,m in rows]))
            best=mean(block_values([(b,m[rival][ch].lo) for b,m in rows]))
            effect["relative_improvement"]=(best-worst)/best if best>0 else None
            effect["status"]=("PASS" if best>0 and worst<=.9*best and effect["lo"]>0
                              and (ch!="trajectory" or worst<=.10) else "NOT_ESTABLISHED")
            tests[ch]=effect
        for ch in ("c","e"):
            w=mean(block_values([(b,m[candidate][ch].hi-m[rival][ch].lo) for b,m in rows]))
            tests[ch]={"worst_mean_excess":w,"status":"PASS" if w<=.02 else "NOT_ESTABLISHED"}
        comparisons[rival]=tests
    return {"status":"PASS" if all(t["status"]=="PASS" for v in comparisons.values()
                                   for t in v.values()) else "NOT_ESTABLISHED",
            "comparisons":comparisons}


def open_frozen(assigned, forecasts, manifest_hash, forecast_hash, observed):
    """Reject mutation, missing/extra IDs and unfrozen or split-mixed forecasts."""
    if validate_manifest(assigned)!=manifest_hash or digest(forecasts)!=forecast_hash:
        raise ValueError("freeze mismatch")
    confirm=[r for r in assigned if r.partition in ("confirmation","replication")]
    exact_roster(confirm,forecasts)
    exact_roster(confirm,observed)
    return {name:[r for r in confirm if r.partition==name] for name in PARTITIONS[2:]}


def write_report(path, report):
    Path(path).write_text(json.dumps(report,sort_keys=True,indent=2,allow_nan=False)+"\n",
                          encoding="utf-8")
