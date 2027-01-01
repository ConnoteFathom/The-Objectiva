"""Step 6.7t: conditional all-tick analysis; never a trajectory runner.

Only arithmetic on supplied certified initial/first-sham intervals, geometry
and a proposed schedule. No heads, trainer, archive reader, new readouts,
registration or authorization. Failure of sufficiency is not impossibility.
"""
from fractions import Fraction as Q
from math import isqrt
from functools import lru_cache

from experiments.claim005_actuator import _q, _log, target_probability, transfer_relative_bound
from experiments.claim005_actuator_feasibility import (
    _out, probability_interval as _probability_interval, hull_budget,
    ruler_excess_bound, STEP_ERROR,
)

EXECUTION_AUTHORIZED = False
RAW_PAD = Q(1, 10**12)
FLOOR = Q(1, 20)
CANDIDATE_RHO = Q(1, 100)  # outcome-informed proposal, never adopted here
probability_interval = lru_cache(maxsize=16384)(_probability_interval)


def _iv(x):
    lo, hi = map(_q, x)
    if lo > hi:
        raise ValueError("reversed interval")
    return lo, hi


def _unit(x):
    lo, hi = _iv(x)
    if not 0 <= lo <= hi <= 1:
        raise ValueError("outside probability domain")
    return lo, hi


@lru_cache(maxsize=16384)
def logit_box(p):
    lo, hi = _unit(p)
    if not 0 < lo <= hi < 1:
        raise ValueError("interior probability enclosure required")
    return _out(_log(lo/(1-lo))[0], _log(hi/(1-hi))[1])


@lru_cache(maxsize=16384)
def sigmoid_box(g):
    lo, hi = _iv(g)
    return probability_interval(lo)[0], probability_interval(hi)[1]


def _ruler(box):
    a, b = map(_unit, box)
    if b[0]-a[1] < Q(1, 4):
        raise ValueError("uncertified ruler span")
    return a, b


def _ready(p, box, floor):
    a, b = _ruler(box)
    return p[0] >= (1-floor)*a[1]+floor*b[1] and p[1] <= b[0]


@lru_cache(maxsize=16384)
def _target_gap(g, anchor, exposure):
    """Scalar T_exposure; T_v^t=T_tv, not a trained-head trajectory."""
    p = probability_interval(g)
    if not anchor < p[0]:
        raise ValueError("prefix above anchor not established")
    qlo = target_probability(p[0], anchor, exposure)[0]
    qhi = target_probability(p[1], anchor, exposure)[1]
    return logit_box(_out(qlo, qhi))


def score_padding(classes, width, operations):
    """Extra log-odds shift for computed hull versus exact-real state.

    Each operation nonexpansive with local component error <= STEP_ERROR.
    Each logit error <= 2 ROOT N STEP_ERROR. Readout encloses represented
    state with one further such shift. Relative group odds: factor 4.
    """
    if any(type(v) is not int or v <= 0 for v in (classes, width, operations)):
        raise ValueError("invalid lineage count")
    root = isqrt(classes*width)
    root += root*root < classes*width
    return 8*root*operations*STEP_ERROR


def _padded(g, pad):
    lo, hi = sigmoid_box((g[0]-pad, g[1]+pad))
    # Probability-support intersection, never clipping an observation.
    return max(Q(0), lo-RAW_PAD), min(Q(1), hi+RAW_PAD)


def prefix_initial_gap(probe_probabilities, mismatch):
    m = _q(mismatch)
    if m < 0:
        raise ValueError("invalid mismatch")
    boxes = [logit_box(p) for p in probe_probabilities]
    if not boxes:
        raise ValueError("empty probe roster")
    return _iv((max(x[0]-m for x in boxes), min(x[1]+m for x in boxes)))


def local_precision_domain(p, anchor, exposure):
    """Sufficient local precision buffer for Step 6.7s; see proof in guide."""
    lo, hi = _unit(p)
    a, v = map(_q, (anchor, exposure))
    if not 0 <= a or not a+Q(1,1<<64) < lo or not 0 <= v <= 2:
        return False
    qlo = target_probability(lo, a, v)[0]
    qhi = target_probability(hi, a, v)[1]
    return min(lo,qlo) >= Q(1,500) and max(hi,qhi) <= Q(499,500)


def tick_envelope(prefix_gap, initial, *, anchor, ruler, ordinary_rate,
                  ordinary_gram_prefix, ordinary_gram_probe, actuator_gram,
                  rho, dose, tick, score_pad, channel):
    """Sufficient envelope for one assigned probe/channel/tick.

    Ordinary Gram values are absolute. c>=0; C/E pairs disjoint, ordinary
    target outside both. Call for EVERY previous tick to prove the domain
    inductively. Score pad must include the complete operation lineage.
    """
    gl, gh = _iv(prefix_gap)
    a0, lr, oy, oz, c, rho, u, pad = map(_q, (
        anchor, ordinary_rate, ordinary_gram_prefix, ordinary_gram_probe,
        actuator_gram, rho, dose, score_pad))
    if (not 0 <= a0 < 1 or not 0 < lr <= Q(1,8)
            or min(oy,oz,c,rho,u,pad)<0 or pad>Q(1,100) or rho==0
            or type(tick) is not int or not 0<=tick<=10
            or channel not in ("C","E") or rho*u*tick>2 or rho*u>2):
        raise ValueError("unsupported screen domain")
    v=rho*u; O_y=tick*lr*oy; O_z=tick*lr*oz
    if tick and v:
        before=_target_gap(gl,a0,(tick-1)*v)[0]-O_y-pad
        before_hi=_target_gap(gh,a0,(tick-1)*v)[1]+O_y+pad
        actuator_domain=(before>=-32 and before_hi<=32 and
                         local_precision_domain(sigmoid_box((before,before_hi)),a0,v))
        # T_v nonexpansive, cumulative ordinary gap drift <= O_y.
        # Total prefix withdrawal = initial gap + ordinary signed drift
        # - final gap. delta_t(g)=g-T_tv(g) is nondecreasing.
        lower=max(Q(0),gl-_target_gap(gl,a0,tick*v)[1]-2*O_y)
        upper=max(Q(0),gh-_target_gap(gh,a0,tick*v)[0]+2*O_y)
    else:  # zero command is identity, no call to actuator required
        actuator_domain=True; lower=upper=Q(0)
    zlo,zhi=logit_box(initial["pair"])
    shift_lo,shift_hi=c*lower,c*upper
    pair=_padded((zlo-O_z-(shift_hi if channel=="E" else 0),
                  zhi+O_z-(shift_lo if channel=="E" else 0)),pad)
    # For either own pair, only ONE side of mass odds can move by b/2
    # from the actuator. Rival subset uses the worst difference b.
    M=_unit(initial["pair_mass"])[0]; R=_unit(initial["rival_mass"])[1]
    mass_gap=2*O_z+shift_hi/2+pad
    rival_gap=2*O_z+shift_hi+pad
    mass=(Q(0) if M==0 else Q(1) if M==1 else
          sigmoid_box((logit_box((M,M))[0]-mass_gap,)*2)[0])
    rival=(Q(0) if R==0 else Q(1) if R==1 else
           sigmoid_box((logit_box((R,R))[1]+rival_gap,)*2)[1])
    mass=max(Q(0),mass-RAW_PAD); rival=min(Q(1),rival+RAW_PAD)
    floor_ok=_ready(pair,ruler,FLOOR if channel=="E" else Q(0))
    return {"pair":pair,"pair_mass_lower":mass,"rival_mass_upper":rival,
            "actuator_domain":actuator_domain,"floor_unit":floor_ok,
            "mass":mass>=Q(1,2) and rival<Q(1,2),
            "sufficient":actuator_domain and floor_ok and mass,
            "shift_upper":upper}


def first_update_budget(histories, doses, sham, *, ruler, mismatch, rho,
                        dt, gram_ratios, score_pad):
    """All-history first-update E support from already measured sham hulls.

    True bank gap midpoint and midpoint Gram are analytical centers, not
    post-command evaluations. The anchor midpoint is fixed independently.
    """
    hs=tuple(histories); ds=tuple(map(_q,doses)); a,b=_ruler(ruler)
    m,rho,dt,pad=map(_q,(mismatch,rho,dt,score_pad)); cs=tuple(map(_q,gram_ratios))
    if (len(cs)!=3 or min(cs)<=0 or set(sham)!=set(hs)
            or any(len(sham[h])!=3 for h in hs) or rho<=0 or dt<=0
            or not 0<=pad<=Q(1,100) or m<0 or not ds or ds[0]!=0 or Q(1) not in ds):
        raise ValueError("invalid first-update roster")
    eps={}; radii={}; global_floor=Q(1)
    for h in hs:
        boxes=[logit_box(p) for p in sham[h]]
        g0=prefix_initial_gap(sham[h],m)
        pmax=probability_interval(g0[1])[1]
        d=rho*max(ds)/(1-pmax)
        zlo=min(x[0] for x in boxes); zhi=max(x[1] for x in boxes)
        pmin=sigmoid_box((min(g0[0]-d,zlo-max(cs)*d)-pad,)*2)[0]-RAW_PAD
        l=pmin-a[1]
        if l<=0:
            return {"sufficient":False,"reason":"positive_raw_floor_unestablished"}
        global_floor=min(global_floor,l)
        certs=[transfer_relative_bound(gram_ratio=c,gap_mismatch=m,shift_cap=d,
                   anchor_mismatch=(a[1]-a[0])/2,anchor_cap=a[1],floor=l)
               for c in (min(cs),max(cs),(min(cs)+max(cs))/2)]
        if any(e is None for e in certs):
            return {"sufficient":False,"reason":"transfer_unestablished"}
        eps[h]=max(certs)
        f=(1-pmin)*(1+a[1]/l)
        for u in ds:
            du=rho*u/(1-pmax)
            radii[h,u]=f*((zhi-zlo)/2+(max(cs)-min(cs))*du/2+pad)+RAW_PAD/l
    extra=ruler_excess_bound(raw_floor=global_floor,anchor_width=a[1]-a[0],
                            coefficient_l1=max(Q(4),2+2*max(ds)),dt=dt)
    r=hull_budget(hs,ds,rho/dt,eps,radii,dt=dt,scorer_excess=extra)
    return {**r,"max_transfer_error":max(eps.values()),"raw_floor":global_floor,
            "scorer_excess":extra}


def direct_c_budget(sham, *, ruler, score_pad):
    """Exact C gap equality does NOT imply zero scored direct-C bound."""
    a,b=_ruler(ruler);pad=_q(score_pad)
    if not 0<=pad<=Q(1,100) or len(sham)!=3:
        raise ValueError("invalid direct-C roster or pad")
    bounds=[_padded(logit_box(p),pad) for p in sham]
    l=min(p[0] for p in bounds);u=max(p[1] for p in bounds)
    return {"upper":(u-l)/(b[0]-a[1])+RAW_PAD,
            "domain":_ready((l,u),ruler,Q(0))}


HISTORIES=("conflict","near_asis","near_gone")
ROLES=("probe_fit","bank1","bank2","reference")
CHANNELS=("C","E")
RATES=tuple(map(Q,(.001,.003,.01,.03,.1)))
DOSES=tuple(map(Q,(0.,.3,.5,.8,1.,1.4,2.,4.,8.,16.)))
CAPS=tuple(map(Q,(1.4,4.,16.)))
DT=Q(.01)


def screen(initial, first_sham, geometry, *, rulers, prefix_ordinary_gram, mismatch):
    """Complete analytical inventory; caller must authenticate premises.

    Geometry[(role,channel)] = (abs ordinary Gram, actuator Gram ratio).
    No input contains an actuator outcome. All 15 rate/prefix rows retained.
    """
    expected={(h,r,ch) for h in HISTORIES for r in ROLES for ch in CHANNELS}
    expected_sham={(h,lr,r,ch) for h,r,ch in expected for lr in RATES}
    if (set(initial)!=expected or set(first_sham)!=expected_sham or
        set(geometry)!={(r,ch) for r in ROLES for ch in CHANNELS}
        or set(rulers)!=set(CHANNELS)):
        raise ValueError("incomplete fixed screen assignment")
    for values in (initial,first_sham):
        for v in values.values():
            if set(v)!={"pair","pair_mass","rival_mass"}:
                raise ValueError("incomplete readout triple")
            for iv in v.values():
                _unit(iv)
    a0=sum(_ruler(rulers["E"])[0])/2;pad=score_padding(72,165,4120)
    prefix={h:prefix_initial_gap([initial[h,r,"E"]["pair"] for r in ROLES],mismatch)
            for h in HISTORIES}
    candidates=[];count=0
    for lr in RATES:
        bad={};floors={};masses={};rivals={}
        for u in DOSES:
            fail=set();emin=Q(1);mmin=Q(1);rmax=Q(0)
            for h in HISTORIES:
                for tick in range(11):
                    for role in ROLES:
                        for ch in CHANNELS:
                            oz,c=geometry[role,ch];count+=1
                            try:
                                t=tick_envelope(prefix[h],initial[h,role,ch],anchor=a0,
                                    ruler=rulers[ch],ordinary_rate=lr,
                                    ordinary_gram_prefix=prefix_ordinary_gram,
                                    ordinary_gram_probe=oz,actuator_gram=c,
                                    rho=CANDIDATE_RHO,dose=u,tick=tick,score_pad=pad,channel=ch)
                            except (ValueError,ArithmeticError):
                                fail.add("arithmetic_premise");continue
                            fail.update(k for k in ("actuator_domain","floor_unit","mass") if not t[k])
                            if ch=="E":
                                a,b=_ruler(rulers[ch])
                                emin=min(emin,(t["pair"][0]-a[1])/(b[1]-a[1]))
                            mmin=min(mmin,t["pair_mass_lower"]);rmax=max(rmax,t["rival_mass_upper"])
            bad[u]=fail;floors[u]=emin;masses[u]=mmin;rivals[u]=rmax
        try:
            C=[direct_c_budget([first_sham[h,lr,r,"C"]["pair"] for r in ROLES[1:]],
                               ruler=rulers["C"],score_pad=pad) for h in HISTORIES]
        except (ValueError,ArithmeticError):
            C=[{"upper":Q(1),"domain":False}]
        for cap in CAPS:
            ds=[u for u in DOSES if u<=cap]
            try:
                E=first_update_budget(HISTORIES,ds,{h:[first_sham[h,lr,r,"E"]["pair"] for r in ROLES[1:]] for h in HISTORIES},
                    ruler=rulers["E"],mismatch=mismatch,rho=CANDIDATE_RHO,dt=DT,
                    gram_ratios=[geometry[r,"E"][1] for r in ROLES[1:]],score_pad=pad)
            except (ValueError,ArithmeticError):
                E={"sufficient":False,"reason":"arithmetic_premise"}
            failures=sorted(set().union(*(bad[u] for u in ds)))
            direct=max(v["upper"] for v in C)
            okay=not failures and E["sufficient"] and direct<=FLOOR and all(v["domain"] for v in C)
            candidates.append({"rate":lr,"cap":cap,"sufficient":okay,
                "trajectory_failures":failures,"E_lower":min(floors[u] for u in ds),
                "pair_mass_lower":min(masses[u] for u in ds),"rival_mass_upper":max(rivals[u] for u in ds),
                "first_update_E":E,"direct_C_upper":direct,
                "direct_C_domain":all(v["domain"] for v in C)})
    assert count==13200 and len(candidates)==15
    return {"scope":"CONDITIONAL_ARCHIVAL_SCREEN_NOT_QUALIFICATION","count":count,
            "candidates":candidates,"execution_authorized":False}
