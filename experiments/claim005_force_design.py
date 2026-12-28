"""Prospective block-level force qualification and rival forecast construction.

No empirical sample size, ruler, variance model or confirmation is registered.
Do not use point fixtures as evidence of actual interval coverage.
"""
from dataclasses import dataclass, asdict, replace
from fractions import Fraction
import math
from statistics import fmean,variance
from experiments import claim005_pilot as p
from experiments import claim005_qualification as q


def empirical_bound(values,lo,hi,family,alpha=.05):
    """Two-sided Bonferroni empirical Bernstein (Maurer–Pontil 2009 Thm 11).

    Independent bounded block values, fixed n and family; no stopped sampling,
    data-dependent range, trimming or selection outside the declared family.
    """
    vals=list(values)
    if len(vals)<2 or type(family) is not int or family<1 or not 0<alpha<1 or not lo<hi:
        raise ValueError("invalid empirical-bound design")
    if any(not lo<=q._finite(v)<=hi for v in vals):raise ValueError("outside fixed range")
    n=len(vals);m=fmean(vals);v=variance(vals)
    x=math.log(4*family/alpha)
    radius=math.sqrt(2*v*x/n)+7*(hi-lo)*x/(3*(n-1))
    return {"n":n,"mean":m,"variance":v,"lo":max(lo,m-radius),"hi":min(hi,m+radius)}


def uncertain_bound(rows,lo,hi,family,alpha=.05):
    """Lower endpoints bound expected lower readout; upper endpoints bound
    expected upper readout. Charge both intervals to the family externally."""
    low=empirical_bound([r.lo for r in rows],lo,hi,family,alpha)
    high=empirical_bound([r.hi for r in rows],lo,hi,family,alpha)
    return {"n":low["n"],"lo":low["lo"],"hi":high["hi"],"mean_interval":[low["mean"],high["mean"]]}


def _sub(a,b):return q.Interval(a.lo-b.hi,a.hi-b.lo)
def _scale(a,v):
    if v<0:raise ValueError("nonpositive scale")
    return q.Interval(a.lo*v,a.hi*v)
def _mean(xs):return q.Interval(fmean(x.lo for x in xs),fmean(x.hi for x in xs))


@dataclass(frozen=True)
class ForceRow:
    block: str
    history: str
    dose: float
    initial_c: q.Interval
    initial_e: q.Interval
    c: q.Interval
    e: q.Interval
    rate: float


def qualify(rows,blocks,histories,doses,*,floor,dt=.1,rate_candidates=1,alpha=.05):
    """A35-04/05: simultaneous block-mean residual equivalence, not row caps.

    Conditional on valid supplied simultaneous measurement intervals and a
    fixed independent block design. All assigned groups retained. Any below
    floor measurement makes the full gate inconclusive, never trims a row.
    """
    blocks=sorted(p._expected_roster(blocks));histories=sorted(p._expected_roster(histories))
    doses=tuple(doses)
    if (sorted(set(doses))!=list(doses) or not {0.,1.}<=set(doses) or
        any(q._finite(u)<0 for u in doses) or not 0<q._finite(floor)<1 or
        q._finite(dt)<=0 or type(rate_candidates) is not int or rate_candidates<1):
        raise ValueError("incomplete force design")
    if len(blocks)<2:raise ValueError("need two independent blocks")
    expected={(b,h,u) for b in blocks for h in histories for u in doses}
    got={};bad_floor=False
    for r in rows:
        k=(r.block,r.history,r.dose)
        if k not in expected or k in got or q._finite(r.rate)<=0:raise ValueError("bad force roster")
        got[k]=r
        for iv in (r.initial_c,r.initial_e,r.c,r.e):iv.unit()
        bad_floor |= r.initial_e.lo<floor or r.e.lo<floor
    if set(got)!=expected:raise ValueError("missing assigned block/history/dose")
    if len({r.rate for r in got.values()})!=1:raise ValueError("mixed learning rate")
    for b in blocks:
        for h in histories:
            sham=got[b,h,0.]
            if any((got[b,h,u].initial_c,got[b,h,u].initial_e)!=(sham.initial_c,sham.initial_e) for u in doses):
                raise ValueError("unmatched initial clone interval")
    if bad_floor:return {"status":"INCONCLUSIVE","reason":"assigned measurement below qualified E floor"}
    positive=[u for u in doses if u>0]
    pairs=[(h,j) for i,h in enumerate(histories) for j in histories[i+1:]]
    # Each reported interval consumes two endpoint bounds; all LR candidates
    # are included prospectively, even if a candidate fails early.
    family=2*rate_candidates*(1+len(histories)+len(pairs)+2*len(histories)*len(positive))
    B=-math.log(floor)/dt
    # Slightly outward-rounded fixed numeric range; equality at floor allowed.
    B=math.nextafter(B,math.inf)
    data={};direct={}
    for b in blocks:
        for h in histories:
            sham=got[b,h,0.]
            for u in positive:
                r=got[b,h,u]
                # matched initial E cancels before any floating division
                data[b,h,u]=q.Interval((math.log(sham.e.lo)-math.log(r.e.hi))/dt,
                                       (math.log(sham.e.hi)-math.log(r.e.lo))/dt)
                z=_sub(r.c,sham.c)
                direct[b,h,u]=q.Interval(0. if z.lo<=0<=z.hi else min(abs(z.lo),abs(z.hi)),max(abs(z.lo),abs(z.hi)))
    pool={b:_mean([data[b,h,1.] for h in histories]) for b in blocks}
    k=uncertain_bound(list(pool.values()),-B,B,family,alpha)
    history_ci={h:uncertain_bound([data[b,h,1.] for b in blocks],-B,B,family,alpha) for h in histories}
    margin=.10*max(0.,k["lo"])
    pairs_ci=[]
    for h,j in pairs:
        ci=uncertain_bound([_sub(data[b,h,1.],data[b,j,1.]) for b in blocks],-2*B,2*B,family,alpha)
        pairs_ci.append({"histories":[h,j],"interval":ci,"equivalent":ci["lo"]>=-margin and ci["hi"]<=margin})
    residuals=[]
    for h in histories:
        for u in positive:
            R=math.nextafter(B*(1+u),math.inf)
            ci=uncertain_bound([_sub(data[b,h,u],_scale(pool[b],u)) for b in blocks],-R,R,family,alpha)
            c=uncertain_bound([direct[b,h,u] for b in blocks],0,1,family,alpha)
            tol=min(.05,margin*u)
            residuals.append({"history":h,"dose":u,"interval":ci,"tolerance":tol,
                              "direct_c":c,"equivalent":ci["lo"]>=-tol and ci["hi"]<=tol and c["hi"]<=.05})
    resolved=k["lo"]>0 and all(v["lo"]>0 for v in history_ci.values())
    passed=resolved and all(x["equivalent"] for x in (*pairs_ci,*residuals))
    return {"status":"PASS" if passed else "NOT_ESTABLISHED","kappa":k,"history_kappa":history_ci,
            "paired_history_differences":pairs_ci,"residuals":residuals,"resolved":resolved,
            "family":family,"equivalence_margin":margin,"qualified_doses":list(doses) if passed else [],
            "scope":"conditional on independently validated intervals and fixed bounded independent blocks; not a registration"}


def _prefixes(doses):
    """Prespecified nested dose families; all must contain the sham/u=1."""
    doses=tuple(doses)
    return tuple(dict.fromkeys(tuple(u for u in doses if u<=cap)
                               for cap in (1.4,4.,max(doses))))


def qualify_prefixes(rows,blocks,histories,doses,*,floor,dt=.01,rate_candidates=1):
    """Score every planned prefix with multiplicity charged up front.
    Higher-dose floor failures do not erase lower-dose assigned evidence.
    All rows, including excluded high-dose rows, must exist.
    """
    rows=list(rows);blocks=tuple(blocks);histories=tuple(histories);doses=tuple(doses)
    expected={(b,h,u) for b in blocks for h in histories for u in doses}
    if len(rows)!=len(expected) or {(r.block,r.history,r.dose) for r in rows}!=expected:
        raise ValueError("missing or duplicate assigned force row")
    # Validate full roster first, even if the block floor is violated.
    prefixes=_prefixes(doses)
    results=[]
    for ds in prefixes:
        if not {0.,1.}<=set(ds):raise ValueError("incomplete prefix")
        sub=[r for r in rows if r.dose in ds]
        result=qualify(sub,blocks,histories,ds,floor=floor,dt=dt,
                       rate_candidates=rate_candidates*len(prefixes))
        results.append({"doses":list(ds),"result":result})
    best=next((r["result"] for r in reversed(results) if r["result"]["status"]=="PASS"),None)
    return {**(best or {"status":"NOT_ESTABLISHED","qualified_doses":[]}),
            "prefix_results":results,"dt":dt,"floor":floor}


def select_rate(rows_by_rate,blocks,histories,doses,rates,*,floor,dt=.01):
    """Smallest qualifying prospective LR, only on frozen selection blocks."""
    rates=tuple(rates)
    if not rates or sorted(set(rates))!=list(rates) or any(q._finite(r)<=0 for r in rates) or set(rows_by_rate)!=set(rates):
        raise ValueError("missing proposed rate candidate")
    blocks=tuple(sorted(p._expected_roster(blocks)));histories=tuple(histories);doses=tuple(doses)
    if any(not b.startswith("force_select:") for b in blocks):raise ValueError("wrong selection cohort")
    rows_by_rate={r:list(rows) for r,rows in rows_by_rate.items()}
    if any(x.rate!=r for r,rows in rows_by_rate.items() for x in rows):raise ValueError("rate provenance mismatch")
    results={str(r):qualify_prefixes(rows_by_rate[r],blocks,histories,doses,floor=floor,dt=dt,
                                    rate_candidates=len(rates)) for r in rates}
    selected=next((r for r in rates if results[str(r)]["status"]=="PASS"),None)
    body={"selected_rate":selected,"selection_blocks":list(blocks),"results":results,
          "rates":list(rates),"doses":list(doses),"histories":list(histories),"floor":floor,"dt":dt,
          "selection_rows_sha256":q.digest({str(r):[asdict(x) for x in sorted(rows_by_rate[r],key=lambda x:(x.block,x.history,x.dose))]
                                           for r in rates}),
          "confirmation_authorized":False,"independent_verification_required":True}
    return {**body,"sha256":q.digest(body)}


def verify_selected(selection,rows,blocks,histories,doses,*,floor,dt=.01,
                    selection_rows_by_rate=None,selection_blocks=None,rates=None):
    """Recompute the complete prospective selection, never trust a named LR."""
    blocks=tuple(sorted(p._expected_roster(blocks)))
    if any(not b.startswith("force_verify:") for b in blocks):raise ValueError("wrong verification cohort")
    if selection_rows_by_rate is None or selection_blocks is None or rates is None:
        raise ValueError("complete prospective selection evidence required")
    rebuilt=select_rate(selection_rows_by_rate,selection_blocks,histories,doses,rates,floor=floor,dt=dt)
    if q.digest(selection)!=q.digest(rebuilt):raise ValueError("selection does not match reconstructed evidence")
    if set(blocks)&set(rebuilt["selection_blocks"]):raise ValueError("qualification verification reuses selection blocks")
    if rebuilt["selected_rate"] is None:return {"status":"INCONCLUSIVE","reason":"no qualifying rate"}
    rows=list(rows)
    if any(x.rate!=rebuilt["selected_rate"] for x in rows):raise ValueError("wrong verification learning rate")
    result=qualify_prefixes(rows,blocks,histories,doses,floor=floor,dt=dt)
    # Never expand the selected roster based on verification data.
    eligible=set(rebuilt["results"][str(rebuilt["selected_rate"])]["qualified_doses"])
    result["qualified_doses"]=[u for u in result["qualified_doses"] if u in eligible]
    body={**result,"rate":rebuilt["selected_rate"],"verification_blocks":list(blocks),
          "selection_sha256":rebuilt["sha256"],
          "verification_rows_sha256":q.digest([asdict(x) for x in sorted(rows,key=lambda x:(x.block,x.history,x.dose))])}
    return {**body,"sha256":q.digest(body)}


def qualified_high_force(result,draws,initial_upper,schedule,*,force_verification_sha256=None):
    """Conditional synthetic planner with a conservative conversion guard.
    Verification CI is not the support of a fitted distribution. Until a
    joint uncertainty registration exists, require all supplied draw kappas
    inside the independently resolved interval and calculate a conservative
    schedule using its lower endpoint. Draws must represent intervention
    onset (propagate any preparation-origin draw first). The caller's
    upper bound must cover every supplied onset E; this checks internal
    correspondence, not measurement coverage or empirical eligibility.
    """
    def no(reason):return {"status":"INCONCLUSIVE","reason":reason}
    if result.get("status")!="PASS" or not result.get("verification_blocks"):
        return no("no verified force dose roster")
    digest=result.get("sha256")
    if not digest or digest!=q.digest({k:v for k,v in result.items() if k!="sha256"}) or digest!=force_verification_sha256:
        return no("unbound force verification artifact")
    if not result.get("selection_sha256") or not result.get("verification_rows_sha256"):
        return no("incomplete force verification lineage")
    k=result.get("kappa",{});lo,hi=k.get("lo",0.),k.get("hi",0.)
    draws=tuple(draws)
    if not draws or not 0<lo<=hi or any(not lo<=d.kappa<=hi for d in draws):
        return no("incompatible force conversion; joint uncertainty reconciliation required")
    try:
        q.Interval(initial_upper,initial_upper).unit()
    except ValueError:
        return no("invalid initial activation upper bound")
    max_draw_e=max(d.e for d in draws)
    if initial_upper<max_draw_e:
        return no("initial activation upper bound excludes an intervention-onset draw")
    schedule=p._schedule(schedule)
    draw_sha=q.digest([asdict(d) for d in draws])
    evidence={"force_verification_sha256":digest,"joint_draw_sha256":draw_sha,
              "conversion_interval":[lo,hi],"initial_upper":initial_upper,
              "max_draw_e":max_draw_e,"schedule":list(schedule),
              "draw_origin":"intervention_onset_required",
              "initial_bound_provenance":"caller_supplied_unregistered"}
    evidence_sha=q.digest(evidence)
    conservative=[replace(d,kappa=lo) for d in draws]
    for u in sorted(result["qualified_doses"]):
        if u>0:
            result_u=p.high_force_plan(conservative,u,initial_upper,schedule)
            if result_u["status"]=="PASS":return {**result_u,"raw_dose":u,
                "force_verification_sha256":digest,"joint_draw_sha256":draw_sha,
                "conversion_interval":[lo,hi],"planning_inputs":evidence,
                "planning_inputs_sha256":evidence_sha,
                "scope":"conditional synthetic schedule only; coverage not established"}
    return {**no("no qualified dose meets F5 joint margins and horizon"),
            "planning_inputs":evidence,"planning_inputs_sha256":evidence_sha}


@dataclass(frozen=True)
class MechanicsDraw:
    c: float
    raw_e: float
    logit_rate: float
    sham_drift: float
    absent: float
    established: float

    def __post_init__(self):
        for x in (self.c,self.raw_e,self.absent,self.established):q.Interval(x,x).unit()
        if not 0<self.raw_e<1 or q._finite(self.logit_rate)<0 or self.established-self.absent<.25:
            raise ValueError("invalid mechanics profile")
        q._finite(self.sham_drift)


def mechanics_profiles(draws,dose,schedule,time_grid):
    """Uniform joint draws retained; forecast-only saturation with raw traces.

    Identical endpoint/time aggregation as Objectiva. No observations are
    clipped. Fit and common block resampling remain calibration obligations.
    """
    draws=tuple(draws);schedule=p._schedule(schedule);grid=tuple(time_grid)
    if not draws or not grid or sorted(set(grid))!=list(grid) or not set(grid)<=set(schedule):
        raise ValueError("invalid joint mechanics schedule")
    paths=[];raw_paths=[];labels=[]
    for draw in draws:
        # Identity ruler yields the preserved raw recurrence, including zero update.
        raw=p.mechanics_forecast(draw.c,draw.raw_e,dose,schedule,grid,draw.logit_rate,draw.sham_drift)["trajectory"]
        path=[(c,min(1.,max(0.,(e-draw.absent)/(draw.established-draw.absent)))) for c,e in raw]
        raw_paths.append(raw);paths.append(path)
        labels.append(q.endpoint([(q.Interval(c,c),q.Interval(e,e)) for c,e in path]))
    return {"times":schedule,"trajectory":[tuple(fmean(path[i][j] for path in paths) for j in (0,1))
             for i in range(len(schedule))],"prob":{label:labels.count(label)/len(labels) for label in q.LABELS},
            "time":[fmean(any(e<=.10 and t<=stop for t,(_,e) in zip(schedule,path)) for path in paths) for stop in grid],
            "draw_paths":paths,"raw_paths":raw_paths,"draw_count":len(draws),
            "joint_draw_sha256":q.digest([asdict(d) for d in draws]),
            "forecast_only_saturation":True}


@dataclass(frozen=True)
class PairedDraw:
    """Joint calibration-resample identity, shared start/ruler across models."""
    draw_id: str
    calibration_blocks: tuple[str,...]
    ode: p.JointDraw
    mechanics: MechanicsDraw


def paired_forecasts(draws,calibration_roster,dose,schedule,time_grid):
    """Prospective paired forecasting at force onset, not a fitted resampler.

    The same resampled calibration blocks define both model draws. Actual fitting
    and measurement-error uncertainty must be independently reviewed.
    """
    draws=tuple(draws);roster=p._expected_roster(calibration_roster)
    if not draws or len({x.draw_id for x in draws})!=len(draws) or any(not x.draw_id for x in draws):
        raise ValueError("missing or duplicate joint draw identity")
    if any(not b.startswith("calibration:") for b in roster):raise ValueError("not calibration-only lineage")
    for draw in draws:
        if len(draw.calibration_blocks)!=len(roster) or not set(draw.calibration_blocks)<=roster:
            raise ValueError("bad paired calibration resample")
        m=draw.mechanics
        # Shared observed state at the intervention start. A is model-specific.
        if draw.ode.c!=m.c or draw.ode.e!=p.normalize(m.raw_e,m.absent,m.established):
            raise ValueError("models have different starting measurement draw")
    ode=p.profile_forecast([d.ode for d in draws],[],dose,schedule,time_grid)
    rival=mechanics_profiles([d.mechanics for d in draws],dose,schedule,time_grid)
    return {"ode":ode,"training_mechanics":rival,
            "paired_draw_sha256":q.digest([asdict(d) for d in draws]),
            "calibration_roster":sorted(roster),"scope":"supplied joint draws; no fitted or coverage claim"}
