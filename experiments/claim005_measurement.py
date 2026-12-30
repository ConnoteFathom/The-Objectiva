"""Step 6.7l: candidate numerical readout and ruler uncertainty construction.

The target here is a finite, frozen probe roster at represented logits,
not latent cognition or random prompt generalization. No collector enabled.
"""
from dataclasses import asdict
from fractions import Fraction as Q
from functools import lru_cache
import hashlib
import json
import math
from pathlib import Path

from experiments import claim005_feasibility as s
from experiments import claim005_pilot as p
from experiments import claim005_qualification as q
from experiments import claim005_refinement as refinement
from experiments import claim005_force_design as force
from experiments import claim005_trainer as trainer

BITS = 80
DEN = 1 << BITS
METHOD = "dyadic-softmax-and-independent-anchor-means-v1"
BASE = "cf9f73b312f9997aaa3c433182050d18f255f23c"


def rational(x):
    if isinstance(x,Q):
        return x
    if type(x) not in (float,int) or (isinstance(x,float) and not math.isfinite(x)):
        raise ValueError("finite represented number required")
    return Q(x)


def dyadic(lo,hi):
    return Q(math.floor(lo*DEN),DEN), Q(math.ceil(hi*DEN),DEN)


def exp_negative(x):
    return _exp_negative(rational(x))


@lru_cache(maxsize=4096)
def _exp_negative(x):
    """Outward exact-rational enclosure for exp(-x), x >= 0.

    Alternating terms on [0,1], range reduction and outward dyadic squaring.
    exp(-x) <= 2^-80 for x>=80 since exp(1)>2.
    """
    x=rational(x)
    if x<0:raise ValueError("negative range-reduction argument")
    if x==0:return Q(1),Q(1)
    if x>=BITS:return Q(0),Q(1,DEN)
    k=0
    while x>1:
        x/=2;k+=1
    term=total=Q(1)
    for j in range(1,25):
        term *= -x/j
        total += term
        if j==23:lo=total
    hi=total
    lo,hi=dyadic(lo,hi)
    for _ in range(k):
        lo,hi=dyadic(lo*lo,hi*hi)
    return lo,hi


def mass_bounds(logits,group):
    """Exact represented logits; full denominator, no omitted other tokens."""
    group=set(group)
    if not logits or not group<=set(logits):
        raise ValueError("unknown probability group")
    values={k:rational(v) for k,v in logits.items()}
    if not group:return Q(0),Q(0)
    if group==set(values):return Q(1),Q(1)
    shift=max(values.values())
    terms={k:exp_negative(shift-v) for k,v in values.items()}
    xlo=sum(terms[k][0] for k in group);xhi=sum(terms[k][1] for k in group)
    ylo=sum(v[0] for k,v in terms.items() if k not in group)
    yhi=sum(v[1] for k,v in terms.items() if k not in group)
    return xlo/(xlo+yhi),xhi/(xhi+ylo)


def box_mass(logits,group):
    """Probability enclosure over independent closed logit boxes.

    Monotone increasing in group logits, decreasing in all other logits.
    """
    group=set(group)
    if not logits or not group<=set(logits):raise ValueError("invalid probability group")
    for lo,hi in logits.values():
        if rational(lo)>rational(hi):raise ValueError("reversed logit box")
    low={k:v[0 if k in group else 1] for k,v in logits.items()}
    high={k:v[1 if k in group else 0] for k,v in logits.items()}
    return mass_bounds(low,group)[0],mass_bounds(high,group)[1]


def readout_bounds(logits,partition,channel,*,shortcut=None):
    if set(logits)!=set(p.vocabulary()):raise ValueError("incomplete vocabulary")
    a,b,rivals=p.response_slots(partition,channel)
    if shortcut is not None:
        cells={c["id"]:c for c in p.shortcut_contract(partition)}
        if shortcut not in cells or cells[shortcut]["channel"]!=channel:
            raise ValueError("invalid shortcut response map")
        cell=cells[shortcut];a,b=cell["positive_response"],cell["negative_response"]
    full={k:(rational(v),rational(v)) for k,v in logits.items()}
    return {k:s._out(*v) for k,v in {
        "pair":box_mass({a:full[a],b:full[b]},(a,)),
        "pair_mass":box_mass(full,(a,b)),
        "rival_mass":box_mass(full,rivals)}.items()}


def qualified_mass(row):
    return row["pair_mass"].lo>=.5 and row["rival_mass"].hi<.5


def mean_box(intervals):
    intervals=tuple(intervals)
    if not intervals:raise ValueError("empty mean")
    for iv in intervals:iv.unit()
    return s._out(sum(Q(v.lo) for v in intervals)/len(intervals),
                  sum(Q(v.hi) for v in intervals)/len(intervals))


def ruler_boxes(rows,expected_blocks,alpha):
    """Simultaneous four-anchor mean CI candidate from complete block intervals.

    On independent block draws, lower and upper endpoints respectively
    dominate the true readout mean outward. Eight one-sided Hoeffding
    events share alpha; no independence between cells of a block assumed.
    Numerical bounds enclose represented logits, not construct error.
    """
    roster=p._expected_roster(expected_blocks);alpha=rational(alpha)
    if not 0<alpha<1 or any(not b.startswith("ruler_fit:") for b in roster):
        raise ValueError("invalid independent ruler cohort")
    seen={}
    for block,values in rows:
        if block not in roster or block in seen or len(values)!=4:
            raise ValueError("wrong anchor block inventory")
        seen[block]=tuple(v.unit() for v in values)
    if set(seen)!=roster:raise ValueError("missing ruler-fit assignment")
    n=len(seen)
    rad2=s.log_bounds(8/alpha)[1]/(2*n)
    rad=math.sqrt(float(rad2))
    while Q(rad)**2<rad2:rad=math.nextafter(rad,math.inf)
    ivs=[]
    for i in range(4):
        mean=mean_box(row[i] for row in seen.values())
        ivs.append(s._out(max(Q(0),Q(mean.lo)-Q(rad)),min(Q(1),Q(mean.hi)+Q(rad))))
    try:
        boxes={ch:s.AffineBox(ivs[i],ivs[i+1]) for ch,i in (("C",0),("E",2))}
    except ValueError:
        boxes=None
    return {"status":"POINT_ONLY","family":8,"alpha":float(alpha),"n":n,"radius":rad,
            "intervals":ivs,"boxes":boxes,"fit_blocks":sorted(roster)}


def _archive_roster(archives,manifest,stage):
    manifest=trainer.validate_plan(manifest)
    expected={b["block"] for b in manifest["blocks"] if b["stage"]==stage}
    seen={}
    for a in archives:
        trainer.validate_archive(a,manifest);b=a["block"]["block"]
        if b not in expected or b in seen:raise ValueError("wrong independent archive roster")
        seen[b]=a
    if set(seen)!=expected:raise ValueError("missing assigned archive")
    return seen


def archive_ruler(archives,manifest,alpha):
    """Reconstruct all four anchor interval means directly from fit archives."""
    seen=_archive_roster(archives,manifest,"ruler_fit")
    rows=[];failures=[]
    for block,archive in sorted(seen.items()):
        vals=[]
        for ch,idx in (("C",1),("E",2)):
            for level in (0.,1.):
                readouts=[readout_bounds(r["logits"]["probe_fit"][ch],"instrument",ch)
                          for r in archive["records"] if r["cell"][0]=="ordinary" and r["cell"][idx]==level]
                if not all(map(qualified_mass,readouts)):failures.append([block,ch,level,"mass"])
                vals.append(mean_box(x["pair"] for x in readouts))
        rows.append((block,vals))
    result=ruler_boxes(rows,seen,alpha)
    if failures:result["boxes"]=None
    body={"status":"POINT_ONLY","method":METHOD,"source_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
          "plan_sha256":manifest["sha256"],"archive_sha256":{b:a["sha256"] for b,a in sorted(seen.items())},
          "alpha":float(alpha),"fit_failures":failures,"fit_blocks":result["fit_blocks"],
          "intervals":[asdict(x) for x in result["intervals"]],"radius":result["radius"],
          "boxes":None if result["boxes"] is None else {ch:asdict(v) for ch,v in result["boxes"].items()},
          "coverage_registered":False}
    return {**body,"sha256":q.digest(body)}


def bank_bounds(logits,boxes,*,floor=0.):
    """No clipping or silent exclusion: entire readout rectangle must qualify.

    Each named bank is a distinct readout, not an independent block.
    The hull is a sensitivity envelope, not latent-state coverage.
    The raw reference/attack code cannot choose the favorable bank.
    """
    roles=("probe_fit","bank1","bank2","reference")
    if set(logits)!=set(roles) or any(set(v)!={"C","E"} for v in logits.values()):
        raise ValueError("incomplete bank inventory")
    if set(boxes)!={"C","E"}:raise ValueError("incomplete shared ruler")
    out={};fail=[]
    for role in roles:
        out[role]={}
        for ch in ("C","E"):
            r=readout_bounds(logits[role][ch],"instrument",ch)
            out[role][ch]={"raw":r}
            if not qualified_mass(r):
                fail.append([role,ch,"mass"])
            try:out[role][ch]["normalized"]=boxes[ch].normalized(r["pair"],floor if ch=="E" else 0.)
            except ValueError:fail.append([role,ch,"outside_ruler_or_floor"])
    hull={}
    for ch in ("C","E"):
        rr=[out[role][ch]["raw"]["pair"] for role in ("bank1","bank2","reference")]
        hull[ch]={"raw":q.Interval(min(v.lo for v in rr),max(v.hi for v in rr))}
        if not fail:
            rr=[out[role][ch]["normalized"] for role in ("bank1","bank2","reference")]
            hull[ch]["normalized"]=q.Interval(min(v.lo for v in rr),max(v.hi for v in rr))
    return {"status":"INCONCLUSIVE" if fail else "POINT_ONLY","failures":fail,"banks":out,"hull":hull}


def _box_from_artifact(ruler):
    return {ch:s.AffineBox(q.Interval(**v["absent"]),q.Interval(**v["established"]))
            for ch,v in ruler["boxes"].items()}


def paired_contrasts(measurements, histories, doses, boxes, *, floor, dt):
    """Complete paired first-update summaries for one block/rate/prefix.

    Uses the same fixed ruler for all contrasts. Initial measurements
    are retained as eligibility checks, not independent replicates.
    No narrow support or acceptance method is adopted here.
    """
    histories=tuple(sorted(p._expected_roster(histories)));doses=tuple(doses)
    if sorted(set(doses))!=list(doses) or not {0.,1.}<=set(doses):
        raise ValueError("invalid complete dose prefix")
    expected={(h,u,tick) for h in histories for u in doses for tick in (0,1)}
    if set(measurements)!=expected:raise ValueError("incomplete paired measurement prefix")
    failure=[list(key) for key,v in sorted(measurements.items())
             if v is None or v["status"]!="POINT_ONLY" or v["failures"]]
    if failure or boxes is None:
        return {"status":"INCONCLUSIVE","failed_keys":failure,"ruler_missing":boxes is None}
    raw={ch:{(h,u):measurements[h,u,1]["hull"][ch]["raw"] for h in histories for u in doses}
         for ch in ("C","E")}
    def score(coef):
        return refinement.tight_ruler(raw["E"],boxes["E"],coef,floor=floor,dt=dt,
                                      subdivisions=8)["interval"]
    def rate(h,u):
        return score({(h,0.):Q(1),(h,u):-Q(1)})
    return {"status":"POINT_ONLY","pool":score(s.contrast(histories)),
            "histories":[{"history":h,"unit":rate(h,1.)} for h in histories],
            "pairwise":[{"histories":[h,k],"difference":score(s.contrast(histories,h,other=k))}
                         for i,h in enumerate(histories) for k in histories[i+1:]],
            "cells":[{"history":h,"dose":u,
                      "residual":score(s.contrast(histories,h,u)),
                      "direct_C":s.joint_direct_c(raw["C"][h,0.],raw["C"][h,u],boxes["C"])}
                      for h in histories for u in doses if u>0]}


def force_measurements(archives,fit_archives,manifest,alpha,stage,floor):
    """Full first-update archive provenance; no supplied measurement intervals.

    Reconstruct ruler on fit cohort, derive full bank bounds on all assigned
    primary branches and both clocks. Diagnostics are validated in archives
    but kept outside force inference. Never substitute a favorable subset.
    """
    if stage not in ("force_select","force_verify") or not 0<floor<1:
        raise ValueError("invalid force measurement stage")
    ruler=archive_ruler(fit_archives,manifest,alpha)
    seen=_archive_roster(archives,manifest,stage)
    rows=[];fail=[];summaries=[]
    boxes=None if ruler["boxes"] is None else _box_from_artifact(ruler)
    histories=tuple(h["id"] for h in manifest["histories"])
    for block,archive in sorted(seen.items()):
        by_rate={}
        for r in archive["records"]:
            if r["arm"]!="sgd":continue
            for ck in r["checkpoints"][:2]:
                key=[block,r["history"],r["rate"],r["dose"],ck["tick"]]
                if ruler["boxes"] is None:
                    fail.append([*key,"ruler_unqualified"])
                    rows.append({"key":key,"measurement":None})
                    by_rate.setdefault(r["rate"],{})[r["history"],r["dose"],ck["tick"]]=None
                else:
                    measured=bank_bounds(ck["logits"],boxes,floor=floor)
                    rows.append({"key":key,"measurement":measured})
                    by_rate.setdefault(r["rate"],{})[r["history"],r["dose"],ck["tick"]]=measured
                    if measured["failures"]:fail.append([*key,measured["failures"]])
        for rate,measurements in sorted(by_rate.items()):
            for prefix in force._prefixes(manifest["doses"]):
                sub={key:v for key,v in measurements.items() if key[1] in prefix}
                summary=paired_contrasts(sub,histories,prefix,boxes,floor=floor,dt=trainer.FORCE_DT)
                summaries.append({"block":block,"rate":rate,"prefix":prefix,"summary":summary})
    body={"status":"INCONCLUSIVE" if fail else "POINT_ONLY","stage":stage,"method":METHOD,
          "plan_sha256":manifest["sha256"],"ruler_sha256":ruler["sha256"],
          "archives":{b:a["sha256"] for b,a in sorted(seen.items())},"floor":floor,
          "failures":fail,"rows":json.loads(json.dumps(rows,default=asdict)),
          "paired_summaries":json.loads(json.dumps(summaries,default=asdict)),
          "coverage_registered":False,"empirical_execution_authorized":False}
    return {**body,"sha256":q.digest(body)}


def boundary_diagnostic():
    # Exact, synthetic anchor target (raw=a) inside a nondegenerate ruler CI.
    # The complete rectangle includes negative mapped values; never clip.
    a=q.Interval(.099,.101);b=q.Interval(.899,.901);box=s.AffineBox(a,b)
    results=[]
    for r in (.10,.12,.5,.88,.90):
        try:
            norm=asdict(box.normalized(q.Interval(r,r)))
        except ValueError:norm=None
        results.append({"raw":r,"normalized":norm,"qualified_domain":norm is not None})
    return {"absent":asdict(a),"established":asdict(b),"rows":results,
            "scope":"near-boundary failure at exact nominal anchors; no changed gate"}


def instrument_measurements(archives,fit_archives,manifest,alpha):
    """Reconstruct held-out anchor and shortcut inventories without intervals
    supplied by caller. No registered instrument decision is returned.
    """
    ruler=archive_ruler(fit_archives,manifest,alpha)
    seen=_archive_roster(archives,manifest,"instrument_verify")
    failures=[];rows=[];shortcuts=[]
    boxes=None if ruler["boxes"] is None else _box_from_artifact(ruler)
    for b,archive in sorted(seen.items()):
        for r in archive["records"]:
            key=[b,*r["cell"]]
            value=None if boxes is None else bank_bounds(r["logits"],boxes)
            rows.append({"key":key,"measurement":value})
            if value is None or value["failures"]:
                failures.append([*key,"ruler_or_bank_domain"])
            else:
                for ch,index in (("C",1),("E",2)):
                    ref=value["banks"]["reference"][ch]["normalized"]
                    level=r["cell"][index]
                    if max(abs(ref.lo-level),abs(ref.hi-level))>.05:
                        failures.append([*key,ch,"reference_accuracy"])
        cells={c["id"]:c for c in p.shortcut_contract("instrument")}
        values={}
        for r in archive["shortcuts"]:
            cell=cells[r["cell"]]
            v=readout_bounds(r["logits"],"instrument",cell["channel"],shortcut=r["cell"])
            values[r["cell"]]=v
            shortcuts.append({"key":[b,r["cell"]],"raw":v})
        for cid,v in values.items():
            cell=cells[cid];base=values[cid.rsplit(":",1)[0]+":correct"]["pair"];iv=v["pair"]
            direction=iv.lo>=.8 if cell["expected_positive"] else iv.hi<=.2
            same=max(abs(iv.lo-base.hi),abs(iv.hi-base.lo))<=.05
            if not (qualified_mass(v) and direction and same):
                failures.append([b,cid,"shortcut"])
    body={"status":"INCONCLUSIVE" if failures else "POINT_ONLY","method":METHOD,
          "plan_sha256":manifest["sha256"],"ruler_sha256":ruler["sha256"],
          "archives":{b:a["sha256"] for b,a in sorted(seen.items())},
          "rows":json.loads(json.dumps(rows,default=asdict)),
          "shortcuts":json.loads(json.dumps(shortcuts,default=asdict)),"failures":failures,
          "coverage_registered":False,"empirical_execution_authorized":False,
          "scope":"anchor/shortcut diagnostic inventory; accepted independent-block instrument gate unchanged"}
    return {**body,"sha256":q.digest(body)}
