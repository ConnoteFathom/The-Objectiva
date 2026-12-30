"""Conditional uniform frozen-linear support and reference replay.

Synthetic arithmetic only. No architecture is selected and no observed block
can establish a population support by passing a check.
"""
from fractions import Fraction as Q
import math

from experiments import claim005_bounded_architecture as a
from experiments import claim005_feasibility as s
from experiments import claim005_measurement as m
from experiments import claim005_precision as p
from experiments import claim005_qualification as q

KINDS=("original_box","merged_box","linear_triangle","linear_curvature","projected_nonlinear")


def checked_precision_support(kind,*args,**kwargs):
    if kind not in KINDS:raise ValueError("unsupported architecture identifier")
    return p.supports(kind,*args,**kwargs)


def segment_floor(endpoint_floor,unit_logit_cap,doses):
    """Interpolation floor l - d² h²/32 for max adjacent spacing h.

    l refers to raw r-a, not normalized E; no changed observed floor.
    """
    l,d=map(m.rational,(endpoint_floor,unit_logit_cap))
    ds=tuple(map(m.rational,doses))
    if l<=0 or d<0 or not ds or tuple(sorted(set(ds)))!=ds or ds[0]!=0 or Q(1) not in ds:
        raise ValueError("invalid endpoint segment premises")
    h=max(y-x for x,y in zip(ds,ds[1:]))
    return l-d*d*h*h/32


def dose_inventory(doses):
    """Freeze once, with exact round-trip identity in the recorded format.

    The public certificate records binary64 dose identifiers. Reject
    rationals/integers that are not exactly representable, rather than
    rounding them to another assigned dose. Floats are represented exactly
    as rationals for all calculations, including the usual decimal grid.
    """
    ds=tuple(map(m.rational,doses))
    if not ds or tuple(sorted(set(ds)))!=ds or ds[0]!=0 or Q(1) not in ds:
        raise ValueError("invalid frozen dose prefix")
    try:
        represented=tuple(float(u) for u in ds)
    except OverflowError as exc:
        raise ValueError("dose cannot retain exact recorded identity") from exc
    if any(not math.isfinite(v) or Q(v)!=u for u,v in zip(ds,represented)) or len(set(represented))!=len(ds):
        raise ValueError("dose cannot retain exact recorded identity")
    return ds


def _freeze_batch(batch):
    return tuple(tuple(row) for row in batch)


def _scale(iv,x):
    lo,hi=iv;x=m.rational(x)
    return min(lo*x,hi*x),max(lo*x,hi*x)


def _sum(ivs):
    ivs=tuple(ivs)
    return tuple(sum(iv[i] for iv in ivs) for i in (0,1))


def _dot(w,x):
    if len(w)!=len(x):raise ValueError("wrong frame width")
    return _sum(_scale(v,y) for v,y in zip(w,x))


def _features(frame):
    if not isinstance(frame,a.FeatureFrame):raise ValueError("invalid frozen feature frame")
    return dict(frame.rows)


def _batches(frame,ordinary,withdrawal,classes):
    for batch in (ordinary,withdrawal):
        if not batch or any(i not in frame.train or type(y) is not int or not 0<=y<classes for i,y in batch):
            raise ValueError("invalid complete training roster")
    if set(i for i,_ in (*ordinary,*withdrawal))!=set(frame.train):
        raise ValueError("unbound training feature")


def _weight_box(weights,width):
    out=tuple(tuple(tuple(map(m.rational,iv)) for iv in row) for row in weights)
    if len(out)<2 or any(len(row)!=width for row in out) or any(
        len(iv)!=2 or iv[0]>iv[1] for row in out for iv in row):
        raise ValueError("invalid full head envelope")
    return out


def reference_step(frame,weights,ordinary,withdrawal,lr,dose):
    """Exact-real CE gradient interval from represented starting weights.

    This is not a bound on an unspecified float32 update implementation.
    All rows of both means and all softmax classes participate.
    """
    d=_features(frame);lr,u=map(m.rational,(lr,dose))
    ordinary,withdrawal=_freeze_batch(ordinary),_freeze_batch(withdrawal)
    if lr<=0 or u<0:raise ValueError("invalid step")
    w=tuple(tuple(m.rational(v) for v in row) for row in weights)
    box=_weight_box(tuple(tuple((x,x) for x in row) for row in w),len(next(iter(d.values()))))
    K=len(w);_batches(frame,ordinary,withdrawal,K)
    def gradient(batch):
        g=[[[] for _ in row] for row in w]
        for i,y in batch:
            logits={k:_dot(box[k],d[i])[0] for k in range(K)}
            for k in range(K):
                lo,hi=m.mass_bounds(logits,(k,))
                for j,x in enumerate(d[i]):
                    g[k][j].append(_scale((lo-(k==y),hi-(k==y)),x/Q(len(batch))))
        return tuple(tuple(_sum(iv) for iv in row) for row in g)
    g0,g1=gradient(ordinary),gradient(withdrawal)
    return tuple(tuple(_sum(((x,x),_scale(v,-lr),_scale(z,-lr*u)))
                       for x,v,z in zip(row,g,h)) for row,g,h in zip(w,g0,g1))


def bank_interval(frame,box,probes,positive,negative):
    d=_features(frame);box=_weight_box(box,len(next(iter(d.values()))));K=len(box)
    if not probes or set(probes)!=set(frame.probe) or len(probes)!=len(set(probes)) or (
      type(positive) is not int or type(negative) is not int or not 0<=positive<K or not 0<=negative<K or positive==negative):
        raise ValueError("incomplete bank or class mapping")
    return s._out(*_scale(_sum(m.box_mass({positive:_dot(box[positive],d[i]),
                                          negative:_dot(box[negative],d[i])},(positive,))
                               for i in probes),Q(1,len(probes))))


def uniform_certificate(frame,head_envelopes,ordinary,withdrawal,doses,lr,box,floor,dt,positive,negative):
    """Population-wide mathematical premise for bounded prepared heads.

    Arbitrary head in any supplied rectangular envelope and any planned dose.
    A CE pair-gradient coefficient is in [-2,2]. Use the maximum Gram
    magnitude for each registered training batch and the complete probe bank.
    Bound each sham/dose logit before softmax; require every history envelope
    to satisfy the full ruler domain at every planned endpoint. The segment
    lemma then supplies the weaker raw lower bound for curvature.
    This is conditional on the *generation* procedure enforcing that envelope
    for all possible blocks. Checking observed heads alone cannot supply it.
    """
    d=_features(frame);ds=dose_inventory(doses);lr,dt,L=map(m.rational,(lr,dt,floor))
    ordinary,withdrawal=_freeze_batch(ordinary),_freeze_batch(withdrawal)
    if lr<=0 or dt<=0 or not 0<L<1 or len(head_envelopes)<2:
        raise ValueError("invalid prospective support design")
    if any(not isinstance(h,str) or not h for h in head_envelopes):
        raise ValueError("invalid history identifiers")
    envelopes={h:_weight_box(w,len(next(iter(d.values())))) for h,w in head_envelopes.items()}
    K=len(next(iter(envelopes.values())))
    if any(len(w)!=K for w in envelopes.values()) or not 0<=positive<K or not 0<=negative<K or positive==negative:
        raise ValueError("invalid class roster")
    _batches(frame,ordinary,withdrawal,K)
    def gram(batch):
        return max(abs(sum(x*y for x,y in zip(d[i],d[j]))) for i,_ in batch for j in frame.probe)
    G0,G1=gram(ordinary),gram(withdrawal)
    unit=2*lr*G1
    rows=[];failed=[]
    for history,w in sorted(envelopes.items()):
        for u in ds:
            gap=2*lr*(G0+u*G1)
            probs=[]
            for i in frame.probe:
                start=_sum((_dot(w[positive],d[i]),_scale(_dot(w[negative],d[i]),-1)))
                # Pair logit difference interval; binary sigmoid.
                probs.append(m.box_mass({0:(start[0]-gap,start[1]+gap),1:(Q(0),Q(0))},(0,)))
            raw=s._out(*_scale(_sum(probs),Q(1,len(probs))))
            per_probe=[s._out(*iv) for iv in probs]
            limit=(1-L)*Q(box.absent.hi)+L*Q(box.established.hi)
            if any(Q(iv.lo)<limit or Q(iv.hi)>Q(box.established.lo) for iv in [raw,*per_probe]):
                failed.append([history,float(u)])
            rows.append({"history":history,"dose":float(u),"raw_bank":vars(raw),
                         "probe_boxes":{i:vars(v) for i,v in zip(frame.probe,per_probe)}})
    span=Q(box.established.lo)-Q(box.absent.hi)
    floor_segment=segment_floor(span*L,unit,ds)
    supports=None
    if not failed and floor_segment>0:
        def rate(v):
            return a.log_rate_cap(unit*v,box.absent.hi,span,L,dt)
        B1=rate(Q(1));H=len(envelopes)
        supports={"unit":s._out(0,B1).hi,"history":s._out(0,2*B1).hi,
                  "residual":{str(float(u)):s._out(0,min(rate(u)+u*B1,
                      p.curvature_radius(unit,u,floor_segment,dt)+u*Q(H-1,H)*2*B1)).hi
                              for u in ds if u>0}}
    body={"status":"CONDITIONAL_SUPPORT" if supports is not None else "INCONCLUSIVE",
          "frame_sha256":frame.sha256,"head_envelope":{h:[[[str(x) for x in iv] for iv in row] for row in w]
                                                       for h,w in sorted(envelopes.items())},
          "ordinary":ordinary,"withdrawal":withdrawal,"positive":positive,"negative":negative,
          "lr":str(lr),"dt":str(dt),"floor":str(L),"ruler":{"absent":vars(box.absent),"established":vars(box.established)},
          "dose_prefix":[float(u) for u in ds],"unit_logit_cap":str(unit),"segment_raw_floor":str(floor_segment),
          "rows":rows,"failed":failed,"support":supports,"population_generation_certified":False,
          "numerical_execution_certified":False,"empirical_execution_authorized":False}
    return {**body,"sha256":q.digest(body)}


def intersect_true_support(interval,radius):
    """Conditional true-value interval intersection, not raw readout clipping.

    Requires an independently justified uniform support. Disjoint means
    contradiction, not a corrected observation. This helper is not adopted
    in the existing qualification scorer.
    """
    radius=m.rational(radius)
    if radius<0:raise ValueError("invalid fixed support")
    lo=max(Q(interval.lo),-radius);hi=min(Q(interval.hi),radius)
    if lo>hi:raise ValueError("readout contradicts certified support")
    return s._out(lo,hi)


def reference_block(frame,head_envelopes,prepared_heads,ordinary,withdrawal,doses,lr,box,floor,dt,positive,negative):
    """Rebuild common support, check full synthetic starting-head roster,
    and replay all assigned first updates using exact-real interval gradients.

    Observed membership is necessary but cannot justify population-wide
    support. No authentication of input weights or actual backend is claimed.
    """
    ds=dose_inventory(doses)
    ordinary,withdrawal=_freeze_batch(ordinary),_freeze_batch(withdrawal)
    d=_features(frame);width=len(next(iter(d.values())))
    head_envelopes={h:_weight_box(w,width) for h,w in head_envelopes.items()}
    prepared_heads={h:tuple(tuple(map(m.rational,row)) for row in w) for h,w in prepared_heads.items()}
    uniform=uniform_certificate(frame,head_envelopes,ordinary,withdrawal,ds,lr,box,floor,dt,positive,negative)
    if set(prepared_heads)!=set(head_envelopes):raise ValueError("incomplete prepared history roster")
    fails=[];out=[]
    for h,w in sorted(prepared_heads.items()):
        w=tuple(tuple(map(m.rational,row)) for row in w)
        envelope=_weight_box(head_envelopes[h],width)
        if len(w)!=len(envelope) or any(len(row)!=width for row in w):
            raise ValueError("wrong prepared head shape")
        if any(not lo<=v<=hi for row,er in zip(w,envelope) for v,(lo,hi) in zip(row,er)):
            fails.append([h,"outside_population_envelope"])
        for dose in ds:
            step=reference_step(frame,w,ordinary,withdrawal,lr,dose)
            observed=bank_interval(frame,step,frame.probe,positive,negative)
            # Validate the actual first-update reference enclosure against
            # the mathematical uniform bound, without narrowing either.
            declared=next(r["raw_bank"] for r in uniform["rows"] if r["history"]==h and r["dose"]==float(dose))
            if observed.lo<declared["lo"] or observed.hi>declared["hi"]:
                fails.append([h,float(dose),"outside_uniform_readout_enclosure"])
            out.append({"history":h,"dose":float(dose),"reference_bank":vars(observed)})
    expected=[(h,float(u)) for h in sorted(head_envelopes) for u in ds]
    if [(r["history"],r["dose"]) for r in out]!=expected:
        raise ValueError("reference replay does not match the frozen history-dose inventory")
    body={"status":"POINT_ONLY" if uniform["status"]=="CONDITIONAL_SUPPORT" and not fails else "INCONCLUSIVE",
          "uniform_sha256":uniform["sha256"],"prepared_heads_sha256":q.digest(
              {h:[[str(m.rational(x)) for x in row] for row in w] for h,w in sorted(prepared_heads.items())}),
          "rows":out,"failures":fails,"population_generation_certified":False,
          "numerical_execution_certified":False,"empirical_execution_authorized":False}
    return {**body,"sha256":q.digest(body)}
