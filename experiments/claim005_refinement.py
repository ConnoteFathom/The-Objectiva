"""Step 6.7f: joint ruler bounds and prospective evidence safeguards.

New helpers remain separate from accepted qualification and historical
artifacts. No empirical inference, registration, or execution is enabled.
"""
from collections import Counter
from dataclasses import asdict, dataclass
from fractions import Fraction as Q
import hashlib
import math
from pathlib import Path

from experiments import claim005_feasibility as s
from experiments import claim005_displacement as d
from experiments import claim005_onset as o
from experiments import claim005_force_design as f
from experiments import claim005_pilot as p
from experiments import claim005_qualification as q

BASE="1f42bc9959088cbd87c8e53c5b94c5d2f5bbb65f"


def _fixed_bound(raw,coeff,a):
    lo=hi=Q(0)
    for k,c in coeff.items():
        l,h=s.log_bounds(raw[k]-a)
        lo+=min(c*l,c*h); hi+=max(c*l,c*h)
    return lo,hi


def _curve_cell(raw,coeff,left,right):
    """Taylor enclosure retaining the complete contrast at the midpoint."""
    mid=(left+right)/2; h=(right-left)/2
    lo,hi=_fixed_bound(raw,coeff,mid)
    deriv=-sum((c/(raw[k]-mid) for k,c in coeff.items()),Q(0))
    second_lo=second_hi=Q(0)
    for k,c in coeff.items():
        a=-c/(raw[k]-left)**2; b=-c/(raw[k]-right)**2
        second_lo+=min(a,b);second_hi+=max(a,b)
    error=abs(deriv)*h+max(abs(second_lo),abs(second_hi))*h*h/2
    return lo-error,hi+error,lo,hi


def tight_ruler(raw,box,coefficients,*,floor,dt,subdivisions=32):
    """Conditional simultaneous enclosure, fixed-a monotonic raw endpoints.

    Compute complete lower/upper contrast curves for each anchor a.
    Bound each cell with exact rational midpoint derivatives and a
    second-derivative remainder. Sampling the curve supplies witnessed
    inner extrema bounds, not a proof that extrema are at the samples.
    """
    input_dt=dt
    dt=s._fraction(input_dt)
    if dt<=0 or not 0<floor<1 or type(subdivisions) is not int or not 1<=subdivisions<=256:
        raise ValueError("invalid ruler design")
    if not raw or not set(coefficients)<=set(raw):
        raise ValueError("missing contrast readout")
    coeff={k:Q(c) for k,c in coefficients.items() if c}
    if sum(coeff.values())!=0:
        raise ValueError("contrast must cancel common span")
    for iv in raw.values():box.validate_readout(iv,floor)
    low={k:s._fraction(raw[k].lo if c>0 else raw[k].hi) for k,c in coeff.items()}
    high={k:s._fraction(raw[k].hi if c>0 else raw[k].lo) for k,c in coeff.items()}
    a,b=map(s._fraction,(box.absent.lo,box.absent.hi))
    if a==b:subdivisions=1
    outer_lo=[];outer_hi=[];witness_lo=[];witness_hi=[]
    for i in range(subdivisions):
        left=a+(b-a)*i/subdivisions;right=a+(b-a)*(i+1)/subdivisions
        l,_,_,wl=_curve_cell(low,coeff,left,right)
        _,u,wu,_=_curve_cell(high,coeff,left,right)
        outer_lo.append(l);outer_hi.append(u)
        witness_lo.append(wl);witness_hi.append(wu)
    # Also sample both anchor endpoints, with conservative inner bounds.
    for x in (a,b):
        witness_lo.append(_fixed_bound(low,coeff,x)[1])
        witness_hi.append(_fixed_bound(high,coeff,x)[0])
    l,u=min(outer_lo)/dt,max(outer_hi)/dt
    # Previous helper is another valid enclosure; intersection cannot
    # enlarge it provided both paths use the same exact time step.
    # Keep the supplied int/float instead of coercing an exact int to float.
    old=s.joint_log_contrast(raw,box,coeff,floor=floor,dt=input_dt,subdivisions=8)
    l=max(l,s._fraction(old.lo));u=min(u,s._fraction(old.hi))
    lo_w=min(witness_lo)/dt;hi_w=max(witness_hi)/dt
    if l>u:raise ArithmeticError("inconsistent independent enclosures")
    enclosure=s._out(l,u)
    # The reported excess must bound the excess of the returned binary64
    # interval, including its final outward rounding.
    returned_lo,returned_hi=Q(enclosure.lo),Q(enclosure.hi)
    return {"interval":enclosure,
            "lower_excess_upper_bound":s._out(0,max(Q(0),lo_w-returned_lo)).hi,
            "upper_excess_upper_bound":s._out(0,max(Q(0),returned_hi-hi_w)).hi,
            "subdivisions":subdivisions,"coverage":None}


def _hex(value):
    if not isinstance(value,str) or len(value)!=64 or any(c not in "0123456789abcdef" for c in value):
        raise ValueError("expected canonical SHA-256")
    return value


def onset_frame(expected_ids,calibration_roster,*,fit_sha256,resampling_spec_sha256):
    """Bind the full sampling frame, not merely sampled members."""
    ids=sorted(p._expected_roster(expected_ids));roster=sorted(p._expected_roster(calibration_roster))
    if any(not isinstance(x,str) or not x for x in ids) or any(not isinstance(x,str) or not x.startswith("calibration:") for x in roster):
        raise ValueError("invalid calibration frame")
    body={"expected_draw_ids":ids,"calibration_roster":roster,
          "fit_sha256":_hex(fit_sha256),"resampling_spec_sha256":_hex(resampling_spec_sha256)}
    return {**body,"sha256":q.digest(body)}


def bound_onsets(preparations,records,frame,*,expected_frame_sha256):
    """Reconcile against a prospectively supplied frame digest; not fit authentication."""
    rebuilt=onset_frame(frame["expected_draw_ids"],frame["calibration_roster"],
                       fit_sha256=frame["fit_sha256"],resampling_spec_sha256=frame["resampling_spec_sha256"])
    if q.digest(frame)!=q.digest(rebuilt) or rebuilt["sha256"]!=_hex(expected_frame_sha256):
        raise ValueError("onset frame mismatch")
    preparations=tuple(preparations);records=tuple(records)
    draws,_=o.reconcile_onsets(preparations,records,expected_ids=rebuilt["expected_draw_ids"],
                               calibration_roster=rebuilt["calibration_roster"])
    paired=sorted(zip(preparations,draws),key=lambda pair:pair[0].draw_id)
    body={"frame":rebuilt,"preparation_sha256":[q.digest(asdict(x)) for x,_ in paired],
          "onsets":sorted(records,key=lambda r:r["draw_id"])}
    return [draw for _,draw in paired],q.digest(body)


def bound_deadline(result,preparations,records,frame,initial_upper,schedule,*,
                   expected_frame_sha256,force_verification_sha256):
    draws,lineage=bound_onsets(preparations,records,frame,expected_frame_sha256=expected_frame_sha256)
    result=f.qualified_high_force(result,draws,initial_upper,schedule,force_verification_sha256=force_verification_sha256)
    body={"status":"POINT_ONLY","fixture_decision":result,"frame_sha256":expected_frame_sha256,
          "onset_inventory_sha256":lineage,"scope":"consistency only; fit coverage unregistered"}
    return {**body,"sha256":q.digest(body)}


@dataclass(frozen=True)
class BlockSummary:
    block_id:str
    assignment_sha256:str
    evidence_sha256:str
    interval:q.Interval


def block_frame(assignments,contrast_sha256,*,design):
    """Prospective one-row-per-independent-block assignment inventory."""
    if not isinstance(assignments,dict) or not assignments or any(not isinstance(k,str) or not k for k in assignments):
        raise ValueError("invalid independent block frame")
    for value in assignments.values():_hex(value)
    if len(set(assignments.values()))!=len(assignments):
        raise ValueError("duplicate assignment identity")
    if not isinstance(design,dict) or set(design)!={"lo","hi","null","delta","tail","stakes"}:
        raise ValueError("missing prospective test specification")
    lo,hi,null,delta=map(s._fraction,(design["lo"],design["hi"],design["null"],design["delta"]))
    stakes=tuple(s._fraction(w) for w in design["stakes"])
    if (not lo<null<hi or not 0<delta<1 or design["tail"] not in ("above","below")
            or not stakes or len(set(stakes))!=len(stakes) or any(not 0<w<=1 for w in stakes)):
        raise ValueError("invalid prospective test specification")
    body={"assignments":dict(sorted(assignments.items())),"contrast_sha256":_hex(contrast_sha256),
          "design":{**design,"stakes":list(design["stakes"])}}
    return {**body,"sha256":q.digest(body)}


def reconcile_blocks(rows,frame,*,expected_frame_sha256):
    expected=block_frame(frame["assignments"],frame["contrast_sha256"],design=frame["design"])
    if q.digest(expected)!=q.digest(frame) or expected["sha256"]!=_hex(expected_frame_sha256):
        raise ValueError("block frame mismatch")
    got={};evidence=set()
    for r in rows:
        if (not isinstance(r,BlockSummary) or r.block_id in got
                or r.block_id not in expected["assignments"]
                or r.assignment_sha256!=expected["assignments"][r.block_id]
                or not isinstance(r.interval,q.Interval)):
            raise ValueError("invalid block contribution")
        if _hex(r.evidence_sha256) in evidence:raise ValueError("reused block evidence")
        evidence.add(r.evidence_sha256);got[r.block_id]=r
    if set(got)!=set(expected["assignments"]):raise ValueError("missing assigned block")
    order=[got[k] for k in sorted(got)]
    return [r.interval for r in order],q.digest({"frame":expected,"rows":[asdict(r) for r in order]})


def fractional_product(rows,lo,hi,null,delta,*,tail,stakes):
    """Fixed equal-weight mixture of products with predeclared fractions.

    A factor is 1-w+w*F where F is the old nonnegative factor and
    0 < w <= 1. Each product is an e-value under independent bounded
    blocks of appropriate mean; so is their fixed mixture. Not adopted.
    """
    lo,hi,null,delta=map(s._fraction,(lo,hi,null,delta))
    weights=tuple(Q(w) for w in stakes);rows=tuple(rows)
    if (not rows or not weights or len(set(weights))!=len(weights)
            or any(not 0<w<=1 for w in weights)
            or not lo<null<hi or not 0<delta<1 or tail not in ("above","below")):
        raise ValueError("invalid fractional proof fixture")
    factors=[]
    for r in rows:
        a,b=map(s._fraction,(r.lo,r.hi))
        if not lo<=a<=b<=hi:raise ValueError("outside fixed support")
        factors.append((a-lo)/(null-lo) if tail=="above" else (hi-b)/(hi-null))
    values=[]
    for w in weights:
        score=Q(1)
        for factor,n in Counter(factors).items():
            score*=(1-w+w*factor)**n
        values.append(score)
    return sum(values,Q(0))*delta>=len(values)


def block_product(rows,frame,*,expected_frame_sha256):
    """POINT_ONLY candidate: frozen roster enforced, independence not authenticated."""
    iv,lineage=reconcile_blocks(rows,frame,expected_frame_sha256=expected_frame_sha256)
    design=frame["design"]
    candidate=fractional_product(iv,design["lo"],design["hi"],design["null"],design["delta"],
                                 tail=design["tail"],stakes=design["stakes"])
    body={"status":"POINT_ONLY","candidate_rejects":candidate,
          "frame_sha256":expected_frame_sha256,"evidence_sha256":lineage,
          "n":len(iv),"scope":"arithmetic only; raw contrast and true independence not authenticated"}
    return {**body,"sha256":q.digest(body)}


def balanced_growth(radius,tol,noise,delta,stake):
    """Illustrative balanced two-point log growth, not a power calculation.

    True residual +/- noise, equally many independent values. The
    fixed interior null +/-tol has symmetric growth. No data-dependent
    fraction or sample allocation follows.
    """
    R,tol,noise,delta,stake=map(s._fraction,(radius,tol,noise,delta,stake))
    if not 0<tol<R or not 0<=noise<=R or not 0<delta<1 or not 0<stake<=1:
        raise ValueError("invalid noise sensitivity")
    factors=[1-stake+stake*(R+x)/(R-tol) for x in (-noise,noise)]
    pair=factors[0]*factors[1]
    if pair<=1:
        return {"positive_growth":False,"balanced_blocks":None}
    # Exact rational log interval. Use conservative growth lower bound
    # and upper log threshold to find a sufficient even balanced count.
    rate_lo,rate_hi=s.log_bounds(pair)
    threshold=s.log_bounds(1/delta)[1]
    if rate_lo<=0:raise ArithmeticError("insufficient log enclosure")
    return {"positive_growth":True,"balanced_blocks":2*math.ceil(threshold/rate_lo),
            "log_growth_per_block":float((rate_lo+rate_hi)/4)}


def mixture_power(n,radius,mean,noise,tolerance,delta,stakes):
    """Exact binomial fixture on stated decimal synthetic points.
    
    The comparison uses exact decimal fractions, not binary64 readouts.
    The error allocation is the exact fraction represented by delta.
    """
    for x in (radius,mean,noise,tolerance,delta):q._finite(x)
    R,mu,noise,tol=map(lambda x:Q(str(x)),(radius,mean,noise,tolerance))
    delta=s._fraction(delta)
    weights=tuple(s._fraction(w) for w in stakes)
    if (type(n) is not int or not 1<=n<=4096 or not 0<tol<R or not 0<delta<1
            or not 0<noise or not -R<=mu-noise<mu+noise<=R
            or not weights or len(set(weights))!=len(weights) or any(not 0<w<=1 for w in weights)):
        raise ValueError("invalid synthetic mixture power")
    def test(k,tail):
        null=-tol if tail=="above" else tol
        def factor(x):return (x+R)/(null+R) if tail=="above" else (R-x)/(R-null)
        a,b=factor(mu-noise),factor(mu+noise)
        score=sum(((1-w+w*a)**(n-k)*(1-w+w*b)**k for w in weights),Q(0))
        return score*delta>=len(weights)
    def first(predicate):
        left,right=0,n+1
        while left<right:
            m=(left+right)//2
            if predicate(m):right=m
            else:left=m+1
        return left
    lo=first(lambda k:test(k,"above"))
    hi=first(lambda k:not test(k,"below"))-1
    weight=1;mass=0
    for k in range(n+1):
        if lo<=k<=hi:mass+=weight
        if k<n:weight=weight*(n-k)//(k+1)
    return {"illustrative_blocks":n,"radius":radius,"mean":mean,"noise":float(noise),
            "tolerance":tolerance,"per_tail_error":float(delta),"stakes":list(stakes),
            "accepted_count_interval":[lo,hi] if lo<=hi else None,
            "accepted_binomial_mass_numerator":str(mass),"denominator_power_of_two":n,
            "probability":float(Q(mass,2**n)),"population_support_established":False}


def build_report():
    H=("h0","h1","h2");floor=.05;dt=.01
    # Use accepted anchor fixture's population-mean rectangle as a
    # synthetic ruler only. The prepared values obey the entire box.
    anchors=s.anchor_mean_boxes(
        [(f"ruler_fit:{i}",.10+(-1 if i%2 else 1)*.05,.90+(-1 if i%2 else 1)*.05,
          .10+(-1 if i%2 else 1)*.05,.90+(-1 if i%2 else 1)*.05) for i in range(1024)],
        [f"ruler_fit:{i}" for i in range(1024)],alpha=.01)
    box=s.AffineBox(q.Interval(**anchors["boxes"]["E"]["absent"]),
                    q.Interval(**anchors["boxes"]["E"]["established"]))
    ruler=[]
    for E in (.30,.75):
        for u in (.3,1.4,4.):
            raw={(h,v):q.Interval(r,r) for h in H for v in (0.,1.,u)
                 for r in (.1+.8*E*math.exp(-v*dt),)}
            c=s.contrast(H,H[0],u)
            old=s.joint_log_contrast(raw,box,c,floor=floor,dt=dt,subdivisions=8)
            new=tight_ruler(raw,box,c,floor=floor,dt=dt,subdivisions=32)
            ruler.append({"sham_E_at_nominal_ruler":E,"dose":u,"old":asdict(old),
                          "new":{**new,"interval":asdict(new["interval"])}})
    shape=d.BoundShape(len(p.vocabulary()))
    # Hypothetical envelope, not a bound on actual prepared weights.
    realistic={k:(8. if k.endswith(".g") else .5 if k.endswith(".b") else 3.)
               for k in d.roster(shape)}
    tiny=dict.fromkeys(realistic,.01)
    disp=[]
    for label,cap in (("illustrative_norm_scale",realistic),("artificial_tiny_tensors",tiny)):
        for u in (.3,1.,4.,16.):
            bound=d.conditional_gap(shape,cap,.001,u)
            disp.append({"hypothetical_envelope":label,"dose":u,"learning_rate":.001,**bound,
                         "population_cap_established":False})
    R=s.support_radius(s.contrast(H,H[0],.3),floor,dt);delta=.05/(2*1110)
    growth=[{"stake":stake,"balanced_noise":noise,**balanced_growth(R,.05,noise,delta,stake)}
            for stake in (1.,.5,.25,.125) for noise in (0.,1.,2.,4.,6.,8.)]
    relative=[{"hypothetical_kappa_lower":k,"fixed_tolerance":min(.05,.1*k*.3),
               "ideal_zero_noise_absolute_and_relative_blocks":s._ideal_product_n(R,min(.05,.1*k*.3),delta)}
              for k in (2.,1.,.5)]
    target=[]
    for k in (2.,1.,.5):
        tol=min(.05,.1*k*.3)
        # Retain original allocated tail error; no multiplicity reduction adopted.
        Rneeded=tol/(-math.expm1(math.log(delta)/10000))
        target.append({"hypothetical_kappa_lower":k,"illustrative_blocks":10000,
                       "raw_gap_cap_at_minimum_span":floor*.25*math.expm1(dt*Rneeded/1.3),
                       "established":False})
    root=Path(__file__).parent
    body={"schema":"claim005-refinement-v1","baseline":BASE,"mode":"CONSTRUCTION_ONLY",
          "status":"POWER_NOT_ESTABLISHED","empirical_execution_authorized":False,
          "actual_registered_n":None,"product_method_adopted":False,"measurement_uncertainty_registered":False,
          "source_sha256":{name:hashlib.sha256((root/name).read_bytes()).hexdigest()
                           for name in ("claim005_refinement.py","claim005_displacement.py","claim005_decoder.py",
                                        "claim005_feasibility.py","claim005_onset.py","claim005_force_design.py",
                                        "claim005_trainer.py")},
          "conditional_ruler":ruler,"conditional_displacement":disp,
          "hypothetical_norm_caps":{"illustrative_norm_scale":realistic,"artificial_tiny_tensors":tiny},
          "balanced_noise_growth_not_power":growth,
          "single_contrast_synthetic_power":[
              mixture_power(4096,radius,mu,noise,.05,delta,stakes)
              for radius,noise in ((2.,.125),(2.,1.5),(20.,1.),(360.,6.))
              for mu in (0.,.075) for stakes in ((1.,),(1.,.5,.25,.125))],
          "relative_tolerance_sensitivity":relative,
          "support_requirements_not_sample_recommendations":target,
          "limitations":["No registered prepared-weight population cap or real readout noise.",
                         "Real-arithmetic decoder bounds do not enclose float32 training or readout.",
                         "Prospective block/frame wrapper verifies consistency, not authentication or true independence.",
                         "Product mixtures remain candidates; no change of gate, tolerance, or tail allocation."]}
    return {**body,"sha256":q.digest(body)}


if __name__=="__main__":
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out",required=True)
    q.write_report(ap.parse_args().out,build_report())
