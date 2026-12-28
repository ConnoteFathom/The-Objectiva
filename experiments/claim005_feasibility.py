"""Step 6.7e: conditional paired uncertainty and statistical feasibility.

No trainer, collection, registered interval estimator or empirical decision.
The accepted qualification gate remains unchanged. All examples are synthetic.
"""
from collections import Counter
from dataclasses import asdict, dataclass
from fractions import Fraction
import hashlib
import math
from pathlib import Path

from experiments import claim005_force_design as f
from experiments import claim005_pilot as p
from experiments import claim005_qualification as q
from experiments import claim005_trainer as t

BASE = "683ce79df5cd911c07ca11ccf7f32a081b05d184"


def _fraction(x):
    q._finite(x)
    return Fraction(x)


def _atanh_bounds(ratio):
    """Exact rational log bounds for 1 <= ratio <= 2."""
    if not 1 <= ratio <= 2:
        raise ValueError("log reduction failed")
    z = (ratio - 1) / (ratio + 1)
    power = z
    total = Fraction(0)
    for j in range(32):
        total += power / (2*j+1)
        power *= z*z
    return 2*total, 2*(total + power/(65*(1-z*z)))


_LOG2 = _atanh_bounds(Fraction(2))


def log_bounds(ratio):
    """Range-reduced exact rational enclosure, no library-log error."""
    ratio = Fraction(ratio)
    if ratio <= 0:
        raise ValueError("positive log input required")
    if ratio < 1:
        lo, hi = log_bounds(1/ratio)
        return -hi, -lo
    k = 0
    while ratio > 2:
        ratio /= 2
        k += 1
    lo, hi = _atanh_bounds(ratio)
    return lo+k*_LOG2[0], hi+k*_LOG2[1]


def _out(lo, hi):
    """Convert rational endpoints outward to a binary64 interval."""
    a,b = float(lo),float(hi)
    if Fraction(a)>lo:
        a=math.nextafter(a,-math.inf)
    if Fraction(b)<hi:
        b=math.nextafter(b,math.inf)
    return q.Interval(a,b)


def contrast(histories, history=None, dose=None, *, other=None):
    """Canonical log-E coefficients for existing mean-residual estimands.

    Keys are (history, raw dose). Pool uses all histories' u=1 within
    a block. Supply history+dose for residual D_h(u)-u*K; history+other
    for paired history difference; no history for pooled K.
    """
    histories=tuple(sorted(p._expected_roster(histories)))
    if history is not None and history not in histories:
        raise ValueError("unknown history")
    c=Counter()
    def add(h,u,w):
        if _fraction(u)<=0:
            raise ValueError("positive dose required")
        c[h,0.]+=w
        c[h,u]-=w
    if history is None:
        if dose is not None or other is not None:
            raise ValueError("invalid pool request")
        for h in histories:
            add(h,1.,Fraction(1,len(histories)))
    elif other is not None:
        if dose is not None or other not in histories or other==history:
            raise ValueError("invalid paired history request")
        add(history,1.,Fraction(1))
        add(other,1.,Fraction(-1))
    else:
        u=_fraction(dose)
        add(history,dose,Fraction(1))
        for h in histories:
            add(h,1.,-u/len(histories))
    return {key:v for key,v in sorted(c.items()) if v}


def support_radius(coefficients,floor,dt):
    """Proved box support for the *same* linear log contrast.

    For log E in [log(floor),0] and coefficients summing to 0,
    each endpoint magnitude is at most sum(c_positive)*(-log floor)/dt.
    Algebra combines repeated sham/u=1 observations before taking ranges.
    This is not a bound inferred from the observed sample.
    """
    floor,dt=_fraction(floor),_fraction(dt)
    if not 0<floor<1 or dt<=0 or sum(coefficients.values())!=0:
        raise ValueError("invalid fixed contrast range")
    mass=sum((v for v in coefficients.values() if v>0),Fraction(0))
    upper=log_bounds(1/floor)[1]*mass/dt
    return _out(0,upper).hi


@dataclass(frozen=True)
class AffineBox:
    """Shared anchor rectangle, not a confidence statement."""
    absent:q.Interval
    established:q.Interval

    def __post_init__(self):
        self.absent.unit();self.established.unit()
        if _fraction(self.established.lo)-_fraction(self.absent.hi)<Fraction(1,4):
            raise ValueError("anchor uncertainty does not establish minimum span")

    def validate_readout(self,raw,floor=0.):
        raw.unit()
        floor=_fraction(floor)
        if not 0<=floor<=1:
            raise ValueError("invalid floor")
        # Across the entire simultaneous box, E=(raw-a)/(b-a) must
        # stay in [floor,1]; no out-of-domain combinations are discarded.
        if (_fraction(raw.lo)<(1-floor)*_fraction(self.absent.hi)+floor*_fraction(self.established.hi)
            or _fraction(raw.hi)>_fraction(self.established.lo)):
            raise ValueError("readout box does not establish floor/unit scale")

    def normalized(self,raw,floor=0.):
        self.validate_readout(raw,floor)
        lo=(_fraction(raw.lo)-_fraction(self.absent.hi))/(_fraction(self.established.hi)-_fraction(self.absent.hi))
        hi=(_fraction(raw.hi)-_fraction(self.absent.lo))/(_fraction(self.established.lo)-_fraction(self.absent.lo))
        return _out(lo,hi)


def _pairs(coefficients):
    """Deterministic positive/negative transport; exact coefficient reuse."""
    if sum(coefficients.values())!=0:
        raise ValueError("contrast must cancel common span")
    pos=[[k,v] for k,v in sorted(coefficients.items()) if v>0]
    neg=[[k,-v] for k,v in sorted(coefficients.items()) if v<0]
    result=[]
    i=j=0
    while i<len(pos) and j<len(neg):
        weight=min(pos[i][1],neg[j][1])
        result.append((pos[i][0],neg[j][0],weight))
        pos[i][1]-=weight;neg[j][1]-=weight
        if pos[i][1]==0:i+=1
        if neg[j][1]==0:j+=1
    return result


def joint_log_contrast(raw,box,coefficients,*,floor,dt,subdivisions=8):
    """Conditional joint within-block ratio enclosure on a shared ruler.

    Every supplied raw interval is checked. A full archive/assignment
    reconciliation and joint coverage are separate obligations. Other than
    the common ruler and reused observations, raw errors may vary freely.
    Common span cancels exactly; common absent endpoint remains shared.
    """
    dt=_fraction(dt)
    if dt<=0 or not 0<floor<1 or type(subdivisions) is not int or not 1<=subdivisions<=64:
        raise ValueError("invalid contrast design")
    if not set(coefficients)<=set(raw) or not raw:
        raise ValueError("missing contrast observation")
    for r in raw.values():
        box.validate_readout(r,floor)
    pairs=_pairs(coefficients)
    if not pairs:
        return q.Interval(0.,0.)
    a0,a1=map(_fraction,(box.absent.lo,box.absent.hi))
    if a0==a1:subdivisions=1
    bounds=[]
    for j in range(subdivisions):
        left=a0+(a1-a0)*j/subdivisions
        right=a0+(a1-a0)*(j+1)/subdivisions
        low=high=Fraction(0)
        for pos,neg,w in pairs:
            x,y=raw[pos],raw[neg]
            # (p-a)/(q-a) monotone in a for fixed p,q, so its
            # extreme values over the box occur at these corners.
            lower=min((_fraction(x.lo)-a)/(_fraction(y.hi)-a) for a in (left,right))
            upper=max((_fraction(x.hi)-a)/(_fraction(y.lo)-a) for a in (left,right))
            low+=w*log_bounds(lower)[0]
            high+=w*log_bounds(upper)[1]
        bounds.append((low/dt,high/dt))
    return _out(min(x[0] for x in bounds),max(x[1] for x in bounds))


def joint_direct_c(sham,dose,box):
    """Absolute direct C difference; common absent cancels, span remains."""
    box.validate_readout(sham);box.validate_readout(dose)
    lo=_fraction(dose.lo)-_fraction(sham.hi)
    hi=_fraction(dose.hi)-_fraction(sham.lo)
    magnitude_lo=Fraction(0) if lo<=0<=hi else min(abs(lo),abs(hi))
    magnitude_hi=max(abs(lo),abs(hi))
    span_lo=_fraction(box.established.lo)-_fraction(box.absent.hi)
    span_hi=_fraction(box.established.hi)-_fraction(box.absent.lo)
    return _out(magnitude_lo/span_hi,magnitude_hi/span_lo)


def anchor_mean_boxes(rows,expected_blocks,*,alpha):
    """Candidate simultaneous intervals for four population anchor means.

    Each row is (ruler_fit block ID, C_absent,C_established,E_absent,
    E_established), already reduced from that block's prescribed binary
    anchor cells. Rows are supplied synthetic fixtures, not archive proof.
    Hoeffding needs independent block draws; union over four means needs
    no independence between the same block's endpoints. This candidate
    does not estimate latent readout error or independently certify a ruler.
    """
    alpha=_fraction(alpha)
    if not 0<alpha<1:
        raise ValueError("invalid anchor error budget")
    roster=p._expected_roster(expected_blocks)
    if any(not isinstance(x,str) or not x.startswith("ruler_fit:") for x in roster):
        raise ValueError("wrong anchor cohort")
    seen={}
    for block,*values in rows:
        if block not in roster or block in seen or len(values)!=4:
            raise ValueError("bad anchor observation inventory")
        vals=tuple(map(_fraction,values))
        if any(not 0<=v<=1 for v in vals):
            raise ValueError("anchor outside unit interval")
        seen[block]=vals
    if set(seen)!=roster:
        raise ValueError("missing anchor blocks")
    n=len(seen)
    square=log_bounds(8/alpha)[1]/(2*n)
    # A binary64 radius is accepted only after its exact square covers
    # the rational upper enclosure of the Hoeffding squared radius.
    radius=math.sqrt(float(square))
    while Fraction(radius)**2<square:
        radius=math.nextafter(radius,math.inf)
    radius=Fraction(radius)
    means=[sum((xs[i] for xs in seen.values()),Fraction(0))/n for i in range(4)]
    intervals=[_out(max(Fraction(0),m-radius),min(Fraction(1),m+radius)) for m in means]
    result={"status":"POINT_ONLY","n":n,"family":4,"alpha":float(alpha),
            "intervals":[asdict(iv) for iv in intervals],
            "fit_blocks":sorted(roster),"scope":"candidate population means only; coverage not registered"}
    try:
        result["boxes"]={ch:asdict(AffineBox(intervals[i],intervals[i+1])) for ch,i in (("C",0),("E",2))}
    except ValueError:
        result["boxes"]=None
    return result


def fixed_gap_rate_bound(gap,floor,span,dt):
    """Conditional support certificate *requirement*: a design-wide raw
    sham/dose gap <= gap implies a log-rate magnitude bound. Merely
    observing gaps in calibration does not establish population support.
    """
    gap,floor,span,dt=map(_fraction,(gap,floor,span,dt))
    if not 0<=gap<=1 or not 0<floor<1 or not Fraction(1,4)<=span<=1 or dt<=0:
        raise ValueError("invalid hypothesized support cap")
    return _out(0,log_bounds(1+gap/(floor*span))[1]/dt).hi


def product_mean_rejects(rows,lo,hi,null,delta,*,tail):
    """Exact fixed-null bounded-mean product test (research candidate).

    For lower-tail evidence against mean <= null, product of
    (X-lo)/(null-lo) has expectation <=1 for independent blocks with
    that common mean. Upper-tail uses (hi-X)/(hi-null). Evaluate at
    conservative endpoints of supplied simultaneous intervals. This
    adds no empirical coverage; caller must establish support, independent
    block population, interval coverage, and allocate the error budget.
    Not an authorization or an archive-facing decision.
    """
    lo,hi,null,delta=map(_fraction,(lo,hi,null,delta))
    rows=tuple(rows)
    if not rows or not lo<null<hi or not 0<delta<1 or tail not in ("above","below"):
        raise ValueError("invalid fixed-null design")
    factors=[]
    for r in rows:
        a,b=map(_fraction,(r.lo,r.hi))
        if not lo<=a<=b<=hi:
            raise ValueError("outside proven fixed support")
        factors.append((a-lo)/(null-lo) if tail=="above" else (hi-b)/(hi-null))
    if 0 in factors:
        return False
    score=Fraction(1)
    for factor,n in Counter(factors).items():
        score*=factor**n
    return score*delta>=1


def synthetic_two_point_power(n,radius,mean,noise,tolerance,delta):
    """Exact binomial power for one contrast in an invented two-point law.

    Each independent block is mean +/- noise with probability 1/2.
    Exact fixed-null product comparisons identify the accepted count
    interval using monotonicity. Only the final probability is displayed
    as float. Not joint feature power, an empirical model, or sample n.
    """
    if type(n) is not int or not 1<=n<=4096 or not 0<noise or not 0<tolerance<radius:
        raise ValueError("invalid synthetic power fixture")
    low=mean-noise;high=mean+noise
    if not -radius<=low<high<=radius:
        raise ValueError("synthetic values outside support")
    def reject(k,tail):
        rows=[q.Interval(low,low)]*(n-k)+[q.Interval(high,high)]*k
        null=-tolerance if tail=="above" else tolerance
        return product_mean_rejects(rows,-radius,radius,null,delta,tail=tail)
    # Lower-null rejection increases in k, upper-null rejection decreases.
    def first(predicate):
        left,right=0,n+1
        while left<right:
            mid=(left+right)//2
            if predicate(mid):right=mid
            else:left=mid+1
        return left
    lo=first(lambda k:reject(k,"above"))
    hi=first(lambda k:not reject(k,"below"))-1
    # Enumerate exact binomial weights, not independent treatment rows.
    weight=1;mass=0
    for k in range(n+1):
        if lo<=k<=hi:mass+=weight
        if k<n:weight=weight*(n-k)//(k+1)
    probability=Fraction(mass,2**n)
    return {"illustrative_blocks":n,"hypothesized_support_radius":radius,
            "synthetic_mean":mean,"synthetic_noise":noise,"tolerance":tolerance,
            "per_tail_error":delta,"accepted_count_interval":[lo,hi] if lo<=hi else None,
            "joint_two_tail_probability":float(probability),
            "accepted_binomial_mass_numerator":str(mass),"binomial_denominator_power_of_two":n,
            "support_established":False,"scope":"one synthetic contrast only"}


def _row_range_only(radius,family,n,alpha=.05):
    return 14*radius*math.log(4*family/alpha)/(3*(n-1))


def _minimum_n(radius,family,tol,alpha=.05):
    return math.ceil(14*radius*math.log(4*family/alpha)/(3*tol))+1


def _ideal_product_n(radius,tol,delta):
    # Ideal all-zero outcomes; strictly interior mean equivalence test.
    # No variance assumption or empirical n follows from this calculation.
    if radius<=tol:
        return 1
    return math.ceil(math.log(delta)/math.log1p(-tol/radius))


def work_inventory():
    """Exact operation/record counts under the accepted construction grid.
    Counts describe proposed loops only, not a measured runtime or allocation.
    """
    design=t.plan(dict.fromkeys(t.STAGES,1))
    H=len(design["histories"]);D=len(design["doses"]);R=len(design["rates"])
    prep=t.SCAFFOLD_UPDATES+sum(h["updates"] for h in design["histories"])
    out={}
    for stage,arms,rates in (("selection",1,R),("verification",3,1)):
        branches=H*D*arms*rates
        out[stage]={"branches_per_block":branches,
                    "gradient_evaluations_per_block":prep+2*branches*t.FORCE_UPDATES,
                    "archived_logit_scalars_per_block":branches*(1+t.FORCE_UPDATES)*8*len(p.vocabulary())}
    return out


def build_report():
    floor=.05;dt=.01;alpha=.05;tol=.05;n=65536
    design=t.plan(dict.fromkeys(t.STAGES,1)); histories=[h["id"] for h in design["histories"]]
    D=design["doses"];prefixes=f._prefixes(D)
    B=math.nextafter(-math.log(floor)/dt,math.inf)
    work=work_inventory()
    rows=[]
    for u in (.3,1.4,4.,16.):
        prefix=next(ds for ds in prefixes if u in ds)
        H=len(histories)
        family=2*len(design["rates"])*len(prefixes)*(1+H+H*(H-1)//2+2*H*(len(prefix)-1))
        crude=math.nextafter(B*(1+u),math.inf)
        tight=support_radius(contrast(histories,histories[0],u),floor,dt)
        delta=alpha/(2*family)
        ideal=_ideal_product_n(tight,tol,delta)
        settings=[]
        for size in (256,4096,65536):
            cap=tol/(-math.expm1(math.log(delta)/size))
            # Sufficient *support assumption* for the ideal arithmetic
            # radius, not a measured cap and not sufficient real power.
            eb_cap=3*(size-1)*tol/(14*math.log(4*family/alpha))
            raw_gap=floor*.25*math.expm1(dt*cap/(1+u))
            settings.append({"illustrative_blocks":size,"required_support_radius_at_ideal_product":cap,
                             "required_support_radius_at_zero_variance_bernstein":eb_cap,
                             "illustrative_uniform_raw_gap_cap_at_minimum_span":raw_gap,
                             "qualified_support_established":False})
        rows.append({"dose":u,"selection_family":family,
                     "old_radius_support":crude,"algebraic_radius_support":tight,
                     "old_half_width_at_65536":_row_range_only(crude,family,n),
                     "algebraic_half_width_at_65536":_row_range_only(tight,family,n),
                     "old_necessary_n":_minimum_n(crude,family,tol),
                     "algebraic_necessary_n":_minimum_n(tight,family,tol),
                     "ideal_product_blocks_at_allocated_tail_error":ideal,
                     "selection_gradient_evaluations_at_ideal_product":ideal*work["selection"]["gradient_evaluations_per_block"],
                     "selection_archived_logit_scalars_at_ideal_product":ideal*work["selection"]["archived_logit_scalars_per_block"],
                     "support_sensitivity":settings})
    # Illustrate the shared absent/established ruler effect. No experiment.
    box=AffineBox(q.Interval(.08,.12),q.Interval(.88,.92))
    raw={("h",0.):q.Interval(.7,.7),("h",1.):q.Interval(.694,.694)}
    pair={("h",0.):Fraction(1),("h",1.):Fraction(-1)}
    shared=joint_log_contrast(raw,box,pair,floor=floor,dt=dt)
    sham=box.normalized(raw["h",0.],floor);dose=box.normalized(raw["h",1.],floor)
    independent=_out(log_bounds(_fraction(sham.lo)/_fraction(dose.hi))[0]/_fraction(dt),
                     log_bounds(_fraction(sham.hi)/_fraction(dose.lo))[1]/_fraction(dt))
    root=Path(__file__).parent
    body={"schema":"claim005-statistical-feasibility-v1","baseline":BASE,
          "source_sha256":{name:hashlib.sha256((root/name).read_bytes()).hexdigest()
                           for name in ("claim005_feasibility.py","claim005_onset.py","claim005_force_design.py",
                                        "claim005_trainer.py","claim005_pilot.py","claim005_pilot_design.json")},
          "mode":"CONSTRUCTION_ONLY","status":"POWER_NOT_ESTABLISHED",
          "empirical_execution_authorized":False,"actual_registered_n":None,
          "synthetic_settings":{"floor":floor,"dt":dt,"alpha":alpha,"absolute_tolerance":tol,
                                "history_count":len(histories),"rate_candidates":len(design["rates"])},
          "range_and_ideal_product":rows,"work_inventory":work,
          "shared_ruler_fixture":{"box":asdict(box),"raw":[asdict(x) for x in raw.values()],
                                  "separate_normalized_interval":asdict(independent),
                                  "shared_log_contrast":asdict(shared),"coverage":None},
          "single_contrast_power_sensitivity":[
              synthetic_two_point_power(size,R,mu,.125,tol,alpha/(2*1110))
              for size in (256,4096) for R in (2.,20.,rows[0]["algebraic_radius_support"])
              for mu in (0.,.075)],
          "anchor_mean_fixture":anchor_mean_boxes(
              [(f"ruler_fit:{i}",.10+(-1 if i%2 else 1)*.05,.90+(-1 if i%2 else 1)*.05,
                .10+(-1 if i%2 else 1)*.05,.90+(-1 if i%2 else 1)*.05) for i in range(1024)],
              [f"ruler_fit:{i}" for i in range(1024)],alpha=.01),
          "limitations":["Only zero-variance necessary or ideal fixed-null counts, not power or empirical n.",
                         "Exact algebra tightens support modestly but does not prove a small population gap.",
                         "Shared ruler box is conditional, not registered measurement uncertainty.",
                         "Product test candidate keeps the mean estimand, but does not bypass rare-tail lower bound.",
                         "Existing gate, qualification and collection lock unchanged."]}
    return {**body,"sha256":q.digest(body)}


if __name__=="__main__":
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out",required=True)
    args=ap.parse_args()
    q.write_report(args.out,build_report())
