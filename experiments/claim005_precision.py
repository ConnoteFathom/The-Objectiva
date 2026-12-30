"""R36-07: conditional complete force-gate precision arithmetic.

The existing mean estimand, margins, family and concentration form are held
fixed. No interval estimator, range replacement, model or n is adopted.
"""
from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path

from experiments import claim005_bounded_architecture as a
from experiments import claim005_feasibility as s
from experiments import claim005_force_design as f
from experiments import claim005_trainer as t


def curvature_radius(unit_logit_cap,dose,span_floor,dt):
    """Exact rational interpolation remainder for a fixed linear-head bank.

    r(v) is the mean of sigmoids with logits affine in dose v and slope
    <= unit_logit_cap in magnitude. On the *whole* segment 0..max(1,u),
    assume r(v)-absent >= span_floor > 0. Then |r'|<=d/4,
    |r''|<=d^2/4. For F=log(r-absent), |F''|<=M below.
    Bounds |D_h(u)-u D_h(1)|, not the full pooled contrast.
    """
    d,u,l,dt=map(a.q,(unit_logit_cap,dose,span_floor,dt))
    if d<0 or u<=0 or l<=0 or dt<=0:
        raise ValueError("invalid conditional curvature premises")
    M=d*d/(4*l)+d*d/(16*l*l)
    return M*u*abs(u-1)/(2*dt)


def fixed_family(histories,positive,candidates,prefix_count):
    return 2*candidates*prefix_count*(1+histories+histories*(histories-1)//2+2*histories*positive)


def radius(n,width,sd,family,alpha=.05):
    if n<2 or width<0 or sd<0 or family<1 or not 0<alpha<1:
        raise ValueError("invalid precision scenario")
    x=math.log(4*family/alpha)
    return math.sqrt(2*sd*sd*x/n)+7*width*x/(3*(n-1))


def gate_margins(n,prefix,family,support,kappa,sd,halfwidth,direct_sd,direct_upper):
    """Arithmetic at specified endpoint means/SDs; NOT a simulated pass rate.

    Hypothesize all endpoint summaries fit their supplied fixed ranges.
    K and every history have lower mean >= kappa-halfwidth; paired and
    residual endpoint means lie within +/- halfwidth; direct-C upper
    mean <= direct_upper. These are assumptions, not inferred from a run.
    """
    one=support["unit"]
    k_lower=kappa-halfwidth-radius(n,2*one,sd,family)
    equivalence=.1*max(0.,k_lower)
    margins={"positive_conversion":k_lower,
             "history_equivalence":equivalence-halfwidth-radius(n,2*support["history"],sd,family),
             "direct_C":.05-direct_upper-radius(n,1.,direct_sd,family)}
    for u in prefix:
        if u>0:
            margins[f"residual_{u}"]=min(.05,equivalence*u)-halfwidth-radius(
                n,2*support["residual"][u],sd,family)
    return margins


def required_n(prefix,family,support,kappa,sd,halfwidth,direct_sd,direct_upper,limit=10**9):
    def m(n):
        return gate_margins(n,prefix,family,support,kappa,sd,halfwidth,direct_sd,direct_upper)
    def good(n):
        r=m(n)
        return r["positive_conversion"]>0 and all(v>=0 for v in r.values())
    hi=2
    while hi<limit and not good(hi):
        hi=min(2*hi,limit)
    if not good(hi):
        return {"n":None,"limiting_margin_at_cap":min(m(hi).items(),key=lambda kv:kv[1]),
                "search_cap":limit}
    lo=1
    while hi-lo>1:
        mid=(hi+lo)//2
        if good(mid):hi=mid
        else:lo=mid
    return {"n":hi,"limiting_margin":min(m(hi).items(),key=lambda kv:kv[1]),
            "previous_limiting_margin":min(m(hi-1).items(),key=lambda kv:kv[1]) if hi>2 else None}


def supports(kind, prefix, histories, *, lr=.001, absent=.10, span=.25, floor=.05, dt=.01):
    H=len(histories)
    B=s.log_bounds(1/Q(floor))[1]/Q(dt)
    # Strictly hypothetical frame: same as Step 6.7g artificial illustration.
    g=lambda u: 2*Q(lr)*Q(u)*Q(5,4)
    if kind=="projected_nonlinear":
        g=lambda u:a.nonlinear_logit_gap(lr,u,Q(5,4),2,Q(1,2),Q(1,2))
    def rate(u):
        return min(B,a.log_rate_cap(g(u),absent,span,floor,dt))
    one=B if kind in ("original_box","merged_box") else rate(1)
    pairs=2*one
    res={}
    dose_rates={}
    for u in prefix:
        if u<=0:continue
        dose_rates[u]=s._out(0,B if kind in ("original_box","merged_box") else rate(u)).hi
        if kind=="original_box":
            r=(1+Q(u))*B
        elif kind=="merged_box":
            r=Q(s.support_radius(s.contrast(histories,histories[0],u),floor,dt))
        else:
            r=rate(u)+Q(u)*one
            if kind=="linear_curvature":
                # D_h(1)-K = sum_{j != h} (D_h(1)-D_j(1))/H
                r=min(r,curvature_radius(g(1),u,Q(span)*Q(floor),dt)
                         +Q(u)*Q(H-1,H)*2*one)
        res[u]=s._out(0,r).hi
    return {"unit":s._out(0,one).hi,"history":s._out(0,pairs).hi,"residual":res,"dose_rate":dose_rates}


def build_report():
    plan=t.plan(dict.fromkeys(t.STAGES,1))
    histories=tuple(h["id"] for h in plan["histories"])
    prefixes=f._prefixes(plan["doses"])
    scenarios=[]
    # These numbers are illustrative feasibility inputs, not noise estimates.
    for name,sd,w,cs,cu in (("zero_uncertainty",0.,0.,0.,0.),
                             ("small_endpoint_uncertainty",.01,.005,.005,.005),
                             ("larger_endpoint_uncertainty",.05,.02,.01,.02)):
        scenarios.append({"name":name,"rate_endpoint_sd":sd,"rate_endpoint_mean_slack":w,
                          "direct_C_endpoint_sd":cs,"direct_C_upper_mean":cu})
    rows=[]
    support_rows=[]
    work=s.work_inventory()
    for prefix in prefixes:
        for kind in ("original_box","merged_box","linear_triangle","linear_curvature","projected_nonlinear"):
            for absent in (.10,0.) if kind.startswith("linear") else (.10,):
                support=supports(kind,prefix,histories,absent=absent)
                support_id=len(support_rows)
                support_rows.append({"id":support_id,"architecture_support":kind,"absent_anchor_upper":absent,
                                     "prefix_max_dose":max(prefix),"support":support})
                for kappa in (.05,.1,.2,.5,1.,2.):
                    for ss in scenarios:
                        out={}
                        possible=all(kappa*u<=v for u,v in support["dose_rate"].items())
                        for stage,candidates in (("selection",len(plan["rates"])),("verification",1)):
                            family=fixed_family(len(histories),len(prefix)-1,candidates,len(prefixes))
                            result=required_n(prefix,family,support,kappa,ss["rate_endpoint_sd"],
                                ss["rate_endpoint_mean_slack"],ss["direct_C_endpoint_sd"],ss["direct_C_upper_mean"]) if possible else {"n":None,"reason":"exact mean dose proportionality incompatible with stipulated support"}
                            out[stage]=[family,result["n"],result.get("limiting_margin",result.get("limiting_margin_at_cap",result.get("reason")))]
                        rows.append([support_id,kappa,ss["name"],possible,out["selection"],out["verification"]])
    root=Path(__file__).parent
    return {"schema":"claim005-precision-v1","status":"POWER_NOT_ESTABLISHED",
            "claim005":"PROPOSED","R36-07":"OPEN","mode":"DESIGN_ONLY",
            "empirical_execution_authorized":False,"registered_n":None,
            "method_adopted":False,"support_certified":False,"population_estimand_changed":False,
            "settings":{"lr":.001,"span_lower":.25,"floor":.05,"dt":.01,"histories":histories,
                        "dose_prefixes":prefixes,"rate_candidates":plan["rates"]},
            "scenarios":scenarios,"supports":support_rows,"rows":rows,
            "row_columns":["support_id","hypothetical_kappa","scenario","exact_proportional_means_possible_by_each_dose_cap","selection","verification"],
            "cohort_columns":["family","n_arithmetic_only","limiting_margin_or_reason"],
            "original_decoder_work_per_block_scale_only":work,
            "scope":"arithmetic margins at stipulated endpoint means, variances and population supports; not power or resource authorization",
            "source_sha256":{str(p.relative_to(root.parent)):hashlib.sha256(p.read_bytes()).hexdigest()
               for p in (Path(__file__),root/"claim005_bounded_architecture.py",
                         root/"claim005_feasibility.py",root/"claim005_force_design.py",root/"claim005_trainer.py")}}


if __name__=="__main__":
    print(json.dumps(build_report(),sort_keys=True,separators=(",",":")))
