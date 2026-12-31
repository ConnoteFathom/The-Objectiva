"""Reproducible design-only joint budget and artificial comparison fixtures."""
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

from experiments import claim005_joint_feasibility as j
from experiments import claim005_reference_policy_report as old


def comparison_fixture(n):
    # Reconstruct a centered artificial Hoeffding box, not a sampled ruler.
    rad=j.fit_radius(n,"hoeffding",Q(1,100))
    box=j.s.AffineBox(j.s._out(Q(1,10)-rad,Q(1,10)+rad),
                      j.s._out(Q(9,10)-rad,Q(9,10)+rad))
    data=old.records()
    result=j.block_reference(data,dict.fromkeys(("C","E"),box))
    result["shortcut"]=j.r.shortcut_reference(old.shortcuts())
    before={**result,"channels":result["legacy_channels"]}
    # Repeated artificial summaries merely exercise the gate arithmetic.
    return {"fit_blocks":n,"reference_failures":len(result["failures"]),
            "comparisons":len(result["shared_comparisons"]),
            "before":j.r._summarize({str(i):before for i in range(128)}),
            "after":j.r._summarize({str(i):result for i in range(128)}),
            "synthetic_repeated_summary_count":128}


def build_report():
    a0,b0=Q(1,10),Q(9,10)
    allocation={"ruler_fit":Q(1,100),"instrument_verify":Q(1,100),
                "force_select":Q(3,200),"force_verify":Q(3,200)}
    n_verify=j.perfect_verification_n(allocation["instrument_verify"])
    rows=[]
    for scatter in (Q(0),Q(1,100),Q(2,100),Q(3,100),Q(4,100)):
        for pair_gap in (Q(0),2*scatter):
            if scatter==0 and pair_gap!=0:continue
            if scatter==0 and any(row["scatter"]==0 for row in rows) and pair_gap==0:continue
            for mode in ("centered","coverage_width"):
                for method,sd in (("hoeffding",0),("bernstein_candidate",0),
                                  ("bernstein_candidate",.01),("bernstein_candidate",.02)):
                    rows.append({"scatter":float(scatter),"raw_pair_gap":float(pair_gap),
                        **j.fit_requirement(a0,b0,scatter,pair_gap,allocation["ruler_fit"],
                                           method,sd,mode=mode)})
    view=[]
    for n in (64,n_verify,128,256):
        view.append({"verification_blocks":n,"whole_block_success_scenarios":{
            str(p):j.all_block_probability(p,n) for p in (1.,.9999,.999,.99,.95)},
            "per_block_success_for_all_90_percent":.9**(1/n)})
    # Same SD, radically different tails. All channels share one artificial
    # perturbation per block. Only the reference/paired arithmetic is modeled.
    cap,_,_=j.maximum_ruler_extent(a0,b0,Q(0),Q(0))
    fixed_R=Q(2,100)
    scatter_room=j.MARGIN*((b0-a0)-2*fixed_R)-fixed_R
    rare_q=Q(1,16) # SD .01 for an equally signed .04 shock occurring with prob 1/16
    tail_example={"fixed_ruler_extent":float(fixed_R),"scatter_room":float(scatter_room),
                  "common_SD":.01,"symmetric_small_shift_all_blocks":1.,
                  "rare_tail_whole_block_probability":float(1-rare_q),
                  "rare_tail_all_blocks":j.all_block_probability(1-rare_q,n_verify),
                  "verification_blocks":n_verify,
                  "scope":"artificial common shifts across the block, other controls stipulated perfect"}
    plan=j.t.plan(dict.fromkeys(j.t.STAGES,1))
    prefixes=j.f._prefixes(plan["doses"])
    prefix=prefixes[0]
    H=len(plan["histories"])
    force=[]
    for scatter,pair_gap in ((Q(0),Q(0)),(Q(1,100),Q(2,100)),(Q(2,100),Q(4,100))):
        R,why,_=j.maximum_ruler_extent(a0,b0,scatter,pair_gap)
        if R<=0:continue
        support=j.force_support(prefix,H,a0+R,b0-a0-2*R,unit_logit_cap=Q(1,400),floor=.05,dt=.01)
        for kappa in (.1,.2,.5,1.,2.):
            sizes={}
            for stage,candidates in (("force_select",len(plan["rates"])),("force_verify",1)):
                family=j.precision.fixed_family(H,len(prefix)-1,candidates,len(prefixes))
                sizes[stage]=j.force_requirement(prefix,family,support,kappa,.01,.005,.005,.005,
                                                  allocation[stage])
            fit={
                method:j.fit_requirement(a0,b0,scatter,pair_gap,allocation["ruler_fit"],method,.02,
                                         mode="coverage_width")["fit_n_arithmetic"]
                for method in ("hoeffding","bernstein_candidate")}
            costs={}
            for method,n_fit in fit.items():
                n_s,n_v=(sizes[name]["n_arithmetic"] for name in ("force_select","force_verify"))
                if None not in (n_fit,n_s,n_v,n_verify):
                    costs[method]=j.original_work(n_fit,n_verify,n_s,n_v)
            force.append({"scatter":float(scatter),"pair_gap":float(pair_gap),
                          "ruler_extent_cap":float(R),"limiting_constraint":why,
                          "kappa":kappa,"support":support,"conditional_counts":sizes,
                          "coverage_width_fit_counts":fit,"joint_arithmetic_available":bool(costs),
                          "original_decoder_schedule_scale":costs})
    root=Path(__file__).parent
    sources=(Path(__file__),root/"claim005_joint_feasibility.py",root/"claim005_reference_policy.py",
             root/"claim005_measurement.py",root/"claim005_population_support.py",
             root/"claim005_feasibility.py",root/"claim005_precision.py",
             root/"claim005_bounded_architecture.py",root/"claim005_force_design.py",
             root/"claim005_trainer.py")
    return {"schema":"claim005-joint-feasibility-v2","base":j.BASE,
            "status":"POWER_NOT_ESTABLISHED","CLAIM-005":"PROPOSED","R36-07":"OPEN",
            "empirical_execution_authorized":False,"registered_n":None,
            "policy_adopted":False,"ruler_adopted":False,"alpha_allocation_adopted":False,
            "population_generation_certified":False,"numerical_backend_certified":False,
            "actual_measurement_coverage_registered":False,
            "comparison_fixtures":[comparison_fixture(n) for n in (3000,8789,8790)],
            "anchor_arithmetic":rows,"zero_scatter_extent_cap":float(cap),
            "whole_block_probability_sensitivity":view,
            "same_SD_tail_counterexample":tail_example,
            "unadopted_alpha_allocation":{k:float(v) for k,v in allocation.items()},
            "existing_perfect_accuracy_minimum":j.perfect_verification_n(.05),
            "hypothetical_perfect_accuracy_minimum":n_verify,
            "force_prefix":prefix,"force_arithmetic":force,
            "historical_initial_report_sha256":hashlib.sha256(
                (root/"claim005_joint_feasibility_initial_report.json").read_bytes()).hexdigest(),
            "force_assumptions":{"unit_logit_cap":.0025,"floor":.05,"dt":.01,
                 "endpoint_sample_sd":.01,"endpoint_mean_slack":.005,
                 "direct_C_endpoint_sd":.005,"direct_C_upper_mean":.005,
                 "numerical_backend_certified":False},
            "work_scope":"original full-grid loop/logit counts only, not runtime or cost of a certified linear architecture",
            "remaining_prerequisites":["prospectively selected preparation population and uniform support",
               "numeric one-step backend correspondence and finite readout coverage",
               "prospectively adopted reference policy, ruler and joint error allocation",
               "measured anchor scatter, whole-block failure rates, force moments and joint power",
               "author-approved resources, sample registration and explicit collection release"],
            "source_sha256":{str(f.relative_to(root.parent)):hashlib.sha256(f.read_bytes()).hexdigest()
                             for f in sources}}


if __name__=="__main__":
    print(json.dumps(build_report(),indent=2,sort_keys=True,allow_nan=False))
