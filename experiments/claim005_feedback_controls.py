"""Step 6.7h: synthetic feedback counterexamples and joint design constraints.

No encoder, empirical fit, power claim, registration or collection.
Numerical toy forecasts are not interval-certified trajectories.
"""
from dataclasses import asdict
from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path

from experiments import claim005_bounded_architecture as b
from experiments import claim005_feasibility as s
from experiments import claim005_pilot as p

BASE="9714c434f6020d80d8891500e03dfbdbf4764c65"


def sigmoid(x):
    if x>=0:
        return 1/(1+math.exp(-x))
    e=math.exp(x)
    return e/(1+e)


def hard_step(state,lr,dose,radius,*,feedback=True):
    """Symmetric two-class head, CE with hard argmax or fixed class-0 target.

    Radius is a cap on the pair-logit, equivalent to a symmetric
    Frobenius-ball projection for the scalar feature 1.
    """
    if (any(not math.isfinite(x) for x in (state,lr,dose,radius))
        or lr<=0 or dose<0 or radius<=0 or abs(state)>radius or type(feedback) is not bool):
        raise ValueError("invalid projected hard-feedback inputs")
    target=1. if not feedback or state>=0 else 0.
    value=state+2*lr*(target-(1+dose)*sigmoid(state))
    return max(-radius,min(radius,value))


def hard_path(state,lr,dose,radius,steps,*,feedback=True,kick=None):
    """Artificial recurrence; optional prespecified additive logit kick."""
    if type(steps) is not int or not 1<=steps<=10000:
        raise ValueError("invalid toy horizon")
    if kick is not None:
        i,delta=kick
        if type(i) is not int or not 0<=i<steps or not math.isfinite(delta):
            raise ValueError("invalid toy kick")
    hard_step(state,lr,dose,radius,feedback=feedback)  # validate before a possible tick-zero kick
    path=[state]
    for n in range(steps):
        if kick is not None and n==kick[0]:
            state=max(-radius,min(radius,state+kick[1]))
        state=hard_step(state,lr,dose,radius,feedback=feedback)
        path.append(state)
    return tuple(path)


def hard_fixture():
    rows=[]
    for radius in (.4,2.,3.):
        for u in (.5,1.5):
            for start in (.02,-.02):
                for feedback in (True,False):
                    path=hard_path(start,.1,u,radius,1000,feedback=feedback)
                    rows.append({"radius":radius,"dose":u,"start_logit":start,
                                 "feedback":feedback,"final_logit":path[-1],
                                 "final_probability":sigmoid(path[-1])})
    kicks=[]
    for delta in (0.,-.1,-1.):
        path=hard_path(.02,.1,.5,2.,1000,kick=(500,delta))
        kicks.append({"kick_at_update":500,"kick_logit":delta,
                      "pre_kick_logit":path[500],"final_logit":path[-1]})
    return {"rows":rows,"kick_rows":kicks,"learning_rate":.1,
            "nonlinear_ablation":"U=V=0 invariant in exact arithmetic; no transverse stability asserted"}


def fold_parameters(lr):
    """Local leading-order fold coefficient of detached smooth feedback."""
    if not math.isfinite(lr) or lr<=0:
        raise ValueError("positive learning rate required")
    x=1+math.sqrt(2)
    uc=(math.sqrt(2)-1)/2
    sc=math.log(x)
    # f(s)=(exp(s)-1)/(1+exp(2s)); -f''(sc)/2.
    a=math.sqrt(2)*x*x/(1+x*x)**2
    pc=x/(1+x)
    mobility=2*lr*pc
    return {"u_c":uc,"s_c":sc,"p_c":pc,"quadratic_curvature":a,
            "mobility_per_update":mobility,
            "local_passage_coefficient_updates":math.pi/(mobility*math.sqrt(a))}


def smooth_passage(excess,lr=.1,width=.3,horizon=6_000_000):
    """Finite synthetic down-passage above the fold; retain censoring.

    Identity f_c-f(s)=u_c (exp(s)-x_c)^2/(1+exp(2s))
    avoids cancellation at extremely small supplied positive excess.
    This numerical recurrence is not a certified enclosure.
    """
    if (not math.isfinite(excess) or excess<=0 or not math.isfinite(width)
        or not 0<width<=1 or type(horizon) is not int or not 1<=horizon<=6_000_000):
        raise ValueError("invalid passage design")
    f=fold_parameters(lr);xc=1+math.sqrt(2);uc=f["u_c"]
    state=f["s_c"]+width;end=f["s_c"]-width
    exp=math.exp
    for n in range(1,horizon+1):
        x=exp(state)
        gap=uc*(x-xc)**2/(1+x*x)
        state-=2*lr*(x/(1+x))*(excess+gap)
        if state<=end:
            return {"excess":excess,"updates":n,"horizon":horizon,
                    "final_logit":state,"right_censored":False,
                    "normalized_passage":n*math.sqrt(excess)}
    return {"excess":excess,"updates":None,"horizon":horizon,
            "final_logit":state,"right_censored":True,"normalized_passage":None}


def smooth_upper_readout(ratio):
    """Positive upper equilibrium of smooth feedback at u/uc in (0,1]."""
    if not math.isfinite(ratio) or not 0<ratio<=1:
        raise ValueError("invalid subcritical ratio")
    uc=fold_parameters(.1)["u_c"]
    if ratio==1:
        return fold_parameters(.1)["p_c"]
    u=ratio*uc
    x=(1+math.sqrt(max(0.,1-4*u*(1+u))))/(2*u)
    return x/(1+x)


def joint_signature(draw,sub_dose,super_dose,high_dose,kick,epsilon=.1):
    """One calibration draw shared by all five feature diagnostics.

    Exact rates of represented inputs use fractions; root, log and clock
    summaries are display arithmetic, not interval-certified forecasts.
    No outcome channels, selection or hypothesis status are consumed.
    """
    if not isinstance(draw,p.JointDraw):
        raise ValueError("joint draw required")
    a,g,d,k,us,ur,uh,ek,eps=map(b.q,(draw.alpha,draw.gamma,draw.delta,draw.kappa,
                                   sub_dose,super_dose,high_dose,kick,epsilon))
    if min(us,ur,uh)<=0 or not 0<=ek<=1 or not 0<eps<1:
        raise ValueError("invalid prospective intervention")
    q=a/(a+g);scale=d/k
    factor=q*(1-q) if a>g else Q(1,4)
    uc=scale*factor
    # A root is a mathematical candidate even if not stable. Only use
    # the stable upper root when force is strictly below critical.
    root=None
    if us<uc:
        root=(1+math.sqrt(float(1-4*us/scale)))/2
    rate=k*uh-d
    deadline=None
    if rate>0:
        deadline=max(0.,math.log(draw.e/float(eps)))/float(rate) if draw.e>0 else 0.
    return {"raw_threshold":str(uc),"root_scale_delta_over_kappa":str(scale),
            "kick_sufficient_bound":str(q),"high_force_minimum_exclusive":str(scale),
            "high_force_to_critical_ratio":str(1/factor),
            "feature1_strict_supercritical":ur>uc,
            "feature2_strict_subcritical":us<uc,"predicted_upper_root":root,
            "feature3_strict_small_kick":ek<q,
            "feature4_branch":"fold" if a<=g else "restoration",
            "feature4_fold_readout":.5 if a<=g else None,
            "feature4_reduced_scalar_coefficient_only":2*math.pi/math.sqrt(float(d*k)) if a<=g else None,
            "feature5_strict_high_force":rate>0,"feature5_deadline_point_only":deadline,
            "draw_sha256":b.digest({i:str(b.q(v)) for i,v in asdict(draw).items()})}


def joint_profiles(draws,*,sub_dose,super_dose,high_dose,kick,epsilon=.1):
    """Replay complete per-member shared relations, not independent marginals."""
    if not isinstance(draws,dict) or not draws or any(not isinstance(i,str) or not i for i in draws):
        raise ValueError("identified calibration inventory required")
    args={"sub_dose":sub_dose,"super_dose":super_dose,"high_dose":high_dose,
          "kick":kick,"epsilon":epsilon}
    rows=[{"member":i,**joint_signature(draws[i],**args)} for i in sorted(draws)]
    exact_inputs={i:str(b.q(v)) for i,v in args.items()}
    return {"inputs":exact_inputs,"rows":rows,"sha256":b.digest({"inputs":exact_inputs,"rows":rows}),
            "coverage":None,"decision":"POINT_ONLY"}


def frame_efficiency(frame):
    """Unweighted geometry diagnostic, not a CE-gradient or power estimate."""
    if not isinstance(frame,b.FeatureFrame):
        raise ValueError("complete feature frame required")
    d=dict(frame.rows);H=frame.augmented_gram
    return {"frame_sha256":frame.sha256,"H":str(H),"rows":[{
        "probe":j,"signed_mean_over_H":str(mean/H) if H else None,
        "absolute_mean_over_H":str(abs(mean)/H) if H else None}
        for j in frame.probe for mean in
        [sum(sum(x*y for x,y in zip(d[i],d[j])) for i in frame.train)/len(frame.train)]]}


def numerical_floor(exact_lower,exact_upper,span_lower,raw_error,registered_floor):
    """Sufficient domain margin for *computed* endpoints at a common ruler.

    Endpoints and errors are supplied certificate premises, not measured.
    A failure never lowers the registered floor.
    """
    lo,hi,S,e,L=map(b.q,(exact_lower,exact_upper,span_lower,raw_error,registered_floor))
    if not 0<=lo<=hi<=1 or not Q(1,4)<=S<=1 or not 0<=e<=1 or not 0<L<1:
        raise ValueError("invalid domain inputs")
    lower=lo-e/S;upper=hi+e/S
    return {"computed_lower_bound":str(lower),"computed_upper_bound":str(upper),
            "required_exact_floor":str(L+e/S),"registered_floor":str(L),
            "conditional_domain_established":lower>=L and upper<=1,
            "status":"POINT_ONLY" if lower>=L and upper<=1 else "INCONCLUSIVE"}


def build_report():
    f=fold_parameters(.1)
    rows=[smooth_passage(e) for e in (1e-4,1e-6,1e-8,1e-10)]
    # Equal normalized threshold ratios, fixed identity readout. This is
    # not a fit, common complete forecast or proof of model identifiability.
    root_comparison=[{"dose_over_own_threshold":ratio,
        "scalar_ode_upper_root":(1+math.sqrt(1-ratio))/2,
        "smooth_feedback_upper_readout":smooth_upper_readout(ratio)}
        for ratio in (.25,.5,.9,1.)]
    draws={"low":p.JointDraw(1,3,4,1,1,.01,.6,.4),
           "high":p.JointDraw(3,1,4,1,1,.01,.6,.4)}
    profiles=joint_profiles(draws,sub_dose=.5,super_dose=.9,high_dose=5.,kick=.5)
    # Both marginal values are present, but no common calibration member.
    joint_pair=any(r["raw_threshold"]=="1" and r["kick_sufficient_bound"]=="3/4"
                   for r in profiles["rows"])
    frame=b.FeatureFrame.build(b.digest("artificial-mixed-sign-frame-v1"),("t1","t2"),
            ("p",),{"t1":(2,),"t2":(-3,),"p":(2,)})
    capacity=[{"u_max_times_B":M,"tanh_relative_departure_at_edge":1-math.tanh(M)/M,
        "conditional_logit_cap_at_unit_dose":float(b.nonlinear_logit_gap(.001,1,1.25,2,
            M/math.sqrt(1.25),1.))}
        for M in (.5,1.,2.,3.)]
    # Reproduce exact endpoints crossing the registered numerical floor.
    floor=numerical_floor(Q(1,20),Q(1,20),1,Q(1,100000),Q(1,20))
    original=s._out(0,b.log_rate_cap(0,0,1,Q(1,20),Q(1,100),numerical_raw_error=Q(1,100000))).hi
    adjusted=s._out(0,b.log_rate_cap(0,0,1,Q(4999,100000),Q(1,100),numerical_raw_error=Q(1,100000))).hi
    observed=math.log(.05001/.04999)/.01
    root=Path(__file__).parent
    return {"schema":"claim005-feedback-controls-v1","baseline":BASE,
        "mode":"DESIGN_ONLY","status":"POWER_NOT_ESTABLISHED",
        "empirical_execution_authorized":False,"actual_registered_n":None,
        "population_estimand_changed":False,"new_method_adopted":False,
        "float32_certified":False,"hard_feedback":hard_fixture(),
        "smooth_feedback":{"parameters":f,"passages":rows,
            "coefficient_note":"local fold approximation, numerical recurrence; not formal asymptotic proof"},
        "identity_readout_root_comparison":root_comparison,
        "joint_draw_fixture":profiles,"incompatible_marginal_pair":{"threshold":"1","kick_bound":"3/4",
            "co_occurs_in_any_draw":joint_pair},
        "frame_geometry":frame_efficiency(frame),"nonlinear_capacity_sensitivity":capacity,
        "review40_illustrative_relative_margin_sensitivity":[
            {"rho":rho,"approximate_ideal_count":20*rho*10.7}
            for rho in (42,224)],
        "numerical_floor_counterexample":{"domain":floor,"old_bound_wrong_premise":original,
            "computed_log_contrast":observed,"adjusted_arithmetic_only":adjusted,
            "registered_floor_relaxed":False},
        "source_sha256":{name:hashlib.sha256((root/name).read_bytes()).hexdigest()
            for name in ("claim005_feedback_controls.py","claim005_bounded_architecture.py",
                         "claim005_pilot.py","claim005_feasibility.py")}}


if __name__=="__main__":
    print(json.dumps(build_report(),indent=2,sort_keys=True))
