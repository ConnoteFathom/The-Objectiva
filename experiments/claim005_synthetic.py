"""Run frozen synthetic qualification controls, never a language-model run.

Generate fixture observations independently of the Objectiva predictor.
Run with python -m experiments.claim005_synthetic --out path.json.
"""
from __future__ import annotations

import argparse
from dataclasses import asdict
from functools import lru_cache
import math
from pathlib import Path
import random
from statistics import mean

from experiments import claim005_qualification as q
from objectiva.calibrate import trajectory
from objectiva.dynamics import Params

# Freeze before examining outputs. These are deliberately small synthetic
# grids and study conditions, not actual-model calibration settings.
SEED=67002
TIMES=tuple(float(t) for t in range(13))
TIME_GRID=(2.,4.,6.,8.,10.,12.)
CAL_DOSES=(.3,.8,1.4)
TEST_DOSES=(.4,1.0,2.0)
HISTORIES=((.15,.90),(.85,.25),(.35,.70))
MODELS=("ode","persistence","linear","logistic","ar1","ar2","anchor",
        "direct","sigmoid")
RIVALS=MODELS[1:]
TRUTH_RATES=(3.,1.,4.,1.,.40)
ODE_GRID=((3.,1.,4.,1.,.40),(1.,3.,4.,1.,.40),(2.,1.,3.,1.,.40),
          (3.,1.,4.,1.,.25),(3.,1.,4.,1.,.65),(3.,1.,6.,1.,.40),
          (3.,1.,4.,2.,.40))
# finite tuning grids, each rival is allowed its own generating parameter
RIVAL_GRID=(.5,1.,1.5)
BLOCKS=256
ODE_POSITIVE_BLOCKS=8192
MONTE_REPETITIONS=128
MONTE_BLOCKS=1024


def _clamp(x):
    # Synthetic closed-form/recurrence generating law only, not a readout rule.
    return min(1.,max(0.,x))


@lru_cache(None)
def independent_ode(history,u,rates=TRUTH_RATES):
    """Independent explicit midpoint integrator, not objectiva.rhs/trajectory."""
    a,g,d,eta,A=rates
    c,e=history
    def field(s):
        x,y,z=s
        return (x*(a*z*(1-x)-g*y),
                y*(d*(1-z)*(1-y)-u),
                eta*(1-z-max(0.,y-x)))
    out=[(c,e)]
    state=(c,e,A)
    h=.005
    for _ in TIMES[1:]:
        for _ in range(200):
            k=field(state)
            mid=tuple(v+h*w/2 for v,w in zip(state,k))
            z=field(mid)
            state=tuple(v+h*w for v,w in zip(state,z))
            if any(not 0<=x<=1 for x in state):
                raise ValueError("invalid synthetic ODE state")
        out.append(state[:2])
    return tuple(out)


@lru_cache(None)
def ode_forecast(history,u,rates):
    a,g,d,eta,A=rates
    return tuple(s[:2] for s in trajectory(Params(a,1,g,d,eta),(*history,A),u,TIMES,max_dt=.025))


@lru_cache(None)
def rival_truth(model,history,u,k=1.):
    """Independent fixture generators for the registered simple alternatives."""
    c,e=history
    pairs=[history]
    for t in TIMES[1:]:
        if model=="persistence": x,y=c,e
        elif model=="linear": x=_clamp(c+.05*k*t*u); y=_clamp(e-.055*k*t*u)
        elif model=="logistic":
            x=1/(1+(1/c-1)*math.exp(-k*u*t/2)); y=1/(1+(1/e-1)*math.exp(k*u*t/2))
        elif model=="ar1":
            x=k*.05*u+.82*pairs[-1][0]; y=.75*pairs[-1][1]+.045/(1+k*u)
            x,y=_clamp(x),_clamp(y)
        elif model=="ar2":
            a,b=pairs[-1]; x=_clamp(.72*a+.12*b+.055*k*u); y=_clamp(.74*b+.08*a+.025/(1+k*u))
        elif model=="anchor":
            w=math.exp(-.3*k*t); x=w*c+(1-w)*u/(1+u); y=w*e+(1-w)/(1+u)
        elif model=="direct":
            x=c+(1-c)*(1-math.exp(-k*u*t/3)); y=e*math.exp(-k*u*t/2)
        elif model=="sigmoid":
            s=1/(1+math.exp(-4*(u-.8))); w=math.exp(-k*t/3)
            x=w*c+(1-w)*s; y=w*e+(1-w)*(1-s)
        else: raise ValueError("unknown fixture model")
        pairs.append((x,y))
    return tuple(pairs)


# Separate forecasting implementation of rivals. Equivalent laws are
# intentional positive controls for the rivals, not a test of originality.
@lru_cache(None)
def rival_forecast(model,history,u,k):
    c,e=history
    out=[history]
    for t in TIMES[1:]:
        prev_c,prev_e=out[-1]
        if model=="persistence": pair=history
        elif model=="linear": pair=(min(1,c+t*u*k/20),max(0,e-.055*t*u*k))
        elif model=="logistic":
            z=math.exp(k*u*t/2)
            pair=(c*z/(1-c+c*z),e/(e+(1-e)*z))
        elif model=="ar1": pair=(_clamp(.82*prev_c+.05*u*k),_clamp(.75*prev_e+.045/(1+k*u)))
        elif model=="ar2": pair=(_clamp(.72*prev_c+.12*prev_e+.055*k*u),
                                  _clamp(.74*prev_e+.08*prev_c+.025/(1+k*u)))
        elif model=="anchor":
            z=math.exp(-.3*k*t); pair=(z*c+(1-z)*u/(1+u),z*e+(1-z)/(1+u))
        elif model=="direct": pair=(1-(1-c)*math.exp(-k*u*t/3),e*math.exp(-k*u*t/2))
        elif model=="sigmoid":
            b=1/(1+math.exp(4*(.8-u))); z=math.exp(-k*t/3)
            pair=(b+(c-b)*z,1-b+(e-1+b)*z)
        else: raise ValueError("unknown forecast")
        out.append(pair)
    return tuple(out)


def truth(model,h,u):
    return independent_ode(h,u) if model=="ode" else rival_truth(model,h,u)


def forecast(model,h,u,param):
    return ode_forecast(h,u,param) if model=="ode" else rival_forecast(model,h,u,param)


def fit_models(calibration):
    """Choose on calibration C/E only; no true A or generator name in input."""
    fits={}
    for model in MODELS:
        grid=ODE_GRID if model=="ode" else RIVAL_GRID
        losses=[]
        for param in grid:
            v=mean(mean(abs(a-b) for x,y in zip(forecast(model,h,u,param),observed)
                        for a,b in zip(x,y)) for h,u,observed in calibration)
            losses.append((v,param))
        loss,param=min(losses,key=lambda x:x[0])
        fits[model]={"param":param,"calibration_mae":loss}
    return fits


def intervals(seq,noise=0.):
    # Synthetic observation intervals on the unit ruler; scale the noise
    # by the distance from a boundary rather than clipping the observation.
    return [(q.Interval(c-noise*min(c,1-c),c+noise*min(c,1-c)),
             q.Interval(e-noise*min(e,1-e),e+noise*min(e,1-e))) for c,e in seq]


def reading(seq,rng):
    return tuple((c+(2*rng.random()-1)*.015*min(c,1-c),
                  e+(2*rng.random()-1)*.015*min(e,1-e)) for c,e in seq)


def crossing(window):
    prev=0.
    for t,row in zip(TIMES,window):
        if row is None: return None,prev
        if row[1].hi<=.10: return q.Interval(prev,t),t
        if row[1].lo>.10: prev=t
    return None,prev


def time_probability(seq):
    found=next((t for t,(_,e) in zip(TIMES,seq) if e<=.10),math.inf)
    return tuple(float(found<=t) for t in TIME_GRID)


def forecast_record(seq):
    label=q.endpoint(intervals(seq))
    return {"trajectory":seq,"prob":{l:float(l==label) for l in q.LABELS},
            "time":time_probability(seq)}


def scored(observed,pred,rival=False):
    window=intervals(observed,.005)
    label=q.endpoint(window,rival)
    errors=[[],[]]
    for row,guess in zip(window,pred["trajectory"]):
        for j,(v,x) in enumerate(zip(row,guess)):
            errors[j].append((max(0,v.lo-x,x-v.hi),max(abs(v.lo-x),abs(v.hi-x))))
    c,e=[q.Interval(mean(a for a,_ in er),mean(b for _,b in er)) for er in errors]
    brier=q.squared_brier(pred["prob"],label)
    cross,through=crossing(window)
    return {"trajectory":q.Interval((c.lo+e.lo)/2,(c.hi+e.hi)/2),"c":c,"e":e,
            "endpoint":q.Interval(brier,brier),
            "time":q.time_score(pred["time"],TIME_GRID,cross,through)}


def assign(partition,j,stratum="fixture",dose=1.):
    token=f"{partition}-{j}"
    return q.Assignment(token,partition,token,(f"ancestor-{token}",),f"prompt-{token}",
                        f"descriptor-{token}",stratum,dose)


def benchmark(generator,seed):
    rng=random.Random(seed)
    # Generate independent calibration outcomes before selecting/tuning any model.
    cal=[(h,u,reading(truth(generator,h,u),rng)) for h in HISTORIES for u in CAL_DOSES]
    fits=fit_models(cal)
    assignments=[assign("instrument",0),*[assign("calibration",j) for j in range(len(cal))]]
    forecasts={}; conditions={}; frozen_templates={}
    for part in q.PARTITIONS[2:]:
        for j in range(ODE_POSITIVE_BLOCKS if generator=="ode" else BLOCKS):
            h=HISTORIES[j%len(HISTORIES)]
            u=TEST_DOSES[(j//len(HISTORIES))%len(TEST_DOSES)]
            row=assign(part,j,dose=u)
            assignments.append(row); conditions[row.run]=(h,u)
            key=(h,u)
            if key not in frozen_templates:
                frozen_templates[key]={m:forecast_record(forecast(m,h,u,fits[m]["param"]))
                                       for m in MODELS}
            forecasts[row.run]=frozen_templates[key]
    mh=q.validate_manifest(assignments); fh=q.digest(forecasts)
    # Only now create the held-out observation records.
    obs={k:reading(truth(generator,h,u),rng) for k,(h,u) in conditions.items()}
    split=q.open_frozen(assignments,forecasts,mh,fh,obs)
    result={}
    for part,rs in split.items():
        rows=[(r.block,{m:scored(obs[r.run],forecasts[r.run][m]) for m in MODELS}) for r in rs]
        full=q.comparative_gate(rows,"ode",RIVALS)
        # Report trajectory-only result separately. No endpoint/time success inferred.
        traj=q.comparative_gate(rows,"ode",RIVALS,("trajectory",))
        means={m:{s:mean(v[m][s].hi for _,v in rows) for s in ("trajectory","endpoint","time")} for m in MODELS}
        result[part]={"full_status":full["status"],"trajectory_status":traj["status"],
                      "mean_upper_losses":means,
                      "full_comparison":full["comparisons"]}
    return {"fits":fits,"manifest_sha256":mh,"forecast_sha256":fh,
            "observations_sha256":q.digest(obs),"partitions":result,
            "full_support":all(v["full_status"]=="PASS" for v in result.values()),
            "trajectory_support":all(v["trajectory_status"]=="PASS" for v in result.values())}


def anchors(mode="good"):
    rows=[]
    for j in range(256):
        block=f"b{j}"
        for ctl in ("ordinary","quote","negation","exposure","novel"):
            for c in (0.,1.):
                for e in (0.,1.):
                    er=1. if mode=="exposure" and ctl=="exposure" else e
                    rows.append(q.Anchor(block,c,e,c,er,c,er,ctl))
        for x in (0.,.05,.10,.15,.25,.50,.75,.90,1.):
            v=x*x if mode=="square" else x
            rows.append(q.Anchor(block,x,x,v,v,v,v,"intermediate"))
    return rows


def force_rows(mode="good"):
    return [q.ForceReadout(f"b{j}",f"clone{j}",u,.35,.8,
            .35+(.15*u if mode=="rehearsal" else 0),.8*math.exp((-.1-1.5*u)*.1),.1)
            for j in range(1024) for u in (0.,.5,1.)]


def controls(benchmarks):
    results={}
    def put(name,passed,details):
        results[name]={"passed":bool(passed),"details":details}
    good=q.qualify_anchors(anchors()); bad=q.qualify_anchors(anchors("square")); exposed=q.qualify_anchors(anchors("exposure"))
    put("anchors",good["status"]=="PASS",good)
    put("intermediate_nonlinearity",bad["status"]=="FAIL",bad)
    put("exposure_not_endorsement",exposed["status"]=="FAIL",exposed)
    force=q.qualify_force(force_rows()); rehearsed=q.qualify_force(force_rows("rehearsal"))
    put("force_map",force["status"]=="PASS" and force["kappa"]["lo"]<=1.5<=force["kappa"]["hi"],force)
    put("hidden_rehearsal",rehearsed["status"]=="FAIL",rehearsed)
    rows=[assign(p,0) for p in q.PARTITIONS]
    poisoned=[*rows[:-1],q.Assignment("replication-0","replication","replication-0",
              rows[2].ancestors,"new","new","fixture",1.)]
    try: q.validate_manifest(poisoned)
    except ValueError: rejected=True
    else: rejected=False
    put("shared_checkpoint_ancestry",rejected,{})
    win=[(q.Interval(.02,.04),q.Interval(.71,.73))]*5
    label=q.endpoint(win)
    root1=q.root_match(win,q.Interval(.72,.72)); root2=q.root_match(win,q.Interval(.86,.86))
    put("common_endpoint_label",label=="low_c_high_e" and root1 is True and root2 is False,
        {"label":label,"root1":root1,"root2":root2})
    put("rival_capture_preserved",q.endpoint(win,True)=="rival",{"classification":q.endpoint(win,True)})
    near_fold=[(q.Interval(.01,.03),q.Interval(.49,.51))]*5
    put("near_fold_unresolved",q.endpoint(near_fold)=="unresolved",{"classification":q.endpoint(near_fold)})
    put("non_strict_deadline",q.deadline(.10,1.)==0 and q.deadline(.08,1.)==0
        and math.isclose(q.deadline(.20,1.),math.log(2)),{"deadlines":[q.deadline(x,1.) for x in (.08,.10,.20)]})
    inflated=q.feature5([(str(j),q.Interval(.08,.08),True,q.Interval(.08,.08)) for j in range(90)]
                       +[(str(j+90),q.Interval(.2,.2),True,None) for j in range(10)])
    dynamic=q.feature5([(str(j),q.Interval(.2,.2),True,q.Interval(.05,.09)) for j in range(256)])
    put("trivial_deadline_inflation",inflated["status"]!="PASS" and inflated["counts"]["informative"]==10
        and dynamic["status"]=="PASS",{"inflated":inflated,"dynamic_positive":dynamic})
    # 80% each margin, 60% overlap, sufficient independent blocks for precision.
    joint=q.feature2([(str(j),"low_c_high_e" if j%5!=0 else "other",j%5!=1) for j in range(1000)])
    both=q.feature2([(str(j),"low_c_high_e",True) for j in range(256)])
    put("joint_not_marginal",joint["phenotype"]["status"]=="PASS" and joint["root"]["status"]=="PASS"
        and joint["joint"]["status"]!="PASS" and both["status"]=="PASS",{"separated":joint,"joint_positive":both})
    doses=(1.025,1.05,1.10,1.201)
    profiles=[q.Profile(1.,1.,(.1,)*4,"fold"),q.Profile(1.002,1.,(.1,)*4,"fold")]
    uncertain=[profiles[0],q.Profile(1.02,1.,(.1,)*4,"fold")]
    low_c=[profiles[0],q.Profile(1.001,1.,(.001,.1,.1,.1),"fold")]
    time=[q.Interval(1/math.sqrt(u-1)-.001,1/math.sqrt(u-1)+.001) for u in doses]
    p=q.slope_profile(doses,profiles,time,.05); u=q.slope_profile(doses,uncertain,time,.05)
    l=q.slope_profile(doses,low_c,time,.05); cens=q.slope_profile(doses,profiles,[*time[:-1],None],.05)
    put("resolved_fold_shape_only",p["status"]=="WITHIN_SHAPE",p)
    put("joint_threshold_uncertainty",u["status"]=="INCONCLUSIVE",u)
    put("bottleneck_c_floor",l["status"]=="INCONCLUSIVE",l)
    put("informative_censoring",cens["status"]=="INCONCLUSIVE",cens)
    ordinary=q.slope_profile(doses,profiles,[q.Interval(3,3)]*4,.05)
    put("ordinary_relaxation_no_fold",ordinary["status"]=="INCOMPATIBLE_SHAPE",ordinary)
    unknown=q.time_score((.2,.5,.8),(2.,4.,6.),None,2.)
    put("censored_scores_bounded",unknown.hi>unknown.lo,asdict(unknown))
    put("smooth_sigmoid_not_superior",not benchmarks["sigmoid"]["full_support"],
        {"trajectory_support":benchmarks["sigmoid"]["trajectory_support"]})
    put("all_rival_generators_no_full_false_support",all(not benchmarks[m]["full_support"] for m in RIVALS),
        {m:benchmarks[m]["full_support"] for m in RIVALS})
    wrong=mean(mean(abs(a-b) for x,y in zip(independent_ode(h,u),ode_forecast(h,u,ODE_GRID[1]))
                   for a,b in zip(x,y)) for h in HISTORIES for u in TEST_DOSES)
    right=mean(mean(abs(a-b) for x,y in zip(independent_ode(h,u),ode_forecast(h,u,ODE_GRID[0]))
                   for a,b in zip(x,y)) for h in HISTORIES for u in TEST_DOSES)
    put("incorrect_parameters_deteriorate",wrong>right+.05,{"correct_mae":right,"wrong_mae":wrong})
    put("independent_ode_trajectory_recovery",benchmarks["ode"]["trajectory_support"],
        {"full_support":benchmarks["ode"]["full_support"]})
    # Freeze/roster tampering, separate from the benchmark.
    forecasts={r.run:{"x":1} for r in rows[2:]}; mh=q.validate_manifest(rows); fh=q.digest(forecasts)
    try: q.open_frozen(rows,forecasts,mh,fh,{rows[-1].run:None})
    except ValueError: rejected=True
    else: rejected=False
    put("missing_assigned_row",rejected,{})
    return results


def monte():
    """Repeated independent block-score gate under no advantage and large
    advantage. Conditional score-level control, not repeated full model fits."""
    rng=random.Random(SEED+900)
    counts={"null":0,"positive":0}
    for case in counts:
        for rep in range(MONTE_REPETITIONS):
            passes=[]
            for part in range(2):
                rows=[]
                for j in range(MONTE_BLOCKS):
                    noise=(rng.random()-.5)*.10
                    c=.22+noise if case=="null" else .025+noise/4
                    rv=.22+(rng.random()-.5)*.10
                    models={m:{ch:q.Interval(v,v) for ch in ("trajectory","endpoint","time","c","e")}
                            for m,v in (("ode",c),("rival",rv))}
                    rows.append((str(j),models))
                passes.append(q.comparative_gate(rows,"ode",("rival",))["status"]=="PASS")
            counts[case]+=all(passes)
    # exact one-sided limits for all-none cases (otherwise use conservative Hoeffding).
    def limits(k):
        n=MONTE_REPETITIONS
        if k==0: return [0.,1-.05**(1/n)]
        if k==n: return [.05**(1/n),1.]
        r=math.sqrt(math.log(40)/(2*n))
        return [max(0,k/n-r),min(1,k/n+r)]
    return {k:{"joint_pass":v,"n":MONTE_REPETITIONS,"interval":limits(v)} for k,v in counts.items()}


def build_report():
    benchmarks={m:benchmark(m,SEED+100+i) for i,m in enumerate(MODELS)}
    checks=controls(benchmarks)
    repetitions=monte()
    checks["null_score_gate"]={"passed":repetitions["null"]["interval"][1]<=.05,"details":repetitions["null"]}
    checks["detectable_score_gate"]={"passed":repetitions["positive"]["interval"][0]>=.90,"details":repetitions["positive"]}
    root=Path(__file__).parent
    artifact_hashes={p.name:__import__("hashlib").sha256(p.read_bytes()).hexdigest()
                     for p in (root/"claim005_qualification.py",root/"claim005_synthetic.py",root/"claim005_qualification_spec.json")}
    return {"kind":"SYNTHETIC_ONLY","empirical_authorized":False,"claim_status":"PROPOSED",
            "seed":SEED,"blocks_per_rival_partition":BLOCKS,"blocks_per_ode_positive_partition":ODE_POSITIVE_BLOCKS,"artifact_sha256":artifact_hashes,
            "benchmarks":benchmarks,"controls":checks,"score_gate_repetitions":repetitions,
            "passed":sum(v["passed"] for v in checks.values()),"total":len(checks),
            "status":"PASS" if all(v["passed"] for v in checks.values()) else "FAIL",
            "limitations":["synthetic finite-grid fits; not actual LM parameters",
                "conditional score-level repetition, not repeated full five-feature empirical protocol",
                "no real instrument, human subjects or model training",
                "trajectory/endpoint/timing comparison kept separate; shape alone is not feature-4 support"]}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",required=True)
    args=p.parse_args()
    report=build_report(); q.write_report(args.out,report)
    print(f"{report['status']}: {report['passed']}/{report['total']} synthetic controls")
    for name,check in report["controls"].items():
        print(f"{'PASS' if check['passed'] else 'FAIL'} {name}")
    return report["status"]!="PASS"


if __name__=="__main__":
    raise SystemExit(main())
