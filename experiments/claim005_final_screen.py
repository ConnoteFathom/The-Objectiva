"""Step 6.7x: execute the frozen synthetic decision screen, never a learner."""
from dataclasses import dataclass
from functools import lru_cache
import hashlib
import json
import math
from pathlib import Path
import random
from statistics import NormalDist

from experiments import claim005_ambiture as a
from experiments import claim005_comparative_controls as w
from experiments.claim005_reciprocal import simpson

ROOT = Path(__file__).parent
PLAN_PATH = ROOT / "claim005_final_screen_plan.json"
PLAN_SHA = "2c132621daf60747ebbf939f0ea62013336138674a5ce92f4c019c1d83ed49a1"
FREEZE = "1cbf3e1331fc949386e44c5949ed3a71664cdaa4"
assert hashlib.sha256(PLAN_PATH.read_bytes()).hexdigest() == PLAN_SHA
P = json.loads(PLAN_PATH.read_text())
CAL, HELD = tuple(P["calibration"]), tuple(P["heldout"])
GROUPS = {"matched": tuple(P["matched_heldout"]), "reciprocal": tuple(P["reciprocal_heldout"]), "complete": HELD}
FAMILIES = P["parameter_bounds"]
STRICT = tuple(k for k in FAMILIES if k.startswith("strict_"))
INTERVAL = tuple(k for k in FAMILIES if k.startswith("interval_"))
PRE, FINE = P["audit_steps_per_pulse"]
REL, FINE_REL = P["release_steps_per_unit"]


def gap(x, y):
    return None if x is None or y is None else max(abs(v-u) for u,v in zip(x,y))


def rmse(pred, truth, names):
    if not names or any(pred.get(n) is None or truth.get(n) is None for n in names):
        return None
    return math.sqrt(math.fsum((x-y)**2 for n in names for x,y in zip(pred[n],truth[n]))/(6*len(names)))


def integral(path, dt, fn, rate=0.):
    return simpson((math.exp(-rate*(len(path)-1-i)*dt)*fn(s) for i,s in enumerate(path)),dt)


def diagnostics(x,y,dt):
    eta=P["eta_diagnostic"]
    def delta(fn, rate=0.):
        return integral(y,dt,fn,rate)-integral(x,dt,fn,rate)
    e=delta(lambda s:s[1],eta); h=delta(lambda s:max(s[1]-s[0],0.),eta)
    m=delta(lambda s:min(s[0],s[1]),eta); c=delta(lambda s:s[0],eta)
    on=[simpson((float(s[1]>s[0]) for s in path),dt)/(dt*(len(path)-1)) for path in (x,y)]
    crosses=[min(s[1]-s[0] for s in path)<0<max(s[1]-s[0] for s in path) for path in (x,y)]
    both_on=all(s[1]>s[0] for p in (x,y) for s in p)
    return {"weighted_E":e,"weighted_hinge":h,"weighted_min":m,"weighted_C":c,
            "identity_residual":e-h-m,"unweighted_E":delta(lambda s:s[1]),
            "unweighted_C":delta(lambda s:s[0]),"hinge_fractions":on,
            "crossing":crosses,"both_hinge_on":both_on,
            "active":abs(m)>=P["weighted_input_gap_min"] and (
                (any(crosses) and abs(on[1]-on[0])>=P["hinge_on_fraction_difference"]) or
                (both_on and abs(c)>=P["weighted_input_gap_min"]))}


def release_path(s,world,base,initial,steps):
    rows=[tuple(s)]
    params=P["worlds"][world]
    for _ in range(round(max(P["release_clocks"])*steps)):
        rows.append(w.rk(rows[-1],world,params,initial[1],initial[2],lambda t:base,0.,1/steps))
    return tuple(rows)


def interior(paths):
    lo,hi=P["interior"]; guard=P["interior_grid_guard"]
    low=min(q for path in paths for s in path for q in s[:2])
    high=max(q for path in paths for s in path for q in s[:2])
    return low>=lo+guard and high<=hi-guard,[low,high]


def prepare(world,initial,base,amps,duration,steps):
    return w.prepare(initial,base,amps,duration,steps,world,P["worlds"][world])


def attempt(world,mode,idx,duration,relative):
    initial=tuple(P["initial_states"][idx])
    base=a.P.delta*(1-initial[2])*(1-initial[1])/a.P.beta
    n=4 if mode=="matched" else 5
    sc=P["search_steps_per_pulse"]
    left=(0.,)*n
    rec={"initial_index":idx,"initial":initial,"base":base,"duration":duration,
         "relative":relative,"mode":mode}
    def amps(z):
        return (relative*base,*z,-math.fsum((relative*base,*z)))
    def admissible(s):
        return max(map(abs,s))<=P["amplitude_fraction_cap"]*base
    def features(path,steps):
        out=list(path[-1][:2]);dt=duration/steps
        if mode=="external_null":
            out.append(integral(path,dt,lambda s:s[1]))
        elif mode=="hinge_null":
            out.append(integral(path,dt,lambda s:max(s[1]-s[0],0.),P["eta_diagnostic"]))
        return out
    z=[0.]*(n-2)
    try:
        target=features(prepare(world,initial,base,left,duration,sc),sc)
        def error(q):
            seq=amps(q)
            if not admissible(seq):
                raise ValueError("amplitude cap")
            return [u-v for u,v in zip(features(prepare(world,initial,base,seq,duration,sc),sc),target)]
        for it in range(P["max_newton_iterations"]+1):
            r=error(z)
            if max(map(abs,r))<=P["match_search_tolerance"]:
                break
            if it==P["max_newton_iterations"]:
                raise ValueError("iteration limit")
            cols=[]
            d=P["jacobian_step"]
            for j in range(len(z)):
                u=z.copy();v=z.copy();u[j]+=d;v[j]-=d
                cols.append([(x-y)/(2*d) for x,y in zip(error(u),error(v))])
            direction=a._solve(tuple(zip(*cols)),[-x for x in r])
            for back in range(P["max_backtracks"]):
                trial=[x+y*2**(-back) for x,y in zip(z,direction)]
                if not admissible(amps(trial)):
                    continue
                try:
                    new=error(trial)
                except (ValueError,ArithmeticError):
                    continue
                if max(map(abs,new))<max(map(abs,r)):
                    z=trial;break
            else:
                raise ValueError("no improving bounded step")
    except (ValueError,ArithmeticError) as exc:
        return {**rec,"status":"SEARCH_REFUSAL","reason":str(exc)}
    rec.update({"amplitudes":[left,amps(z)],"iterations":it,"search_residual":r,
                "amplitude_sums":[math.fsum(left),math.fsum(amps(z))],
                "cumulative_forces":[duration*(n*base+math.fsum(seq)/2)
                                     for seq in (left,amps(z))]})
    audits=[]
    reasons=[]
    for steps,rel in zip(P["audit_steps_per_pulse"],P["release_steps_per_unit"]):
        try:
            paths=tuple(prepare(world,initial,base,s,duration,steps) for s in rec["amplitudes"])
            d=diagnostics(*paths,duration/steps)
            match=gap(paths[0][-1][:2],paths[1][-1][:2])
            prep_ok,prep_extent=interior(paths)
            # Membership only; no released pair difference is computed here.
            released=tuple(release_path(p[-1],world,base,initial,rel) for p in paths)
            rel_ok,rel_extent=interior(released)
            failures=[]
            if match>P["match_audit_tolerance"]:failures.append("endpoint")
            if not prep_ok:failures.append("preparation_interior")
            if not rel_ok:failures.append("release_interior")
            if not d["active"]:failures.append("active_discrepancy")
            if mode=="external_null" and (abs(d["unweighted_E"])>P["control_null_tolerance"] or abs(d["weighted_hinge"])<P["weighted_input_gap_min"]):
                failures.append("external_null_or_nonzero_hinge")
            if mode=="hinge_null" and (abs(d["weighted_hinge"])>P["control_null_tolerance"] or abs(d["weighted_E"])<P["weighted_input_gap_min"]):
                failures.append("hinge_null_or_nonzero_external")
            audits.append({"steps":steps,"match":match,"prep_extent":prep_extent,
                          "release_extent":rel_extent,**d,"failures":failures})
            reasons.extend(failures)
        except (ValueError,ArithmeticError) as exc:
            audits.append({"steps":steps,"refusal":str(exc)})
            reasons.append("numerical_refusal")
    return {**rec,"audit":audits,"status":"ADMISSIBLE" if not reasons else "GATE_REFUSAL","reasons":sorted(set(reasons))}


def select_roster(attempts):
    def matches(indices):
        return [i for i,r in enumerate(attempts) if r["status"]=="ADMISSIBLE" and r["mode"]=="matched" and r["initial_index"] in indices][:2]
    def control(mode):
        return next((i for i,r in enumerate(attempts) if r["status"]=="ADMISSIBLE" and r["mode"]==mode),None)
    c=matches((0,1)); h=matches((2,3))
    c+=(2-len(c))*[None];h+=(2-len(h))*[None]
    return dict(zip(CAL+HELD,(*c,*h,control("external_null"),control("hinge_null"))))


def design_world(world):
    attempts=[attempt(world,mode,i,t,r) for mode in P["design_modes"]
              for i in range(len(P["initial_states"])) for t in P["pulse_duration"]
              for r in P["relative_first_pulse"]]
    return attempts,select_roster(attempts)


@dataclass(frozen=True)
class Observation:
    paths: tuple
    a0: float
    eref: float
    dt: float
    base: float
    maxforce: float
    sigma: float = 0.


def observe(world,row,steps,cadence):
    if row is None:return None,None
    initial=row["initial"]
    readings=P[cadence+"_readings_per_pulse"]
    paths=tuple(prepare(world,initial,row["base"],s,row["duration"],steps) for s in row["amplitudes"])
    obs=Observation(tuple(tuple(s[:2] for s in p[::steps//readings]) for p in paths),
                    initial[2],initial[1],row["duration"]/readings,row["base"],
                    row["base"]+max(max(s) for s in row["amplitudes"]))
    return obs,tuple(p[-1] for p in paths)


def source_truth(world,row,steps,rel):
    if row is None:return None
    obs,hidden=observe(world,row,steps,"dense")
    paths=tuple(release_path(s,world,row["base"],row["initial"],rel) for s in hidden)
    return tuple((paths[1][round(t*rel)][j]-paths[1][0][j])-(paths[0][round(t*rel)][j]-paths[0][0][j])
                 for t in P["release_clocks"] for j in range(2))


def logit(x):
    if not 0<x<1:raise ValueError("logit requires interior")
    return math.log(x)-math.log1p(-x)


def logistic(x):
    if x>=0:return 1/(1+math.exp(-x))
    q=math.exp(x);return q/(1+q)


def measured_interval(x,sigma):
    z=logit(x);k=P["noise_interval_multiplier"]*sigma
    return logistic(z-k),logistic(z+k)


def terminal_interval(path,obs):
    """Conditional analytic interval, not an ODE integration enclosure."""
    (c0,e0),(c1,e1)=path[-2:]
    dt=obs.dt
    c0lo,c0hi=measured_interval(c0,obs.sigma)
    c1lo,c1hi=measured_interval(c1,obs.sigma)
    e0lo,e0hi=measured_interval(e0,obs.sigma)
    e1lo,e1hi=measured_interval(e1,obs.sigma)
    lc=a.P.alpha/4+a.P.gamma
    le=a.P.beta*obs.maxforce+a.P.delta/4
    clo=max(0.,min(c0lo,c1lo)-lc*dt/2)
    chi=min(1.,max(c0hi,c1hi)+lc*dt/2)
    elo=max(0.,min(e0lo,e1lo)-le*dt/2)
    ehi=min(1.,max(e0hi,e1hi)+le*dt/2)
    denlo=a.P.alpha*(1-chi)*dt;denhi=a.P.alpha*(1-clo)*dt
    if denlo<=0:return (0.,1.)
    lower=math.log(c1lo/c0hi)+a.P.gamma*elo*dt
    upper=math.log(c1hi/c0lo)+a.P.gamma*ehi*dt
    candidates=[x/y for x in (lower,upper) for y in (denlo,denhi)]
    lo=max(0.,min(candidates)-4*dt)
    hi=min(1.,max(candidates)+4*dt)
    if lo>hi:raise ValueError("empty terminal interval")
    return lo,hi


def terminal_diagnostics(obs):
    if obs is None:return None
    out=[]
    for path in obs.paths:
        raw=(w.slope(path,obs.dt,0)+a.P.gamma*path[-1][1]*path[-1][0])/(a.P.alpha*path[-1][0]*(1-path[-1][0]))
        try:bounds=terminal_interval(path,obs)
        except ValueError:bounds=None
        out.append({"strict_estimate":raw,"strict_valid":0<=raw<=1,
                    "interval":bounds,"half_width":(bounds[1]-bounds[0])/2 if bounds else None})
    return out


def forecast(obs,kind,p,steps):
    if obs is None or p is None:return None
    try:
        if kind in ("zero","observable_history","terminal_drift"):
            if kind=="zero":return (0.,)*6
            x,y=obs.paths
            slopes=[w.slope(y,obs.dt,j)-w.slope(x,obs.dt,j) for j in range(2)]
            ends=[y[-1][j]-x[-1][j] for j in range(2)]
            mean=[math.fsum(v[j]-u[j] for u,v in zip(x,y))/len(x) for j in range(2)]
            if kind=="terminal_drift":return tuple(t*slopes[j] for t in P["release_clocks"] for j in range(2))
            return tuple(p[0]*t*slopes[j]+(1-math.exp(-t))*(p[1]*ends[j]+p[2]*mean[j])
                         for t in P["release_clocks"] for j in range(2))
        if kind.startswith(("strict_","interval_")):
            variant,law=kind.split("_",1)
            if variant=="strict":
                hidden=tuple((w.terminal_latent(path,obs.dt),) for path in obs.paths)
            else:
                hidden=tuple((sum(terminal_interval(path,obs))/2,) for path in obs.paths)
            if law=="relaxation":law="sharp";p=(p[0],0.)
        else:
            law=kind
            # 1 reading/pulse with 5 pulses has odd interval count; use a
            # trapezoid for every law at both cadences, never add hidden samples.
            hidden=history_onsets(obs,kind,p)
        starts=tuple((*path[-1],*h) for path,h in zip(obs.paths,hidden))
        states=starts;out=[]
        checks={round(t*steps) for t in P["release_clocks"]}
        for i in range(1,round(max(P["release_clocks"])*steps)+1):
            states=tuple(w.rk(s,law,p,obs.eref,obs.a0,lambda t:obs.base,0.,1/steps) for s in states)
            if i in checks:
                out.extend((states[1][j]-starts[1][j])-(states[0][j]-starts[0][j]) for j in range(2))
        return tuple(out)
    except (ValueError,ArithmeticError):
        return None


def history_onsets(obs,kind,p):
    # Uniform observable quadrature, same sparse and dense cadence per family.
    def trapezoid(values):
        vals=tuple(values)
        return obs.dt*(math.fsum(vals)-(vals[0]+vals[-1])/2)
    def component(path,k,r,g):
        n=len(path)-1
        return 1+(obs.a0-1)*math.exp(-r*n*obs.dt)-r*g*trapezoid(
            math.exp(-r*(n-i)*obs.dt)*w.v.target(k,c,e,0.) for i,(c,e) in enumerate(path))
    if kind=="dual":
        return tuple((component(path,"sharp",p[0],p[1]),component(path,"external",p[2],p[3])) for path in obs.paths)
    if kind=="bounded_accumulator":
        return tuple((-p[0]*trapezoid(e-obs.eref for c,e in path),) for path in obs.paths)
    return tuple((component(path,kind,*p),) for path in obs.paths)


def fit(kind,obs,targets):
    if set(obs)!=set(CAL) or set(targets)!=set(CAL):raise ValueError("calibration-only fit")
    bounds=FAMILIES[kind];k=len(bounds);trials={};refusals=dict.fromkeys(CAL,0)
    def physical(u):return tuple(lo+(hi-lo)*x for (lo,hi),x in zip(bounds,u))
    def evaluate(u):
        if u not in trials:
            pred={n:forecast(obs[n],kind,physical(u),REL) for n in CAL}
            for n in CAL:refusals[n]+=pred[n] is None
            score=rmse(pred,targets,CAL)
            trials[u]=score
        return (math.inf if trials[u] is None else trials[u],u)
    endpoints=[]
    for start in tuple((s,)*k for s in P["fit_starts"]) if k else ((),):
        u=start;radius=P["fit_initial_radius"];evaluate(u)
        for _ in range(P["fit_rounds"] if k else 0):
            candidates=[u]
            for j in range(k):
                for sign in (-1,1):
                    x=list(u);x[j]=min(1.,max(0.,x[j]+sign*radius));candidates.append(tuple(x))
            new=min(candidates,key=evaluate)
            if evaluate(new)[0]<evaluate(u)[0]:u=new
            else:radius/=2
        endpoints.append({"parameters":physical(u),"calibration_rmse":trials[u]})
    valid=[(score,u) for u,score in trials.items() if score is not None]
    best=min(valid) if valid else None
    return {"parameters":physical(best[1]) if best else None,"calibration_rmse":best[0] if best else None,
            "trials":len(trials),"refusals":refusals,"starts":endpoints}


def nested(fits,inputs,targets):
    out=fits["dual"];choices=[]
    if out["parameters"] is not None:choices.append((out["calibration_rmse"],0,out["parameters"]))
    rows=[]
    for i,k in enumerate(("sharp","external"),1):
        p=fits[k]["parameters"]
        if p is None:rows.append({"family":k,"parameters":None,"calibration_rmse":None});continue
        dual=(*p,1.,.5,1.) if k=="sharp" else (1.,.5,*p,0.)
        score=rmse({n:forecast(inputs[n],"dual",dual,REL) for n in CAL},targets,CAL)
        rows.append({"family":k,"parameters":dual,"calibration_rmse":score})
        if score is not None:choices.append((score,i,dual))
    best=min(choices) if choices else None
    return {**out,"independent_fit":out.copy(),"nested_endpoints":rows,
            "parameters":best[2] if best else None,"calibration_rmse":best[0] if best else None}


def perturb(obs,sigma,rng):
    if obs is None:return None,False
    paths=[];within=True
    for path in obs.paths:
        row=[]
        for point in path:
            z=[rng.gauss(0,sigma) for _ in point]
            within=within and all(abs(d)<=P["noise_interval_multiplier"]*sigma for d in z)
            row.append(tuple(logistic(logit(x)+d) for x,d in zip(point,z)))
        paths.append(tuple(row))
    return Observation(tuple(paths),obs.a0,obs.eref,obs.dt,obs.base,obs.maxforce,sigma),within


def stress(obs,selected,truth,base_predictions):
    rng=random.Random(P["noise_seed"])
    out={}
    for sigma in P["logit_noise_sd"]:
        by={k:{n:{"complete":0,"max_shift":None,"conditional_bound_draws":0} for n in HELD} for k in FAMILIES}
        for _ in range(P["noise_draws"]):
            for n in HELD:
                noisy,within=perturb(obs[n],sigma,rng)
                for k in FAMILIES:
                    f=forecast(noisy,k,selected[k]["parameters"],FINE_REL)
                    row=by[k][n];row["complete"]+=f is not None
                    row["conditional_bound_draws"]+=within and f is not None
                    d=gap(f,base_predictions[k][n])
                    if d is not None:row["max_shift"]=max(row["max_shift"] or 0.,d)
        out[str(sigma)]=by
    return out


def compare(world,rows,cadence):
    absent=[n for n in CAL if rows[n] is None]
    if absent:
        return {"status":"NOT_EVALUABLE_MISSING_CALIBRATION","missing":absent,
                "heldout_assignments":{n:"NOT_EVALUABLE_NO_CALIBRATION" if rows[n] else "ABSENT_DESIGN" for n in HELD}}
    # Never construct heldout release targets before calibration selection.
    inputs={n:observe(world,rows[n],PRE,cadence)[0] for n in CAL}
    targets={n:source_truth(world,rows[n],PRE,REL) for n in CAL}
    fits={k:fit(k,inputs,targets) for k in FAMILIES}
    fits["dual"]=nested(fits,inputs,targets)
    held={n:source_truth(world,rows[n],PRE,REL) for n in HELD}
    truth={n:source_truth(world,rows[n],FINE,FINE_REL) for n in HELD}
    obs={n:observe(world,rows[n],FINE,cadence)[0] for n in HELD}
    coarse={n:observe(world,rows[n],PRE,cadence)[0] for n in HELD}
    forecasts={k:{n:forecast(obs[n],k,s["parameters"],FINE_REL) for n in HELD} for k,s in fits.items()}
    result={}
    for k,s in fits.items():
        pred=forecasts[k]
        before={n:forecast(coarse[n],k,s["parameters"],REL) for n in HELD}
        starts=[{n:forecast(obs[n],k,x["parameters"],FINE_REL) for n in HELD}
                for x in s["starts"] if x["calibration_rmse"] is not None]
        if len(starts)==1 and not FAMILIES[k]:starts*=2
        result[k]={**s,"predictions":pred,"coarse_predictions":before,
                   "invalid":[n for n in HELD if pred[n] is None],
                   "group_rmse":{g:rmse(pred,truth,ns) for g,ns in GROUPS.items()},
                   "optimizer_sensitivity":{n:gap(starts[0][n],starts[1][n]) if len(starts)==2 else None for n in HELD},
                   "refinement":{n:gap(pred[n],before[n]) for n in HELD}}
    return {"status":"COMPARISON","families":result,"coarse_truth":held,"truth":truth,
            "source_refinement":{n:gap(held[n],truth[n]) for n in HELD},
            "terminal":{n:terminal_diagnostics(obs[n]) for n in HELD},
            "noise":stress(obs,fits,truth,forecasts)}


def pairs(d):
    if d<=0:return {str(s):None for s in P["spreads"]}
    z=NormalDist().inv_cdf(1-P["power_alpha"]/(2*24))+NormalDist().inv_cdf(P["power_target"])
    return {str(s):math.ceil((z*s/d)**2) for s in P["spreads"]}


def close(world,roster,sparse):
    failures=[]
    if any(x is None for x in roster.values()):failures.append("INCOMPLETE_REQUIRED_DESIGN_ROSTER")
    if sparse["status"]!="COMPARISON":return {"failures":failures+["NO_CALIBRATED_COMPARISON"],"groups":{}}
    f=sparse["families"]
    nonstrict_rivals=[k for k in FAMILIES if k not in (world,"dual") and k not in STRICT]
    mandatory=[k for k in FAMILIES if k not in STRICT]
    if any(f[k]["invalid"] for k in mandatory):failures.append("INCOMPLETE_MANDATORY_FORECAST")
    if any(not d or any(x["half_width"] is None or x["half_width"]<P["sparse_terminal_radius_floor"] for x in d)
           for d in sparse["terminal"].values()):failures.append("SPARSE_INTERVAL_WIDTH")
    for group in GROUPS:
        own=f[world]["group_rmse"][group]
        rivals=nonstrict_rivals+[k for k in STRICT if f[k]["group_rmse"][group] is not None]
        if own is None or any(f[k]["group_rmse"][group] is None or not own<f[k]["group_rmse"][group] for k in rivals):
            failures.append("NO_COMPLETE_HISTORY_ADVANTAGE:"+group)
    groups={}
    for group in ("matched","reciprocal"):
        rows={}
        for n in GROUPS[group]:
            # A strict variant complete on this row remains a rival even if
            # another assignment is absent/refused. Never drop valid rows.
            strict_valid=[k for k in STRICT if f[k]["predictions"][n] is not None]
            rivals=nonstrict_rivals+strict_valid
            tested=tuple(mandatory)+tuple(strict_valid)
            opts=[f[k]["optimizer_sensitivity"][n] for k in tested]
            refs=[f[k]["refinement"][n] for k in tested]+[sparse["source_refinement"][n]]
            terminal=[gap(f["strict_"+law]["predictions"][n],f["interval_"+law]["predictions"][n]) for law in ("sharp","external","relaxation")]
            terminal=[v for v in terminal if v is not None]
            noise=[sparse["noise"][str(s)][k][n] for s in P["logit_noise_sd"] for k in tested]
            base=f[world]["predictions"][n]
            complete=base is not None and all(f[k]["predictions"][n] is not None for k in rivals)
            if not complete or any(x is None for x in opts+refs) or any(x["complete"]<P["noise_required_complete"] or x["max_shift"] is None for x in noise):
                rows[n]={"status":"UNRESOLVED_ERROR_OR_FORECAST","power":None};continue
            # The preset envelope sums category maxima; strict refusal never
            # supports superiority, uncertainty-aware rival must be complete.
            error=max(opts)+max(refs[:-1])+refs[-1]+max(terminal,default=0.)+max(x["max_shift"] for x in noise)
            delta=[min(abs(x-f[k]["predictions"][n][j]) for k in rivals) for j,x in enumerate(base)]
            residual=max(delta)-P["error_factor"]*error
            counts=pairs(residual)
            ok=counts[str(P["required_spread"])] is not None and counts[str(P["required_spread"])]<=P["max_pairs"]
            rows[n]={"status":"RESOLVED" if ok else "UNRESOLVED","rivals":rivals,"coordinate_gaps":delta,
                     "diagnostic_envelope":error,"residual":residual,"power":counts}
        if not any(v["status"]=="RESOLVED" for v in rows.values()):failures.append("NO_RESOLVED_COORDINATE:"+group)
        groups[group]=rows
    return {"failures":failures,"groups":groups}


def build_report():
    result={}
    # Design-only outcomes are obtained for both worlds before fitting.
    designs={world:design_world(world) for world in P["worlds"]}
    for world,(attempts,roster) in designs.items():
        rows={n:attempts[i] if i is not None else None for n,i in roster.items()}
        cadences={c:compare(world,rows,c) for c in ("dense","sparse")}
        result[world]={"attempts":attempts,"roster":roster,"cadences":cadences,
                       "closure":close(world,roster,cadences["sparse"])}
    ok=all(not r["closure"]["failures"] for r in result.values())
    names=("claim005_final_screen.py","claim005_final_screen_plan.json","claim005_comparative_controls.py","claim005_comparative_design.py","claim005_ambiture.py","claim005_reciprocal.py")
    return {"scope":P["scope"],"freeze_commit":FREEZE,"plan_sha256":PLAN_SHA,
            "claim005":P["claim005"],"R36-07":P["R36-07"],"attempt003":P["attempt003"],
            "empirical_execution_authorized":False,
            "decision":"POTENTIALLY_FEASIBLE" if ok else "INADEQUATE_DISCRIMINATION_FOR_THIS_SCREEN",
            "source_sha256":{n:hashlib.sha256((ROOT/n).read_bytes()).hexdigest() for n in names},
            "worlds":result}


if __name__=="__main__":
    print(json.dumps(build_report(),sort_keys=True,separators=(",",":"),allow_nan=False))
