"""Step 6.7w: synthetic comparative safeguards. No empirical execution.

Point arithmetic only; all observations are artificial. No learner, private
archive, empirical score, threshold, sample, or authorization is adopted.
"""
from dataclasses import dataclass
from functools import lru_cache
import hashlib
import json
import math
from pathlib import Path
import random
from statistics import NormalDist

from experiments import claim005_ambiture as a
from experiments import claim005_comparative_design as v
from experiments.claim005_reciprocal import simpson

CAL, HELD, ROSTER = v.CAL, v.HELD, v.ROSTER
CONTROLS = ("nonpositive_discrepancy", "equal_weighted_discrepancy", "reciprocal_A")
MATCHED = tuple(n for n in ROSTER if n.startswith("matched_"))
OBS = 32                       # readings per pulse; independent of solver grid
PRE, FINE_PRE = 128, 256
REL, FINE_REL = 100, 200
FIT_ROUNDS = 12
SIGMA = 3e-4                  # illustrative only, not a registered threshold
# Deliberately off the old rate/gain grids; fixed before fitting.
WORLDS = {
    "conditional_sharp": ("conditional", "sharp", (.83, .89)),
    "conditional_external": ("conditional", "external", (1.27, .84)),
    "autonomous_sharp": ("autonomous", "sharp", (.83, .89)),
    "autonomous_external": ("autonomous", "external", (1.27, .84)),
}
# Equal rate/gain bounds wherever that meaning is shared. Other coordinates
# have their own physically appropriate bounds, mapped to the same unit box.
RATE, GAIN = (.25, 4.), (.1, 1.)
BOUNDS = {
    "zero": (),
    "sharp": (RATE, GAIN),
    "external": (RATE, GAIN),
    "affine": (RATE, GAIN),
    "dual": (RATE, GAIN, RATE, GAIN, (0., 1.)),
    "bounded_accumulator": ((0., 4.),),
    "terminal_sharp": (RATE, GAIN),
    "terminal_external": (RATE, GAIN),
    "observable_history": ((-4., 4.),)*3,
    "terminal_drift": (),
}


@dataclass(frozen=True)
class Observation:
    paths: tuple
    a0: float
    eref: float
    dt: float


def field(s, kind, p, eref, a0, force):
    c, e, *h = s
    v.state_check((c, e))
    if kind == "bounded_accumulator":
        z = h[0]
        if not math.isfinite(z):
            raise ValueError("nonfinite accumulator")
        # Signed cumulative exposure, mapped continuously into the cube.
        # Both directions retain the original A0 at z=0, including boundaries.
        latent = squash(a0, z)
        ds = (-p[0]*(e-eref),)
    elif kind == "dual":
        r, g, r2, g2, w = p
        v.state_check(h)
        latent = w*h[0]+(1-w)*h[1]
        ds = (r*(1-g*max(e-c, 0.)-h[0]), r2*(1-g2*e-h[1]))
    else:
        r, g = p
        latent = v.state_check(h)[0]
        ds = (r*(1-g*v.target(kind,c,e,0.)-latent),)
    return (*a.rhs(a.P, (c,e,latent), force)[:2], *ds)


def squash(a0, z):
    t = math.tanh(z)
    return a0 + (1-a0 if z >= 0 else a0)*t


def rk(s, kind, p, eref, a0, f, t, dt):
    def d(x, u):
        return field(x, kind, p, eref, a0, f(u))
    k1=d(s,t); k2=d(a._add(s,k1,dt/2),t+dt/2)
    k3=d(a._add(s,k2,dt/2),t+dt/2); k4=d(a._add(s,k3,dt),t+dt)
    y=tuple(x+dt*(k+2*l+2*m+n)/6 for x,k,l,m,n in zip(s,k1,k2,k3,k4))
    v.state_check(y[:2] if kind=="bounded_accumulator" else y)
    if not all(map(math.isfinite,y)):
        raise ValueError("nonfinite state")
    return y


def prepare(initial, base, amps, duration, steps, kind, p):
    if steps<OBS or steps%OBS or min(amps)+base<=0:
        raise ValueError("invalid preparation schedule")
    s=tuple(initial)
    path=[s]; dt=duration/steps
    for amp in amps:
        f=lambda t: base+amp*math.sin(math.pi*t/duration)**2
        for i in range(steps):
            s=rk(s,kind,p,initial[1],initial[2],f,i*dt,dt)
            path.append(s)
    return tuple(path)


def match_second(row, kind, p):
    """Only the preparation endpoint enters this fixed, two-variable search.

    Fix branch I and branch II's first pulse; enforce zero-sum exposure,
    solve two C/E constraints. The design is frozen at PRE. No release is
    simulated. Never replace a refusal with an unmatched 'matched' row.
    """
    initial, base, duration = row["initial"],row["base_force"],row["pulse_duration"]
    first, second = row["amplitudes"]
    target=prepare(initial,base,first,duration,PRE,kind,p)[-1][:2]
    start=second[0]
    def amps(w):
        return (start,*w,-math.fsum((start,*w)))
    def err(w):
        end=prepare(initial,base,amps(w),duration,PRE,kind,p)[-1]
        return [end[i]-target[i] for i in range(2)]
    w=list(second[1:3])
    for _ in range(20):
        residual=err(w)
        if max(map(abs,residual))<1e-11:
            return tuple(first),amps(w)
        columns=[]
        for j in range(2):
            x=w.copy(); y=w.copy(); x[j]+=1e-5; y[j]-=1e-5
            columns.append([(r-s)/2e-5 for r,s in zip(err(x),err(y))])
        delta=a._solve(tuple(zip(*columns)),[-x for x in residual])
        for k in range(16):
            trial=[x+d*2**(-k) for x,d in zip(w,delta)]
            if min(amps(trial))+base>0 and max(map(abs,err(trial)))<max(map(abs,residual)):
                w=trial; break
        else:
            raise ValueError("no improving matching step")
    raise ValueError("matching did not converge")


@lru_cache(maxsize=None)
def design(world,name):
    mode,kind,p=WORLDS[world]
    row=v.fixture_rows()[name]
    if mode=="autonomous" and name in MATCHED:
        try:
            return match_second(row,kind,p),"AUTONOMOUS_MATCHED"
        except (ValueError,ArithmeticError) as exc:
            return None,"MATCH_REFUSAL: "+str(exc)
    return tuple(map(tuple,row["amplitudes"])),(
        "FIXED_CONTROL_SCHEDULE" if mode=="autonomous" else "CONDITIONAL_FIXED_SCHEDULE")


@lru_cache(maxsize=None)
def preparation(world,name,steps):
    """Separate observable data from source-only hidden endpoints and truth."""
    schedule,status=design(world,name)
    if schedule is None:
        return None,None,status
    row=v.fixture_rows()[name]
    mode,kind,p=WORLDS[world]
    pk,pp=(kind,p) if mode=="autonomous" else ("sharp",(1.,1.))
    try:
        paths=tuple(prepare(row["initial"],row["base_force"],amps,
            row["pulse_duration"],steps,pk,pp) for amps in schedule)
        obs=Observation(tuple(tuple(s[:2] for s in path[::steps//OBS])
            for path in paths),row["initial"][2],row["initial"][1],
            row["pulse_duration"]/OBS)
        if mode=="autonomous":
            hidden=tuple((s[-1][2],) for s in paths)
        else:
            # Conditional source integrates the continuous prep at the solver
            # grid, rather than the downsampled forecaster's observation grid.
            source=Observation(tuple(tuple(s[:2] for s in path) for path in paths),
                obs.a0,obs.eref,row["pulse_duration"]/steps)
            hidden=onsets(source,kind,p)
        return obs,hidden,status
    except (ValueError,ArithmeticError) as exc:
        return None,None,"PREPARATION_REFUSAL: "+str(exc)


def slope(path,dt,j):
    x,y,z,w=(s[j] for s in path[-4:])
    return (11*w-18*z+9*y-2*x)/(6*dt)


def terminal_latent(path,dt):
    c,e=path[-1]
    if not 0<c<1:
        raise ValueError("terminal slope requires interior Candature")
    estimate=(slope(path,dt,0)+a.P.gamma*e*c)/(a.P.alpha*c*(1-c))
    return v.state_check((estimate,))[0]


def onsets(obs,kind,p):
    if kind.startswith("terminal_"):
        return tuple((terminal_latent(path,obs.dt),) for path in obs.paths)
    if kind=="bounded_accumulator":
        return tuple((-p[0]*simpson((e-obs.eref for c,e in path),obs.dt),)
                     for path in obs.paths)
    def replay(path,k,r,g):
        n=len(path)-1
        return 1+(obs.a0-1)*math.exp(-r*n*obs.dt)-r*g*simpson(
            (math.exp(-r*(n-i)*obs.dt)*v.target(k,c,e,0.)
             for i,(c,e) in enumerate(path)),obs.dt)
    if kind=="dual":
        return tuple((replay(path,"sharp",p[0],p[1]),
                      replay(path,"external",p[2],p[3])) for path in obs.paths)
    return tuple((replay(path,kind,*p),) for path in obs.paths)


def release(obs,kind,p,steps,hidden):
    if steps<=0 or steps%10:
        raise ValueError("incomplete release clock")
    kind=kind.removeprefix("terminal_")
    starts=tuple((*path[-1],*h) for path,h in zip(obs.paths,hidden))
    states=starts; result=[]
    for i in range(1,steps+1):
        states=tuple(rk(s,kind,p,obs.eref,obs.a0,lambda t:0.,0.,1/steps)
                     for s in states)
        if i in {round(t*steps) for t in v.CLOCKS}:
            result.extend((states[1][j]-starts[1][j])-(states[0][j]-starts[0][j])
                          for j in range(2))
    return tuple(result)


def forecast(obs,kind,p,steps):
    if obs is None:
        return None
    try:
        if kind=="zero":
            return (0.,)*6
        if kind in ("observable_history","terminal_drift"):
            # No Objectiva coupling or latent reconstruction. Shared fitted
            # coefficients across both coordinates/clocks, to avoid one free
            # regression per output on only two calibration pairs.
            x,y=obs.paths
            ds=[slope(y,obs.dt,j)-slope(x,obs.dt,j) for j in range(2)]
            onset=[y[-1][j]-x[-1][j] for j in range(2)]
            mean=[math.fsum(vv[j]-uu[j] for uu,vv in zip(x,y))/len(x)
                  for j in range(2)]
            if kind=="terminal_drift":
                return tuple(t*ds[j] for t in v.CLOCKS for j in range(2))
            return tuple(p[0]*t*ds[j]+(1-math.exp(-t))*(p[1]*onset[j]+p[2]*mean[j])
                         for t in v.CLOCKS for j in range(2))
        return release(obs,kind,p,steps,onsets(obs,kind,p))
    except (ValueError,ArithmeticError):
        return None


def truth(world,name,pre,rel):
    obs,hidden,_=preparation(world,name,pre)
    if obs is None:
        return None
    _,kind,p=WORLDS[world]
    try:
        return release(obs,kind,p,rel,hidden)
    except (ValueError,ArithmeticError):
        return None


def loss(pred,targets,names):
    return v.risk(pred,targets,names)


def fit(kind,inputs,targets,steps=REL):
    """Common deterministic bounded coordinate search, no generator metadata.

    Both starts, every coordinate, and twelve rounds use the same rules.
    Budget scales with parameter count; this is not a global certificate or
    equal-compute diagnostic. No heldout key can reach selection.
    """
    if set(inputs)!=set(CAL) or set(targets)!=set(CAL):
        raise ValueError("calibration roster must exclude held-out data")
    bounds=BOUNDS[kind]; k=len(bounds); trials={}; refusals={n:0 for n in CAL}
    def physical(u):
        return tuple(lo+(hi-lo)*x for (lo,hi),x in zip(bounds,u))
    def evaluate(u):
        if u not in trials:
            p=physical(u)
            pred={n:forecast(inputs[n],kind,p,steps) for n in CAL}
            invalid=tuple(n for n in CAL if pred[n] is None)
            for n in invalid:
                refusals[n]+=1
            trials[u]=(loss(pred,targets,CAL),invalid)
        value=trials[u][0]
        return (math.inf if value is None else value,u)
    for start in ((.33,)*k,(.67,)*k) if k else ((),):
        u=start; radius=.25
        evaluate(u)
        for _ in range(FIT_ROUNDS if k else 0):
            candidates=[u]
            for j in range(k):
                for sign in (-1,1):
                    x=list(u); x[j]=min(1.,max(0.,x[j]+sign*radius))
                    candidates.append(tuple(x))
            new=min(candidates,key=evaluate)
            if evaluate(new)[0]<evaluate(u)[0]:
                u=new
            else:
                radius/=2
    valid=[(z[0],u) for u,z in trials.items() if z[0] is not None]
    best=min(valid) if valid else None
    return {"parameters":physical(best[1]) if best else None,
            "calibration_loss":best[0] if best else None,
            "calibration_trials":len(trials),
            "invalid_trial_counts":refusals,
            "exact_ties":sum(x[0]==best[0] for x in valid) if best else 0,
            "parameter_count":k,
            # A declared scale sensitivity, not an empirical selected score.
            "illustrative_penalized_calibration":best[0]+2*k*SIGMA**2/12 if best else None}


def nested_endpoint_control(selected,inputs,targets,steps=REL):
    """Calibration-only nested endpoint safeguard, not a new search on holdout.

    Keep the independent search record, then check its two exactly nested
    fits. Otherwise optimizer failure could masquerade as a parsimony win.
    """
    if set(inputs)!=set(CAL) or set(targets)!=set(CAL):
        raise ValueError("calibration roster must exclude held-out data")
    sharp=selected["sharp"]["parameters"]; external=selected["external"]["parameters"]
    default=(1.,.5)  # inactive component, not fitted to truth
    original=selected["dual"]
    records=[]
    for member,p in (("sharp",sharp),("external",external)):
        if p is None:
            records.append({"member":member,"parameters":None,"loss":None}); continue
        params=(*p,*default,1.) if member=="sharp" else (*default,*p,0.)
        pred={n:forecast(inputs[n],"dual",params,steps) for n in CAL}
        records.append({"member":member,"parameters":params,
                        "loss":loss(pred,targets,CAL),"invalid":[n for n in CAL if pred[n] is None]})
    choices=[(original["calibration_loss"],0,original["parameters"])] if original["calibration_loss"] is not None else []
    choices.extend((r["loss"],i,r["parameters"]) for i,r in enumerate(records,1) if r["loss"] is not None)
    best=min(choices) if choices else None
    return {**original,"independent_search_parameters":original["parameters"],
            "independent_search_loss":original["calibration_loss"],
            "nested_calibration_endpoints":records,
            "selection_source":("independent_search","sharp_endpoint","external_endpoint")[best[1]] if best else None,
            "parameters":best[2] if best else None,"calibration_loss":best[0] if best else None,
            "illustrative_penalized_calibration":best[0]+2*original["parameter_count"]*SIGMA**2/12 if best else None}


def maxgap(x,y):
    return max(abs(a-b) for a,b in zip(x,y)) if x is not None and y is not None else None


def power_budget(gap,alpha=.05):
    """Optimistic one-coordinate, fixed alternative, known Gaussian SD.

    The sufficient z-sum approximation is not fitted-model selection power.
    Bonferroni family size 30 spans all heldout coordinates.
    """
    if gap is None or gap==0:
        return None
    z=NormalDist().inv_cdf(1-alpha/(2*30))+NormalDist().inv_cdf(.8)
    out={}
    for s in (1e-3,3e-3,1e-2):
        out[str(s)] = math.ceil((z*s/gap)**2)
    return out


def compare(world):
    # Only calibration preparation and truth are computed before fitting.
    obs={n:preparation(world,n,PRE)[0] for n in CAL}
    cal={n:truth(world,n,PRE,REL) for n in CAL}
    selections={k:fit(k,obs,cal) for k in BOUNDS}
    selections["dual"]=nested_endpoint_control(selections,obs,cal)
    def order(key):
        return sorted((k for k,s in selections.items() if s[key] is not None),
                      key=lambda k:(selections[k][key],k))
    cal_order=order("calibration_loss")
    penalized_order=order("illustrative_penalized_calibration")
    held={n:truth(world,n,PRE,REL) for n in HELD}
    fine={n:truth(world,n,FINE_PRE,FINE_REL) for n in HELD}
    _,generator_kind,generator_parameters=WORLDS[world]
    # Oracle-parameter discrepancy is a post-selection audit of observation
    # cadence and numerical drift, never an optimization candidate.
    oracle={n:forecast(preparation(world,n,FINE_PRE)[0],generator_kind,
                       generator_parameters,FINE_REL) for n in HELD}
    report={}
    for k,s in selections.items():
        p=s["parameters"]
        pred={n:forecast(preparation(world,n,PRE)[0],k,p,REL)
              if p is not None else None for n in HELD}
        refined={n:forecast(preparation(world,n,FINE_PRE)[0],k,p,FINE_REL)
                 if p is not None else None for n in HELD}
        report[k]={**s,"heldout_loss":loss(pred,held,HELD),
                  "refined_heldout_loss":loss(refined,fine,HELD),
                  "reciprocal_control_loss":loss(pred,held,CONTROLS),
                  "refined_control_loss":loss(refined,fine,CONTROLS),
                  "heldout_invalid":[n for n in HELD if pred[n] is None or refined[n] is None],
                  "rows":{n:{"forecast":pred[n],"refined_forecast":refined[n],
                             "max_gap":maxgap(refined[n],fine[n]),
                             "refinement":maxgap(pred[n],refined[n]),
                             "single_coordinate_pairs":power_budget(maxgap(refined[n],fine[n]))}
                          for n in HELD}}
    # Difference of the two frozen reduced forecasts is not a statistical
    # effect estimate; it gives a separate optimistic resolution diagnostic.
    discrimination={}
    for n in HELD:
        x=report["sharp"]["rows"][n]["refined_forecast"]
        y=report["external"]["rows"][n]["refined_forecast"]
        gap=maxgap(x,y)
        discrimination[n]={"frozen_model_max_gap":gap,
                           "source_max_contrast":max(map(abs,fine[n])) if fine[n] else None,
                           "single_coordinate_pairs":power_budget(gap)}
    prep={}
    for n in ROSTER:
        o,h,status=preparation(world,n,FINE_PRE)
        schedule,_=design(world,n)
        prep[n]={"status":status,"schedule":schedule,
                 "onset_mismatch":tuple(y-x for x,y in zip(o.paths[0][-1],o.paths[1][-1])) if o else None,
                 "terminal_latent": [safe_terminal(path,o.dt) for path in o.paths] if o else None,
                 "generator_onset_latent":h,
                 "truth_refinement":maxgap(held.get(n),fine.get(n)),
                 "source_only_discontinuity":discontinuity(world,n,o,h,schedule)}
    return {"preparation":prep,"calibration_truth":cal,"heldout_truth":held,
            "refined_truth":fine,"families":report,
            "calibration_order":cal_order,"illustrative_penalized_order":penalized_order,
            "discrimination":discrimination,
            "oracle_parameter_observation_replay_loss":loss(oracle,fine,HELD),
            "oracle_parameter_observation_replay":oracle}


def discontinuity(world,name,obs,hidden,schedule):
    """Source-only diagnostic, never an input to any forecast or fit.

    The latent prep endpoint is not changed in an autonomous world. In a
    conditional world it is replaced; C' does not directly depend on force.
    """
    if obs is None:
        return None
    mode,kind,p=WORLDS[world]
    row=v.fixture_rows()[name]
    pk,pp=(kind,p) if mode=="autonomous" else ("sharp",(1.,1.))
    rows=[]
    for amps,h,path in zip(schedule,hidden,obs.paths):
        full=prepare(row["initial"],row["base_force"],amps,row["pulse_duration"],
                     FINE_PRE,pk,pp)
        c,e,prior=full[-1]
        jump=a.rhs(a.P,(c,e,h[0]),0.)[0]-a.rhs(a.P,(c,e,prior),row["base_force"])[0]
        estimates={}
        for cadence in (OBS,128,FINE_PRE):
            readings=tuple(x[:2] for x in full[::FINE_PRE//cadence])
            estimate=safe_terminal(readings,row["pulse_duration"]/cadence)
            estimates[str(cadence)]={"estimate":estimate,
                                      "abs_error_to_preparation_latent":abs(estimate-prior)
                                      if estimate is not None else None}
        rows.append({"C_derivative_jump":jump,"preparation_latent":prior,
                     "terminal_cadence_sensitivity":estimates})
    return rows


def safe_terminal(path,dt):
    try:
        return terminal_latent(path,dt)
    except (ValueError,ArithmeticError):
        return None


def noise_sensitivity(world,report,draws=32):
    """Localized terminal-reading stress, not population or selection power.

    Same independent seeded last-four-coordinate noise is supplied to each
    frozen forecaster, no refit or clipping. No observations before those
    four readings are perturbed; target truth is unchanged.
    """
    roster=HELD; rng=random.Random(6719)
    families=("sharp","external","terminal_sharp","terminal_external","observable_history")
    result={}
    for sigma in (0.,1e-8,1e-6,1e-4):
        accum={k:{"complete":0,"refused":0,"sum_loss":0.,"control_complete":0,
                  "control_sum_loss":0.,"row_refusals":dict.fromkeys(roster,0)} for k in families}
        for _ in range(draws):
            noisy={}
            for n in roster:
                obs=preparation(world,n,PRE)[0]
                if obs is None:
                    noisy[n]=None; continue
                paths=tuple(path[:-4]+tuple(tuple(x+rng.gauss(0,sigma) for x in s)
                                  for s in path[-4:]) for path in obs.paths)
                if any(not 0<=x<=1 for path in paths for s in path[-4:] for x in s):
                    noisy[n]=None
                else:
                    noisy[n]=Observation(paths,obs.a0,obs.eref,obs.dt)
            for k in families:
                p=report["families"][k]["parameters"]
                pred={n:forecast(noisy[n],k,p,REL) if p is not None else None for n in roster}
                score=loss(pred,report["heldout_truth"],roster)
                control=loss(pred,report["heldout_truth"],CONTROLS)
                d=accum[k]
                for n in roster:
                    d["row_refusals"][n]+=pred[n] is None
                if score is None:
                    d["refused"]+=1
                else:
                    d["complete"]+=1; d["sum_loss"]+=score
                if control is not None:
                    d["control_complete"]+=1; d["control_sum_loss"]+=control
        for d in accum.values():
            total=d.pop("sum_loss"); control_total=d.pop("control_sum_loss")
            d["conditional_mean_loss"]=total/d["complete"] if d["complete"] else None
            d["conditional_control_mean_loss"]=control_total/d["control_complete"] if d["control_complete"] else None
        result[str(sigma)]=accum
    return result


def build_report():
    worlds={w:compare(w) for w in WORLDS}
    root=Path(__file__).parent
    names=("claim005_comparative_controls.py","claim005_comparative_design.py",
           "claim005_ambiture.py","claim005_boundary.py","claim005_reciprocal.py",*v.SOURCES)
    return {"scope":"SYNTHETIC_POINT_ONLY","execution_authorized":False,
            "claim005":"PROPOSED","R36-07":"OPEN","attempt003":"LOCKED",
            "generator_specs":WORLDS,"bounds":BOUNDS,"fit_rounds":FIT_ROUNDS,
            "observation_steps_per_pulse":OBS,"solver_resolution":[PRE,FINE_PRE,REL,FINE_REL],
            "calibration":CAL,"heldout":HELD,"controls":CONTROLS,
            "illustrative_penalty_sigma":SIGMA,
            "source_sha256":{n:hashlib.sha256((root/n).read_bytes()).hexdigest() for n in names},
            "worlds":worlds,
            "terminal_noise_stress":{w:noise_sensitivity(w,worlds[w]) for w in WORLDS}}


if __name__=="__main__":
    print(json.dumps(build_report(),sort_keys=True,separators=(",",":"),allow_nan=False))
