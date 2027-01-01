"""Step 6.7v: synthetic conditional-release comparison, never learner training.

All preparation inputs come from fixed public ODE design fixtures. Alternate
worlds generate conditional releases on the *same* observable preparation
histories, not autonomous population simulations. No empirical estimator,
sample registration, architecture, score or execution is adopted.
"""
from dataclasses import asdict, dataclass
from functools import lru_cache
from itertools import product
from pathlib import Path
import hashlib
import json
import math

from experiments import claim005_ambiture as a
from experiments import claim005_boundary as b
from experiments.claim005_reciprocal import simpson

CLOCKS = (.1, .5, 1.)
COARSE_PREP = 1024
FINE_PREP = 2048
COARSE_RELEASE = 200
FINE_RELEASE = 400
CAL = ("matched_0.15", "matched_0.25")
HELD = ("matched_0.35", "matched_0.40", "nonpositive_discrepancy",
        "equal_weighted_discrepancy", "reciprocal_A")
ROSTER = CAL + HELD
SOURCES = ("claim005_ambiture_report.json", "claim005_boundary_report.json",
           "claim005_reciprocal_report.json")


@dataclass(frozen=True, order=True)
class Spec:
    kind: str
    rate: float = 1.
    gain: float = 1.
    width: float = 0.
    rate2: float = 1.
    weight: float = 1.


def fixture_rows():
    root = Path(__file__).parent
    old, boundary, reciprocal = (json.loads((root/f).read_text()) for f in SOURCES)
    rows = {r["name"]: r for r in old["fixtures"]}
    rows["matched_0.40"] = boundary["fourth_fixture"]
    rows["reciprocal_A"] = reciprocal["family_A"]
    if set(rows) != set(ROSTER):
        raise ValueError("public fixture inventory mismatch")
    return rows


@lru_cache(maxsize=16)
def observable_inputs(name, steps):
    row = fixture_rows()[name]
    initial = tuple(row["initial"])
    paths = tuple(tuple((c,e) for c,e,_ in a.prepare(
        initial,row["base_force"],amps,row["pulse_duration"],steps))
        for amps in row["amplitudes"])
    if len(paths)!=2 or len(paths[0])!=len(paths[1]):
        raise ValueError("paired preparation grid mismatch")
    # A0 is artificial design metadata, identical for all forecasters.
    # No prepared hidden state or held-out release is supplied.
    return paths,initial[2],initial[1],row["pulse_duration"]/steps


def target(kind,c,e,width):
    if kind=="sharp":
        return max(e-c,0.)
    if kind=="external":
        return e
    if kind=="affine":
        return (1.+e-c)/2
    if kind=="rounded":
        return b.rounded_discrepancy(e-c,width)
    raise ValueError("unknown target")


@lru_cache(maxsize=512)
def exposure_features(name, steps, kind, rate, width):
    paths, _, _, dt = observable_inputs(name,steps)
    n=len(paths[0])-1
    return tuple(simpson((math.exp(-rate*(n-i)*dt)*target(kind,c,e,width)
                          for i,(c,e) in enumerate(path)),dt) for path in paths)


def latent_onsets(name, steps, spec):
    paths, a0, eref, dt = observable_inputs(name,steps)
    if spec.kind in ("instantaneous","zero"):
        return ((),())
    if spec.kind=="accumulator":
        # Centering by the shared initial E makes a finite-window
        # extension whose *contrast* obeys the earlier accumulator law.
        # No clipping when this extension leaves the cube.
        return tuple((a0-spec.gain*simpson((e-eref for c,e in p),dt),)
                     for p in paths)
    def component(kind, rate, width):
        t=(len(paths[0])-1)*dt
        base=1.+(a0-1.)*math.exp(-rate*t)
        return tuple(base-rate*spec.gain*q for q in
                     exposure_features(name,steps,kind,rate,width))
    if spec.kind=="dual":
        return tuple(zip(component("sharp",spec.rate,0.),
                         component("external",spec.rate2,0.)))
    return tuple((h,) for h in component(spec.kind,spec.rate,spec.width))


def state_check(s):
    if not all(math.isfinite(x) and 0<=x<=1 for x in s):
        raise ValueError("latent or observable cube refusal")
    return s


def derivative(s,spec,eref):
    c,e,*h=state_check(s)
    if spec.kind=="instantaneous":
        latent=1.-spec.gain*max(e-c,0.)
        dh=()
    elif spec.kind=="dual":
        latent=spec.weight*h[0]+(1.-spec.weight)*h[1]
        dh=(spec.rate*(1.-spec.gain*max(e-c,0.)-h[0]),
            spec.rate2*(1.-spec.gain*e-h[1]))
    elif spec.kind=="accumulator":
        latent=h[0]
        dh=(-spec.gain*(e-eref),)
    else:
        latent=h[0]
        dh=(spec.rate*(1.-spec.gain*target(spec.kind,c,e,spec.width)-h[0]),)
    # Zero common effective force is prescribed in these synthetic releases.
    # This is NOT identification of the real learner's release force.
    dc,de,_=a.rhs(a.P,(c,e,latent),0.)
    return (dc,de,*dh)


def rk4(s,spec,eref,dt):
    f=lambda z:derivative(z,spec,eref)
    k1=f(s); k2=f(a._add(s,k1,dt/2))
    k3=f(a._add(s,k2,dt/2)); k4=f(a._add(s,k3,dt))
    return state_check(tuple(x+dt*(u+2*v+2*w+z)/6
                             for x,u,v,w,z in zip(s,k1,k2,k3,k4)))


@lru_cache(maxsize=4096)
def forecast(name,spec,prep_steps,release_steps):
    """Conditional paired increment vector (C,E at each frozen clock)."""
    if type(release_steps) is not int or release_steps<=0 or release_steps%10:
        raise ValueError("all release clocks must be represented exactly")
    paths, _, eref, _=observable_inputs(name,prep_steps)
    if spec.kind=="zero":
        return (0.,)*len(CLOCKS)*2
    try:
        latents=latent_onsets(name,prep_steps,spec)
        states=tuple(state_check((*p[-1],*h)) for p,h in zip(paths,latents))
        start=states
        checks={round(t*release_steps) for t in CLOCKS}
        results=[]
        for i in range(1,release_steps+1):
            states=tuple(rk4(s,spec,eref,1./release_steps) for s in states)
            if i in checks:
                results.extend((states[1][j]-start[1][j])-
                               (states[0][j]-start[0][j]) for j in range(2))
        if len(results)!=2*len(CLOCKS):
            raise ValueError("incomplete release inventory")
        return tuple(results)
    except (ValueError,ArithmeticError):
        # Explicit no prediction. Never trim the fixture from the score.
        return None


def families():
    out={"zero":(Spec("zero"),),
         "instantaneous":tuple(Spec("instantaneous",gain=g) for g in (.5,.75,1.)),
         "accumulator":tuple(Spec("accumulator",gain=g) for g in (0.,.01,.05,.1,.5,1.,2.2))}
    for kind in ("sharp","external","affine"):
        out[kind]=tuple(Spec(kind,r,g) for r,g in product((.25,.5,1.,2.,4.),(.5,.75,1.)))
    out["rounded"]=tuple(Spec("rounded",r,g,w) for r,g,w in
                         product((.5,1.,2.),(.75,1.),(.0001,.05,.2)))
    out["dual"]=tuple(Spec("dual",r,1.,0.,s,w) for r,s,w in
                      product((.5,1.,2.),(.5,1.,2.),(0.,.5,1.)))
    return out


# Generator labels are known only for *synthetic* design validation.
WORLDS={"sharp_world":Spec("sharp"),"external_world":Spec("external"),
        "rounded_world":Spec("rounded",width=.05)}


def risk(predictions,truth,names):
    names=tuple(names)
    if not names or any(predictions.get(k) is None or truth.get(k) is None
                        for k in names):
        return None
    if any(len(predictions[k])!=2*len(CLOCKS) or len(truth[k])!=2*len(CLOCKS)
           for k in names):
        raise ValueError("wrong outcome inventory")
    rows=[(x-y)**2 for k in names for x,y in zip(predictions[k],truth[k])]
    return math.fsum(rows)/len(rows)


def series(spec,names,pre,rel):
    return {n:forecast(n,spec,pre,rel) for n in names}


def select(candidates,calibration,pre,rel):
    """Only CAL names enter selection, independent of held-out targets."""
    if set(calibration)!=set(CAL):
        raise ValueError("calibration roster must exclude held-out data")
    records=[]
    for s in candidates:
        predictions=series(s,CAL,pre,rel)
        records.append({"spec":asdict(s),"loss":risk(predictions,calibration,CAL),
                        "invalid":[n for n in CAL if predictions[n] is None]})
    valid=[(v["loss"],i) for i,v in enumerate(records) if v["loss"] is not None]
    return (candidates[min(valid)[1]] if valid else None),records


def comparison(generator,pre=COARSE_PREP,rel=COARSE_RELEASE):
    cal=series(generator,CAL,pre,rel)
    if any(x is None for x in cal.values()):
        raise ValueError("incomplete artificial calibration outcomes")
    selections={k:select(grid,cal,pre,rel) for k,grid in families().items()}
    # Held-out outcomes only constructed after every calibration selection.
    truth=series(generator,HELD,pre,rel)
    fine_truth=series(generator,HELD,FINE_PREP,FINE_RELEASE)
    if any(x is None for x in (*truth.values(),*fine_truth.values())):
        raise ValueError("invalid artificial held-out generator")
    out={}
    for k,(selected,records) in selections.items():
        pred=series(selected,HELD,pre,rel) if selected else dict.fromkeys(HELD)
        fine=series(selected,HELD,FINE_PREP,FINE_RELEASE) if selected else dict.fromkeys(HELD)
        def maximum(x,y):
            return max(abs(v-w) for v,w in zip(x,y)) if x is not None and y is not None else None
        rows={n:{"forecast":pred[n],"max_abs_gap":maximum(pred[n],truth[n]),
                 "optimistic_normalized_reading_error_budget":(
                     maximum(pred[n],truth[n])/8 if pred[n] is not None else None),
                 "forecast_refinement_max_abs":maximum(pred[n],fine[n]),
                 "valid":pred[n] is not None and fine[n] is not None}
              for n in HELD}
        minimum=min((r["loss"] for r in records if r["loss"] is not None),default=None)
        out[k]={"selected":asdict(selected) if selected else None,
                "calibration_records":records,"minimum_calibration_loss":minimum,
                "exact_point_minimum_ties":sum(r["loss"]==minimum for r in records)
                    if minimum is not None else 0,
                "heldout_loss":risk(pred,truth,HELD),
                "refined_heldout_loss_same_selection":risk(fine,fine_truth,HELD),
                "heldout_invalid":[n for n in HELD if not rows[n]["valid"]],
                "heldout":rows}
    return {"generator":asdict(generator),"calibration_truth":cal,
            "heldout_truth":truth,"truth_refinement_max_abs":
            max(abs(x-y) for n in HELD for x,y in zip(truth[n],fine_truth[n])),
            "families":out}


def build_report():
    root=Path(__file__).parent
    onsets={}
    for n in ROSTER:
        paths,_,_,dt=observable_inputs(n,COARSE_PREP)
        x,y=paths
        onsets[n]={"initial_metadata_A0":observable_inputs(n,COARSE_PREP)[1],
                   "observable_onsets":[x[-1],y[-1]],
                   "integrated_delta_E":simpson((v[1]-u[1] for u,v in zip(x,y)),dt),
                   "weighted_delta_positive_discrepancy":
                       exposure_features(n,COARSE_PREP,"sharp",1.,0.)[1]-
                       exposure_features(n,COARSE_PREP,"sharp",1.,0.)[0]}
    names=("claim005_comparative_design.py","claim005_ambiture.py",
           "claim005_boundary.py","claim005_reciprocal.py",*SOURCES)
    return {"scope":"CONDITIONAL_SYNTHETIC_POINT_ONLY",
            "execution_authorized":False,"claim005":"PROPOSED",
            "registered_n":None,"population_variance_established":False,
            "calibration":CAL,"heldout":HELD,"clock":CLOCKS,
            "source_hashes":{**{n:hashlib.sha256((root/n).read_bytes()).hexdigest() for n in names},
                             "objectiva/dynamics.py":hashlib.sha256((root.parent/"objectiva/dynamics.py").read_bytes()).hexdigest()},
            "grids":{"preparation":[COARSE_PREP,FINE_PREP],"release":[COARSE_RELEASE,FINE_RELEASE]},
            "parameters":asdict(a.P),"onsets":onsets,
            "candidate_counts":{k:len(v) for k,v in families().items()},
            "declared_varied_parameters":{"zero":0,"instantaneous":1,"accumulator":1,
                "sharp":2,"external":2,"affine":2,"rounded":3,"dual":3},
            "worlds":{k:comparison(s) for k,s in WORLDS.items()}}


if __name__=="__main__":
    print(json.dumps(build_report(),separators=(",",":"),sort_keys=True,allow_nan=False))
