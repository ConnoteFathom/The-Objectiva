"""Step 6.7k reciprocal synthetic controls and exact nominal dwell.

Numerical designs, not validated measurements or interval reachability proofs.
The accumulator is a conditional contrast, not an autonomous cube model.
"""
import hashlib
import json
import math
from pathlib import Path

from experiments import claim005_ambiture as a
from experiments import claim005_boundary as b

BASE = "ad28d1f387fb676395724ffae64969d6faacfd3b"
LEFT = (.15, -.2, .1, -.1, .05)
FIRST = .19


def simpson(values, dt):
    values = tuple(values)
    if len(values) < 3 or len(values) % 2 != 1 or not math.isfinite(dt) or dt <= 0:
        raise ValueError("positive step and even interval count required")
    return dt * math.fsum((1 if i in (0, len(values)-1) else 4 if i%2 else 2)*v
                          for i,v in enumerate(values))/3


def exposure(left, right, dt):
    if len(left) != len(right):
        raise ValueError("matched trajectory grids required")
    return simpson((y[1]-x[1] for x,y in zip(left,right)), dt)


def discrepancy(left, right, dt):
    if len(left) != len(right):
        raise ValueError("matched trajectory grids required")
    n = len(left)-1
    return simpson((math.exp(-a.P.eta*(n-i)*dt) *
                    (max(y[1]-y[0],0)-max(x[1]-x[0],0))
                    for i,(x,y) in enumerate(zip(left,right))),dt)


def search(c, duration, steps, guess=None):
    """Fix first and total amplitude, match C,E, integral E by damped Newton."""
    initial,base=a.equilibrium(c)
    ref=a.prepare(initial,base,LEFT,duration,steps)
    target=(*ref[-1][:2],simpson((s[1] for s in ref),duration/steps))
    def amplitudes(v):
        return (FIRST,*v,-math.fsum((FIRST,*v)))
    def errors(v):
        path=a.prepare(initial,base,amplitudes(v),duration,steps)
        measured=(*path[-1][:2],simpson((s[1] for s in path),duration/steps))
        return [x-y for x,y in zip(measured,target)]
    v=list(LEFT[1:-1] if guess is None else guess)
    for _ in range(20):
        r=errors(v)
        if max(map(abs,r))<1e-13:
            return amplitudes(v)
        cols=[]
        for j in range(3):
            x=v.copy();y=v.copy();x[j]+=1e-5;y[j]-=1e-5
            cols.append([(p-q)/2e-5 for p,q in zip(errors(x),errors(y))])
        d=a._solve(tuple(zip(*cols)),[-x for x in r])
        for k in range(20):
            w=[x+y*2**(-k) for x,y in zip(v,d)]
            if base+min(amplitudes(w))>0 and max(map(abs,errors(w)))<max(map(abs,r)):
                v=w;break
        else:
            raise ValueError("no improving design step")
    raise ValueError("iteration limit")


def replay(initial,base,amps,duration,steps,gain):
    if len(amps)!=2 or len(amps[0])!=len(amps[1]):
        raise ValueError("two equal-duration histories required")
    x,y=(a.prepare(initial,base,seq,duration,steps) for seq in amps)
    dt=duration/steps
    d=tuple(q-p for p,q in zip(x[-1],y[-1]))
    ext=exposure(x,y,dt); hinge=discrepancy(x,y,dt)
    return {"steps_per_pulse":steps,"terminal_difference":d,
            "cumulative_force":[duration*(len(seq)*base+math.fsum(seq)/2) for seq in amps],
            "minimum_forces":[min(base,base+min(seq)) for seq in amps],
            "external_exposure_difference":ext,"retained_discrepancy_difference":hinge,
            "objectiva_conditional_delta_A":-a.P.eta*hinge,
            "accumulator_conditional_delta":-gain*ext,
            "actual_coupled_release":a.release(x[-1],y[-1],base)}


def accumulator(fixtures,steps=2048):
    targets=[]; values=[]
    for row in fixtures:
        x,y=(a.prepare(row["initial"],row["base_force"],amps,row["pulse_duration"],steps)
             for amps in row["amplitudes"])
        values.append(-exposure(x,y,row["pulse_duration"]/steps))
        targets.append(row["replays"]["objectiva"]["difference"])
    gain,error=b._gain(targets,values,(0,1))
    predicted=[gain*v for v in values]
    return {"fixture_order":[r["name"] for r in fixtures],"calibration_indices":[0,1],
            "held_out_indices":list(range(2,len(fixtures))),"K":gain,
            "relative_calibration_sse":error,"negative_exposure_integrals":values,
            "targets":targets,"predictions":predicted,
            "signed_residuals":[v-t for v,t in zip(predicted,targets)],
            "absolute_residuals":[abs(v-t) for v,t in zip(predicted,targets)],
            "scope":"conditional finite-history limit g*rho -> K, not a bounded autonomous rival"}


def dwell_state(t):
    """Exact formula in real arithmetic for sharp path C=E, A=1."""
    q=a.P.alpha/(a.P.alpha+a.P.gamma)
    d=(q/.5-1)*math.exp(-a.P.alpha*t)
    c=q/(1+d)
    return c,c,1.


def dwell_force(t):
    q=a.P.alpha/(a.P.alpha+a.P.gamma)
    d=(q/.5-1)*math.exp(-a.P.alpha*t)
    return -a.P.alpha*d/(a.P.beta*(1+d))


def dwell_path(epsilon,steps,duration=.16):
    dt=duration/steps
    rows=[dwell_state(0)]
    for i in range(steps):
        rows.append(b.rk4(rows[-1],dwell_force,i*dt,dt,epsilon))
    return rows


def dwell_comparison():
    T=.16;steps=2048
    exact=[dwell_state(T*i/steps) for i in range(steps+1)]
    sharp=dwell_path(0.,steps,T)
    crossing=b.boundary_comparison(b.boundary_plans()[-1])
    results=[]
    for eps,cross in zip(b.WIDTHS,crossing["width_rows"]):
        r=dwell_path(eps,steps,T);coarse=dwell_path(eps,steps//2,T)
        deltas=[tuple(v-w for v,w in zip(x,y)) for x,y in zip(r,exact)]
        observed=max(abs(v) for row in deltas[::16] for v in row[:2])
        results.append({"epsilon":eps,"dwell_max_sampled_CE_difference":observed,
            "dwell_conditional_loss":b.conditional_bound(a.P.eta,eps,T),
            "crossing_conditional_loss":cross["conditional_same_history_A_loss"],
            "crossing_max_sampled_CE_difference":cross["checkpoint_max_abs_CE"],
            "dwell_final_rounded_minus_sharp":deltas[-1],
            "grid_refinement_max_difference":max(abs(v-w) for x,y in zip(r[::2],coarse) for v,w in zip(x,y))})
    return {"duration":T,"steps":steps,"initial":exact[0],"nominal_final":exact[-1],
            "force_start_end":[dwell_force(0),dwell_force(T)],
            "sharp_numerical_vs_analytical_max_difference":max(abs(v-w) for x,y in zip(sharp,exact)
                                                               for v,w in zip(x,y)),
            "width_rows":results,"scope":"common open-loop nominal force; different force schedule from crossings; point trajectories"}


def build_report():
    root=Path(__file__).parent
    old_path=root/"claim005_ambiture_report.json"
    boundary_path=root/"claim005_boundary_report.json"
    old=json.loads(old_path.read_text())["fixtures"]
    boundary=json.loads(boundary_path.read_text())
    fixtures=[*old[:3],boundary["fourth_fixture"],*old[3:]]
    rival=accumulator(fixtures)
    attempts=[]
    # Complete predeclared exploratory search grid; failures are retained.
    for c in (.25,.35):
        for duration in (.3,1.,2.):
            try:
                amps=search(c,duration,128)
                attempts.append({"c":c,"duration":duration,"status":"NUMERICAL_MATCH","amplitudes":amps})
            except ValueError as err:
                attempts.append({"c":c,"duration":duration,"status":"SEARCH_FAILED","reason":str(err)})
    chosen=attempts[1]
    if chosen["status"]!="NUMERICAL_MATCH":
        raise ValueError("design fixture unavailable")
    right=search(.25,1.,2048,chosen["amplitudes"][1:-1])
    initial,base=a.equilibrium(.25)
    fam_a={"initial":initial,"base_force":base,"amplitudes":[LEFT,right],"pulse_duration":1.,
           "replays":[replay(initial,base,(LEFT,right),1.,n,rival["K"]) for n in (2048,4096,8192)]}
    fam_b=old[3]
    reciprocal_b=replay(fam_b["initial"],fam_b["base_force"],fam_b["amplitudes"],
                       fam_b["pulse_duration"],4096,rival["K"])
    return {"schema":"claim005-reciprocal-v1","baseline":BASE,
            "mode":"DESIGN_ONLY","claim005":"PROPOSED","empirical_execution_authorized":False,
            "status":"POINT_ONLY","formal_existence_verified":False,"actual_registered_n":None,
            "source_sha256":{str(f.relative_to(root.parent)):hashlib.sha256(f.read_bytes()).hexdigest()
                for f in (Path(__file__),root/"claim005_ambiture.py",root/"claim005_boundary.py",
                          root.parent/"objectiva/dynamics.py",old_path,boundary_path)},
            "accumulator_limit":rival,"search_attempts":attempts,"family_A":fam_a,
            "family_B":reciprocal_b,"dwell":dwell_comparison()}


if __name__=="__main__":
    print(json.dumps(build_report(),indent=2,sort_keys=True))
