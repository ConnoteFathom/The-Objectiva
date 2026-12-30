"""Step 6.7j: synthetic rival sensitivity and sharp/rounded discrepancy.

No measurements, empirical fit, architecture choice, or execution authorization.
All numerical paths and extrema are point diagnostics, not enclosures.
"""
from dataclasses import asdict
from fractions import Fraction as Q
import csv
import hashlib
import io
import json
import math
from pathlib import Path

from experiments import claim005_ambiture as a
from objectiva.dynamics import rhs

BASE="6f15f194cc82e7fc31e7ea8de4bd2db4d9c94ca8"
P=a.P
WIDTHS=(0., .0001, .001, .005, .01, .025, .05, .1)
RATES=tuple(10**(i/100) for i in range(-300,301))
PROBE_RATES=(.001,.03,.05,.2,1.,10.,1000.)
FOURTH_LEFT=(0.01,-0.05310161495679891,0.0433318158231612,-0.00023020086636229252)
FOURTH_RIGHT=(-0.0125,0.06662210034229395,-0.05439221716853881,0.0002701168262448615)


def smoothing_excess(z,epsilon):
    """H_epsilon-H=(epsilon-|z|)^2/(4 epsilon) inside the band."""
    if not math.isfinite(z) or not math.isfinite(epsilon) or not 0<=epsilon<=1:
        raise ValueError("finite z and smoothing width in [0,1] required")
    if epsilon==0 or abs(z)>=epsilon:
        return 0.
    return (epsilon/4)*(1-abs(z)/epsilon)**2


def rounded_discrepancy(z,epsilon):
    return max(z,0.)+smoothing_excess(z,epsilon)


def rounded_rhs(p,s,force,epsilon):
    c,e,h=s
    dc,de,da=rhs(p,s,force)
    excess=smoothing_excess(e-c,epsilon)
    return dc,de,da-p.eta*excess


def rk4(s,force,t,dt,epsilon):
    def f(y,u):
        return rounded_rhs(P,y,force(u),epsilon)
    k1=f(s,t);k2=f(a._add(s,k1,dt/2),t+dt/2)
    k3=f(a._add(s,k2,dt/2),t+dt/2);k4=f(a._add(s,k3,dt),t+dt)
    return a._state(tuple(x+dt*(b+2*c+2*d+e)/6
                         for x,b,c,d,e in zip(s,k1,k2,k3,k4)))


def pulses(initial,base,amplitudes,duration,steps,epsilon):
    """Same continuous sin^2 pulse family as 6.7i; no clipping."""
    s=a._state(initial)
    amps=tuple(amplitudes)
    if (not amps or not math.isfinite(base) or base<=0
        or any(not math.isfinite(x) or base+x<=0 for x in amps)
        or not math.isfinite(duration) or duration<=0
        or type(steps) is not int or steps<2 or steps%2):
        raise ValueError("invalid boundary pulse plan")
    smoothing_excess(0.,epsilon)
    rows=[s]
    dt=duration/steps
    for amp in amps:
        def force(t):
            return base+amp*math.sin(math.pi*t/duration)**2
        for i in range(steps):
            s=rk4(s,force,i*dt,dt,epsilon)
            rows.append(s)
    return rows


def sign_changes(values):
    signs=[1 if v>0 else -1 for v in values if v!=0]
    return sum(x!=y for x,y in zip(signs,signs[1:]))


def memory_delta(ce_differences,dt,rho):
    """Conditional external-memory difference for shared initial hidden state.
    Composite Simpson quadrature on the difference, not subtracting two
    nearly equal separately integrated hidden readouts.
    """
    if len(ce_differences)<3 or len(ce_differences)%2!=1 or not math.isfinite(dt) or dt<=0 or not math.isfinite(rho) or rho<=0:
        raise ValueError("invalid difference history or rate")
    n=len(ce_differences)-1
    return -rho*dt*math.fsum(
        (1 if i in (0,n) else 4 if i%2 else 2)*math.exp(-rho*(n-i)*dt)*x
        for i,x in enumerate(ce_differences))/3


def conditional_smoothing_loss(path,dt,epsilon):
    """Nonnegative loss in A along the same C/E history; not autonomous."""
    n=len(path)-1
    if n<2 or n%2 or not math.isfinite(dt) or dt<=0:
        raise ValueError("requires even positive interval count")
    return P.eta*dt*math.fsum(
        (1 if i in (0,n) else 4 if i%2 else 2)*math.exp(-P.eta*(n-i)*dt)
        *smoothing_excess(e-c,epsilon)
        for i,(c,e,_) in enumerate(path))/3


def conditional_bound(eta,epsilon,t):
    if min(eta,t)<0 or not all(map(math.isfinite,(eta,t))):
        raise ValueError("invalid time or rate")
    smoothing_excess(0.,epsilon)
    return (epsilon/4)*(-math.expm1(-eta*t))


def trajectory_bound(p,epsilon,t,max_force):
    """Analytical bound on exact paths with common start and force.
    Infinity norm, cube Lipschitz constant of original field.
    Float evaluation is a scale diagnostic, not an outward enclosure.
    """
    if not math.isfinite(t) or t<0 or not math.isfinite(max_force) or max_force<0:
        raise ValueError("invalid time or force")
    smoothing_excess(0.,epsilon)
    L=max(1.25*p.alpha+2*p.gamma,p.beta*max_force+1.25*p.delta,3*p.eta)
    if epsilon==0 or t==0:
        return 0.
    if not math.isfinite(L) or L<=0 or not math.isfinite(p.eta) or p.eta<=0:
        raise ValueError("finite positive field constants required")
    x=L*t
    if x==0:
        return 0.
    if not math.isfinite(x):
        return 1.
    logk=math.log(p.eta)+math.log(epsilon)-math.log(4)-math.log(L)
    logexp=math.log(math.expm1(x)) if x<50 else x+math.log1p(-math.exp(-x))
    return math.exp(min(0.,logk+logexp))


def acceleration_at_boundary(p,c,epsilon):
    """Rounded minus sharp at same full state C=E=c, under constant force.
    Exact rational arithmetic for the supplied values.
    """
    c,eps=Q(c),Q(epsilon)
    if not 0<c<1 or not 0<=eps<=1:
        raise ValueError("invalid interior boundary or width")
    da=-Q(p.eta)*eps/4
    return (Q(p.alpha)*c*(1-c)*da,-Q(p.delta)*c*(1-c)*da,da)


def _gain(targets,hs,indices):
    # Relative residuals for the positive synthetic calibration states.
    # Common nonnegative scale (one scalar), not a fitted full rival.
    x=[hs[i]/targets[i] for i in indices]
    den=math.fsum(v*v for v in x)
    gain=max(0.,math.fsum(x)/den) if den else 0.
    error=math.fsum((gain*v-1)**2 for v in x)
    return gain,error


def rate_sweep(fixtures):
    # Old report supplies the exact accepted synthetic design inventory.
    # Four positive rows first; two zero controls last.
    diffs=[];targets=[];dts=[]
    for r in fixtures:
        rows=[a.prepare(r["initial"],r["base_force"],amps,r["pulse_duration"],2048)
              for amps in r["amplitudes"]]
        diffs.append(tuple(y[1]-x[1] for x,y in zip(*rows)))
        dts.append(r["pulse_duration"]/2048)
        targets.append(r["replays"]["objectiva"]["difference"])
    def values(rho):
        return [memory_delta(d,dt,rho) for d,dt in zip(diffs,dts)]
    # All 601 rates are retained, not just the best or the sign reversals.
    grid=[]
    for rho in RATES:
        h=values(rho)
        g,err=_gain(targets,h,(0,1))
        go,eo=_gain(targets,h,(0,1,2,3))
        grid.append([rho,*h,g,err,go,eo])
    roots=[]
    for i in range(4):
        brackets=[]
        for x,y in zip(grid,grid[1:]):
            if x[i+1]*y[i+1]<0:
                lo,hi=x[0],y[0]
                flo=x[i+1]
                for _ in range(32):
                    mid=math.sqrt(lo*hi)
                    value=memory_delta(diffs[i],dts[i],mid)
                    if value*flo>0:
                        lo=mid;flo=value
                    else:
                        hi=mid
                brackets.append({"grid_bracket":[x[0],y[0]],"refined_rate":math.sqrt(lo*hi)})
        roots.append(brackets)
    chosen=min(grid,key=lambda row:row[-3])
    oracle=min(grid,key=lambda row:row[-1])
    def describe(row,gain):
        predictions=[gain*x for x in row[1:7]]
        return {"rate":row[0],"common_gain":gain,"predicted_deltas":predictions,
                "signed_residuals":[v-t for v,t in zip(predictions,targets)],
                "absolute_residuals":[abs(v-t) for v,t in zip(predictions,targets)],
                "relative_residuals_positive":[predictions[i]/targets[i]-1 for i in range(4)]}
    return {"fixture_order":[x["name"] for x in fixtures],"objectiva_deltas":targets,
            "grid_columns":["rho",*[x["name"] for x in fixtures],"two_fixture_gain","two_fixture_relative_sse",
                            "four_fixture_oracle_gain","four_fixture_relative_sse"],
            "grid":grid,"sampled_sign_reversals":roots,
            "probe_rates":[{"rho":r,"deltas":values(r)} for r in PROBE_RATES],
            "common_same_positive_sign_rates":sum(all(v>0 for v in row[1:5]) for row in grid),
            "fixed_gain_max_same_sign":[max((row[i+1] for row in grid if row[i+1]>0),default=0.) for i in range(4)],
            "synthetic_calibration_only":{"calibration_indices":[0,1],"held_out_indices":[2,3,4,5],
                                          **describe(chosen,chosen[-4])},
            "all_four_positive_oracle_only":describe(oracle,oracle[-2]),
            "scope":"conditional sampled-grid sensitivity; neither calibrated population nor complete rival matching"}


def separated_controls(fixtures):
    rows=[]
    for r in fixtures:
        outputs=[]
        for amps in r["amplitudes"]:
            sharp=pulses(r["initial"],r["base_force"],amps,r["pulse_duration"],2048,0.)
            rounded=pulses(r["initial"],r["base_force"],amps,r["pulse_duration"],2048,.05)
            sharp_release=pulses(sharp[-1],r["base_force"],(0.,),1.,1000,0.)
            rounded_release=pulses(rounded[-1],r["base_force"],(0.,),1.,1000,.05)
            outputs.append({"sampled_min_abs_discrepancy":min(abs(e-c) for c,e,_ in sharp+sharp_release),
                            "preparation_paths_identical":sharp==rounded,
                            "release_paths_identical":sharp_release==rounded_release,
                            "sharp_onset":sharp[-1],"rounded_onset":rounded[-1],
                            "sharp_release_end":sharp_release[-1],"rounded_release_end":rounded_release[-1]})
        rows.append({"name":r["name"],"histories":outputs})
    return rows


def boundary_plans():
    # Select on synthetic construction only. No empirical matching or outcomes.
    # Constant-force trajectories at different signed initial discrepancies.
    plans=[{"name":f"offset_{offset:+.3f}","initial":(.5,.5+offset,1-max(offset,0.)),
            "base":1.,"amplitudes":(0.,),"duration":.1,"steps":2048}
           for offset in (-.1,-.025,-.01,0.,.01,.025,.1)]
    plans.append({"name":"repeated_crossings","initial":(.5,.5,1.),"base":.1,
                  "amplitudes":(-.08,1.4)*8,"duration":.01,"steps":256})
    return plans


def boundary_comparison(plan):
    s,base,amps,duration,steps=(plan[k] for k in ("initial","base","amplitudes","duration","steps"))
    manifest={**plan,"widths":WIDTHS,"parameters":asdict(P),"role":"SYNTHETIC_DESIGN_ONLY",
              "checkpoint_rule":"eight equal subdivisions per pulse"}
    digest=hashlib.sha256(json.dumps(manifest,sort_keys=True,separators=(",",":")).encode()).hexdigest()
    sharp=pulses(s,base,amps,duration,steps,0.)
    dt=duration/steps
    count=len(sharp)-1
    checkpoints=range(0,count+1,steps//8)
    coarse_sharp=pulses(s,base,amps,duration,steps//2,0.)
    rows=[]
    for epsilon in WIDTHS:
        rival=pulses(s,base,amps,duration,steps,epsilon)
        coarse=pulses(s,base,amps,duration,steps//2,epsilon)
        delta=[tuple(y-x for x,y in zip(sharp[i],rival[i])) for i in checkpoints]
        observed=max(abs(v) for row in delta for v in row[:2])
        sampled_z=[e-c for c,e,_ in rival]
        rows.append({"epsilon":epsilon,"rounded_final":rival[-1],
                     "checkpoint_differences_rounded_minus_sharp":delta,
                     "checkpoint_max_abs_CE":observed,
                     "conditional_same_history_A_loss":conditional_smoothing_loss(sharp,dt,epsilon),
                     "conditional_analytical_bound":conditional_bound(P.eta,epsilon,count*dt),
                     "full_path_analytical_bound_evaluation":trajectory_bound(P,epsilon,count*dt,
                                                                           max(base,base+max(amps))),
                     "sampled_band_fraction":sum(abs(z)<epsilon for z in sampled_z)/len(sampled_z),
                     "sampled_sign_changes":sign_changes(sampled_z),
                     "grid_refinement_max_difference":max(abs(v-w) for x,y in zip(rival[::2],coarse) for v,w in zip(x,y))})
    return {"manifest":manifest,"manifest_sha256":digest,"sharp_final":sharp[-1],
            "sharp_sampled_min_max_discrepancy":[min(e-c for c,e,_ in sharp),max(e-c for c,e,_ in sharp)],
            "sharp_sampled_sign_changes":sign_changes([e-c for c,e,_ in sharp]),
            "sharp_grid_refinement_max_difference":max(abs(v-w) for x,y in zip(sharp[::2],coarse_sharp) for v,w in zip(x,y)),
            "checkpoint_times":[i*dt for i in checkpoints],"sharp_checkpoint_states":[sharp[i] for i in checkpoints],
            "width_rows":rows}


def _csv(rows):
    f=io.StringIO(newline="")
    csv.writer(f,lineterminator="\n").writerows(rows)
    return f.getvalue()


def build_artifacts():
    """Return summary and complete replay tables (no hidden dropped rows)."""
    root=Path(__file__).parent
    original_file=root/"claim005_ambiture_report.json"
    original=json.loads(original_file.read_text())
    initial,base=a.equilibrium(.4)
    fourth=a.fixture("matched_0.40",initial,base,FOURTH_LEFT,FOURTH_RIGHT,1.,2048)
    old=original["fixtures"]
    fixtures=[*old[:3],fourth,*old[3:]]
    acc=acceleration_at_boundary(P,Q(1,2),Q(1,20))
    sweep=rate_sweep(fixtures)
    grid=sweep.pop("grid")
    rates_csv=_csv([sweep["grid_columns"],*grid])
    comparisons=[boundary_comparison(plan) for plan in boundary_plans()]
    path_rows=[("fixture","manifest_sha256","epsilon","time","sharp_C","sharp_E","sharp_A",
                "delta_C","delta_E","delta_A")]
    for comparison in comparisons:
        times=comparison.pop("checkpoint_times")
        states=comparison.pop("sharp_checkpoint_states")
        for row in comparison["width_rows"]:
            differences=row.pop("checkpoint_differences_rounded_minus_sharp")
            for t,state,delta in zip(times,states,differences):
                path_rows.append((comparison["manifest"]["name"],comparison["manifest_sha256"],row["epsilon"],t,*state,*delta))
    paths_csv=_csv(path_rows)
    details={"claim005_boundary_rate_grid.csv":rates_csv,"claim005_boundary_paths.csv":paths_csv}
    report={"schema":"claim005-boundary-v1","baseline":BASE,"mode":"DESIGN_ONLY","status":"POWER_NOT_ESTABLISHED",
            "claim005":"PROPOSED","empirical_execution_authorized":False,"actual_registered_n":None,
            "population_estimand_changed":False,"new_method_adopted":False,"float32_certified":False,
            "formal_existence_verified":False,"new_width_registered":False,"parameters":asdict(P),
            "accepted_report_sha256":hashlib.sha256(original_file.read_bytes()).hexdigest(),
            "fourth_fixture":fourth,"memory_rate_sweep":sweep,
            "separated_region_controls":separated_controls(old),
            "exact_boundary_delta_Cdd_Edd_Adot":[str(x) for x in acc],
            "boundary_comparisons":comparisons,
            "detail_tables":{name:{"sha256":hashlib.sha256(content.encode()).hexdigest(),
                                    "data_rows":content.count("\n")-1} for name,content in details.items()},
            "source_sha256":{str(f.relative_to(root.parent)):hashlib.sha256(f.read_bytes()).hexdigest()
                             for f in (Path(__file__),root/"claim005_ambiture.py",root.parent/"objectiva/dynamics.py")}}
    return report,details


def build_report():
    return build_artifacts()[0]


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-details",action="store_true",help="write both complete synthetic CSV tables beside this script")
    args=parser.parse_args()
    report,details=build_artifacts()
    if args.write_details:
        for name,content in details.items():
            Path(__file__).with_name(name).write_bytes(content.encode())
    print(json.dumps(report,indent=2,sort_keys=True))
