"""Step 6.7i: offline, synthetic matched histories; not an empirical gate.

The numerical paths are not enclosures, and endpoint search uses model output
only. No model training, architecture selection, observed-data fit or execution.
"""
from dataclasses import asdict
from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path

from objectiva.dynamics import Params, rhs

BASE = "682fd35f26e0be71679910cc9d2691bb83ce1f2a"
P = Params(8, 1, 9, 8, 1)
MODELS = ("objectiva", "instantaneous", "external_memory")
RELEASE_TIMES = (0., .01, .1, .25, .5, 1.)


def determinant(matrix):
    """Small exact determinant (used only for the rational linearization)."""
    m = tuple(tuple(Q(x) for x in row) for row in matrix)
    if not m:
        return Q(1)
    return sum((-1)**i * m[0][i] * determinant(
        tuple(row[:i]+row[i+1:] for row in m[1:])) for i in range(len(m)))


def controllability():
    j = ((Q(-3,2), Q(-9,4), Q(3,2)), (0,-1,-2), (1,-1,-1))
    b = (0,Q(-1,2),0)
    aug = tuple((*row,0) for row in j)+((0,0,0,0),)
    def det_controls(a, v):
        cols = [v]
        for _ in range(len(v)-1):
            v = tuple(sum(x*y for x,y in zip(row,v)) for row in a)
            cols.append(v)
        return determinant(tuple(zip(*cols)))
    return {"state_matrix_det":str(determinant(j)),
            "controllability_det":str(det_controls(j,b)),
            "augmented_controllability_det":str(det_controls(aug,(*b,1))),
            "qualification":"exact rational arithmetic; nonlinear endpoint argument not Lean verified"}


def equilibrium(c):
    e = P.alpha*(1-c*c)/(P.gamma+P.alpha*(1-c))
    a = 1-e+c
    if not 0 < c < e < 1 or not 0 < a < 1:
        raise ValueError("interior E>C equilibrium required")
    return (c,e,a), P.delta*(1-a)*(1-e)/P.beta


def field(p, s, force, model, rho):
    c,e,h = s
    if model == "instantaneous":
        h = 1-max(e-c,0.)
    dc,de,da = rhs(p,(c,e,h),force)
    if model == "instantaneous":
        da = 0.  # third coordinate is a placeholder, not a dynamic state
    elif model == "external_memory":
        da = rho*(1-e-h)
    elif model != "objectiva":
        raise ValueError("unknown rival")
    return dc,de,da


def _add(s, k, dt):
    return tuple(x+dt*y for x,y in zip(s,k))


def _rk4(p,s,force,t,dt,model,rho):
    def f(y,u):
        return field(p,y,force(u),model,rho)
    k1=f(s,t); k2=f(_add(s,k1,dt/2),t+dt/2)
    k3=f(_add(s,k2,dt/2),t+dt/2); k4=f(_add(s,k3,dt),t+dt)
    return tuple(x+dt*(a+2*b+2*c+d)/6 for x,a,b,c,d in zip(s,k1,k2,k3,k4))


def _state(s):
    s=tuple(s)
    if len(s)!=3 or not all(math.isfinite(x) and 0<=x<=1 for x in s):
        raise ValueError("finite unit-cube state required")
    return s


def prepare(initial, base, amplitudes, duration=1., steps=256, *, model="objectiva", rho=1.):
    """Each pulse is base + amplitude*sin^2(pi*t/duration), local time.

    steps is the number of RK4 steps per pulse, not independent observations.
    Preserve all sampled states; domain failure raises, not clipping.
    """
    s=_state(initial)
    amplitudes=tuple(amplitudes)
    if (not amplitudes or any(not math.isfinite(x) or base+x<=0 for x in amplitudes)
        or not math.isfinite(base) or base<=0 or not math.isfinite(duration) or duration<=0
        or type(steps) is not int or steps<2 or steps%2
        or not math.isfinite(rho) or rho<=0 or model not in MODELS):
        raise ValueError("invalid synthetic history")
    rows=[s]; dt=duration/steps
    for amp in amplitudes:
        def force(t):
            return base+amp*math.sin(math.pi*t/duration)**2
        for i in range(steps):
            s=_state(_rk4(P,s,force,i*dt,dt,model,rho))
            rows.append(s)
    return rows


def memory_integral(rows, dt, rate, initial_hidden, *, model="objectiva"):
    """Composite Simpson replay on a *common supplied* C/E history.

    Distinguishes independently specified kernels; not an observed-data
    reconstruction or an interval certificate.
    """
    if (model not in ("objectiva","external_memory") or len(rows)<3 or len(rows)%2!=1
        or not math.isfinite(rate) or rate<=0 or not math.isfinite(dt) or dt<=0
        or not math.isfinite(initial_hidden) or not 0<=initial_hidden<=1):
        raise ValueError("invalid replay")
    n=len(rows)-1
    values=[]
    for i,s in enumerate(rows):
        c,e,_=_state(s)
        target=1-max(e-c,0.) if model=="objectiva" else 1-e
        weight=1 if i in (0,n) else 4 if i%2 else 2
        values.append(weight*math.exp(-rate*(n-i)*dt)*target)
    return math.exp(-rate*n*dt)*initial_hidden+rate*dt*math.fsum(values)/3


def _solve(matrix, rhs_):
    """Pivoted elimination for the small numerical design search."""
    a=[list(row)+[b] for row,b in zip(matrix,rhs_)]
    n=len(a)
    for k in range(n):
        j=max(range(k,n),key=lambda i:abs(a[i][k]))
        a[k],a[j]=a[j],a[k]
        pivot=a[k][k]
        if abs(pivot)<1e-12:
            raise ValueError("ill-conditioned design search")
        a[k]=[v/pivot for v in a[k]]
        for i in range(n):
            if i!=k:
                f=a[i][k];a[i]=[v-f*w for v,w in zip(a[i],a[k])]
    return [row[-1] for row in a]


def design(initial, base, first, target, *, full=False, duration=1., guess=None, steps=256, c_only=False):
    """Synthetic endpoint search only. Fix first pulse, cancel cumulative
    deviation with last pulse, solve 2 (or 3) endpoint constraints.
    A failed search is a recorded error, not a silently discarded pair.
    """
    n=1 if c_only else 3 if full else 2
    v=list(guess if guess is not None else [0.]*n)
    if len(v)!=n:
        raise ValueError("wrong design dimensions")
    def amps(w):
        return (first,*w,-math.fsum((first,*w)))
    def err(w):
        end=prepare(initial,base,amps(w),duration,steps)[-1]
        return [end[i]-target[i] for i in range(n)]
    for _ in range(20):
        r=err(v)
        if max(map(abs,r))<2e-14:
            return amps(v)
        columns=[]
        for j in range(n):
            a=v.copy();b=v.copy();a[j]+=1e-5;b[j]-=1e-5
            columns.append([(x-y)/2e-5 for x,y in zip(err(a),err(b))])
        delta=_solve(tuple(zip(*columns)),[-x for x in r])
        for k in range(16):
            w=[x+d*2**(-k) for x,d in zip(v,delta)]
            if min(amps(w))+base<=0:
                continue
            if max(map(abs,err(w)))<max(map(abs,r)):
                v=w;break
        else:
            raise ValueError("no improving design step")
    raise ValueError("design search did not converge")


def mismatch_bound(p, delta_c, delta_e, force):
    """Exact nonasymptotic bounds for state mismatch at common force.

    Decompose using C,E of history I and A of history II. No bounds on
    empirical measurement error or finite-difference truncation are implied.
    """
    a,g,d,b=map(Q,(p.alpha,p.gamma,p.delta,p.beta))
    dc,de,u=map(Q,(delta_c,delta_e,force))
    if min(dc,de,u)<0:
        raise ValueError("nonnegative absolute differences and force required")
    return (a+g)*dc+g*de,(b*u+d)*de


def contrast(p, first, second, force, forecast_delta):
    c,e,_=_state(first); _state(second)
    if not 0<c<1 or not 0<e<1:
        raise ValueError("interior reference state required")
    n=(p.alpha*c*(1-c),-p.delta*e*(1-e))
    norm=math.hypot(*n)
    observed=tuple(y-x for x,y in zip(rhs(p,first,force)[:2],rhs(p,second,force)[:2]))
    parallel=(observed[0]*n[0]+observed[1]*n[1])/norm
    perpendicular=(-observed[0]*n[1]+observed[1]*n[0])/norm
    bound=mismatch_bound(p,abs(Q(second[0])-Q(c)),abs(Q(second[1])-Q(e)),force)
    return {"derivative_difference":observed,"direction_vector":n,
            "signed_parallel":parallel,"perpendicular":perpendicular,
            "forecast_parallel":norm*forecast_delta,
            "forecast_magnitude_error":parallel-norm*forecast_delta,
            "matching_component_bounds":[float(b) for b in bound],
            "direction_requires_resolved_nonzero":True,"status":"POINT_ONLY"}


def release(first,second,force,*,model="objectiva",rho=1.,steps_per_unit=1000):
    """Complete coupled continuation at common force, retaining all checkpoints."""
    if type(steps_per_unit) is not int or steps_per_unit<=0 or steps_per_unit%100:
        raise ValueError("release clock must contain all checkpoints")
    a,b=_state(first),_state(second)
    schedule={round(t*steps_per_unit):t for t in RELEASE_TIMES}
    dt=1/steps_per_unit
    rows=[]
    for i in range(steps_per_unit+1):
        if i in schedule:
            rows.append({"time":schedule[i],"difference":[y-x for x,y in zip(a,b)][:2],
                         "hidden_difference":b[2]-a[2] if model!="instantaneous" else None})
        if i<steps_per_unit:
            a=_state(_rk4(P,a,lambda _:force,i*dt,dt,model,rho))
            b=_state(_rk4(P,b,lambda _:force,i*dt,dt,model,rho))
    return rows


def fixture(name, initial, base, left, right, duration=1.,steps=512):
    if len(left)!=len(right) or tuple(left)==tuple(right):
        raise ValueError("distinct same-duration synthetic histories required")
    manifest={"name":name,"initial":initial,"parameters":asdict(P),
              "base_force":base,"pulse_duration":duration,"amplitudes":[left,right],
              "steps_per_pulse":steps,"release_schedule":RELEASE_TIMES,
              "release_steps_per_unit":1000,"external_memory_rate":P.eta,
              "models":MODELS,"role":"SYNTHETIC_DESIGN_ONLY"}
    digest=hashlib.sha256(json.dumps(manifest,sort_keys=True,separators=(",",":")).encode()).hexdigest()
    a=prepare(initial,base,left,duration,steps)
    b=prepare(initial,base,right,duration,steps)
    aa,bb=a[-1],b[-1]
    low=[prepare(initial,base,x,duration,steps//2)[-1] for x in (left,right)]
    replays={}
    rivals={}
    # Same synthetic C/E preparation path for conditional replay. Compare
    # autonomous competitors too; their own onset readouts need not match.
    for model in ("objectiva","external_memory"):
        h1=memory_integral(a,duration/steps,P.eta,initial[2],model=model)
        h2=memory_integral(b,duration/steps,P.eta,initial[2],model=model)
        replays[model]={"hidden":[h1,h2],"difference":h2-h1,
            "conditioned_release":release((*aa[:2],h1),(*bb[:2],h2),base,model=model)}
    for model in ("instantaneous","external_memory"):
        x,y=(prepare(initial,base,pulses,duration,steps,model=model)[-1] for pulses in (left,right))
        rivals[model]={"own_onsets":[x,y],"own_release":release(x,y,base,model=model)}
    same=(*aa[:2],initial[2])
    # Infinity-norm cube Lipschitz constant for the instantaneous closure.
    # This is an analytical bound on exact states, not a numerical enclosure.
    L=max(1.5*P.alpha+2*P.gamma,P.beta*base+1.5*P.delta)
    gap=max(abs(y-x) for x,y in zip(aa[:2],bb[:2]))
    continuation=release(aa,bb,base)
    initial_contrast=contrast(P,aa,bb,base,replays["objectiva"]["difference"])
    h=RELEASE_TIMES[1]
    fd=[(b-a)/h for a,b in zip(continuation[0]["difference"],continuation[1]["difference"])]
    # Uniform L and M for the full field on the cube under constant force.
    # Each derivative's forward-secant error <= L*M*h/2; paired error <= L*M*h.
    L_full=max(1.25*P.alpha+2*P.gamma,P.beta*base+1.25*P.delta,3*P.eta)
    M=max(P.alpha/4+P.gamma,P.beta*base+P.delta/4,P.eta)
    return {"name":name,"manifest":manifest,"manifest_sha256":digest,
            "initial":initial,"base_force":base,"pulse_duration":duration,
            "amplitudes":[left,right],"duration":duration*len(left),
            "cumulative_force":[duration*(len(x)*base+math.fsum(x)/2) for x in (left,right)],
            "min_force":[min(base,base+min(x)) for x in (left,right)],
            "onsets":[aa,bb],"matching_abs_CE":[abs(y-x) for x,y in zip(aa[:2],bb[:2])],
            "coarse_fine_max_difference":max(abs(x-y) for end,coarse in zip((aa,bb),low) for x,y in zip(end,coarse)),
            "sampled_max_E_minus_C":[max(e-c for c,e,_ in path) for path in (a,b)],
            "replays":replays,"contrast":initial_contrast,
            "actual_coupled_release":continuation,
            "finite_difference_diagnostic":{"dt":h,"difference_of_secants":fd,
                "point_error":[x-y for x,y in zip(fd,initial_contrast["derivative_difference"])],
                "conservative_exact_trajectory_error_bound":L_full*M*h,
                "scope":"not a measurement uncertainty certificate"},
            "instantaneous_exact_match_release":release(same,same,base,model="instantaneous"),
            "instantaneous_approx_match_release":release(aa,bb,base,model="instantaneous"),
            "instantaneous_mismatch_sensitivity":{"L_infinity":L,
                "initial_gap_point_only":gap,
                "analytical_bound_evaluations":[min(1.,gap*math.exp(L*t)) for t in RELEASE_TIMES]},
            "autonomous_rivals":rivals}


def build_report():
    # Fixed synthetic designs (Newton shooting on 512 ticks per pulse).
    # Replay at 2048 ticks, with a 1024-tick convergence comparison.
    # No selection on subsequent release outcomes.
    rows=[]
    initial,base=equilibrium(0.15)
    rows.append(fixture('matched_0.15',initial,base,
        (0.04, -0.15476299223783174, 0.12442512384239784, -0.009662131604566103),
        (-0.05, 0.19360246368581718, -0.15454353810060578, 0.010941074414788601),1.0,2048))
    initial,base=equilibrium(0.25)
    rows.append(fixture('matched_0.25',initial,base,
        (0.2, -0.8609222125714526, 0.6877330921894398, -0.02681087961798717),
        (-0.25, 1.1230897096235741, -0.8875370636233552, 0.014447353999781032),1.0,2048))
    initial,base=equilibrium(0.35)
    rows.append(fixture('matched_0.35',initial,base,
        (0.04, -0.197114586779327, 0.15844308107500776, -0.001328494295680764),
        (-0.05, 0.24965959759999634, -0.20088990729010514, 0.0012303096901088023),1.0,2048))
    initial,base=((.8,.2,1.),1.)
    rows.append(fixture('nonpositive_discrepancy',initial,base,
        (0.03, -0.037321957153571346, 0.007321957153571347),
        (-0.04, 0.04980600956708531, -0.009806009567085307),0.25,2048))
    initial,base=equilibrium(.25)
    rows.append(fixture('equal_weighted_discrepancy',initial,base,
        (0.03, -0.10283057726272406, 0.126034457333829, -0.06558308773786443, 0.012379207666759484),
        (-0.04, 0.13833417009895216, -0.1698561925577447, 0.08842643998190615, -0.016904417523113606),0.25,2048))
    # Integral-only control: prescribed paths, not solutions of the ODE.
    # Equal pulse areas shifted later. Exactly integrated piecewise-constant
    # target differences over [0,1] and [2,3] with T=4.
    early=.2*(math.exp(-3)-math.exp(-4))
    late=.2*(math.exp(-1)-math.exp(-2))
    # One constant-ratio hidden direction can match the middle state.
    # That single fitted ratio cannot match the other two exact geometry
    # predictions; this is not an identification result against flexible rivals.
    ratios=[-row["contrast"]["direction_vector"][0]/row["contrast"]["direction_vector"][1]
            for row in rows[:3]]
    root=Path(__file__).parent
    return {"schema":"claim005-ambiture-v1","baseline":BASE,"mode":"DESIGN_ONLY",
            "status":"POWER_NOT_ESTABLISHED","claim005":"PROPOSED","empirical_execution_authorized":False,
            "actual_registered_n":None,"population_estimand_changed":False,"new_method_adopted":False,
            "float32_certified":False,"formal_existence_verified":False,"params":asdict(P),
            "local_controllability":controllability(),"fixtures":rows,
            "constant_ratio_rival_diagnostic":{"predicted_positive_C_to_negative_E_ratios":ratios,
                "matched_middle_ratio":ratios[1],"other_ratio_errors":[ratios[0]-ratios[1],ratios[2]-ratios[1]],
                "scope":"illustrative one-parameter rival; not a complete matching search"},
            "timing_kernel_control":{"early_loss":early,"late_loss":late,
                "late_over_early":late/early,"scope":"prescribed discrepancy, not ODE trajectory"},
            "source_sha256":{str(f.relative_to(root.parent)):hashlib.sha256(f.read_bytes()).hexdigest()
                for f in (Path(__file__),root.parent/"objectiva/dynamics.py")}}


if __name__=="__main__":
    print(json.dumps(build_report(),indent=2,sort_keys=True))
