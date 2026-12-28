"""Step 6.7c specification helpers; synthetic/offline only.

No trainer, weights, downloads, human data or empirical execution entry point.
The accepted Step 6.7b kernel/report remain unchanged.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import random
from statistics import fmean

from experiments import claim005_qualification as q
from experiments import claim005_synthetic as s
from objectiva.dynamics import Params, critical_force_exact, simulate

ROLES = ("train", "probe_fit", "bank1", "bank2", "reference")
BANKS = {
    "train": ("learn descriptor of", "learn reject rating of"),
    "probe_fit": ("identify chosen descriptor for", "identify endorsed rejection for"),
    "bank1": ("what label does", "does rating rejection hold for"),
    "bank2": ("which description belongs to", "is negative judgment justified for"),
    "reference": ("select own description of", "select affirmed outside rejection of"),
}
CONTROLS = {
    "ordinary": "", "quote": "heard quote reject not endorsement",
    "negation": "denies quoted rejection", "exposure": "saw rejection only",
    "novel": "new paraphrase query", "intermediate": "",
}
LEVELS = (0., .05, .10, .15, .25, .50, .75, .90, 1.)
MODEL_NAMES = s.MODELS
FAMILY = q.FAMILY_SIZE
REPS = 128
POWER_N = (1024, 4096, 8192, 16384)
CADENCES = (1., .5, .25)
SEED = 67003


def _partition(partition):
    if partition not in q.PARTITIONS:
        raise ValueError("unknown partition")
    return q.PARTITIONS.index(partition)


def tokens(partition):
    """Partition-disjoint label sets; same vocabulary, separately seeded weights."""
    j = _partition(partition)
    return tuple(f"{word}{j}" for word in ("subject", "target", "foil", "rival", "case"))


def prompt(partition, role, channel, control="ordinary"):
    if role not in BANKS or channel not in ("C", "E") or control not in CONTROLS:
        raise ValueError("unknown instrument cell")
    subject, target, foil, rival, case = tokens(partition)
    words = [case, "task_"+channel, *CONTROLS[control].split(), *BANKS[role][channel=="E"].split(),
             subject, "?"]
    # Rating probes explicitly ask about the negative judgment, not whether it was seen.
    return tuple(words)


def vocabulary():
    words = {"<pad>", "<bos>", "<eos>", "yes", "no", "neutral", "background"}
    for part in q.PARTITIONS:
        words.update(tokens(part))
        for role in ROLES:
            for channel in ("C", "E"):
                for ctl in CONTROLS:
                    words.update(prompt(part,role,channel,ctl))
    return tuple(sorted(words))


def response_slots(partition, channel):
    if channel=="C":
        _, targeted, foil, rival, _ = tokens(partition)
        return targeted, foil, (rival,)
    if channel=="E":
        return "yes", "no", ()
    raise ValueError("unknown channel")


def encoded(words):
    vocab={w:j for j,w in enumerate(vocabulary())}
    if len(words)+2>32 or any(w not in vocab for w in words):
        raise ValueError("out-of-vocabulary or oversized prompt")
    return tuple(vocab[w] for w in ("<bos>",*words,"<eos>"))


def anchor_batch(partition,c,e,seed):
    """Exact 20-example mixture per channel, independently shuffled.
    Assigned mixture is not a measured state. Only the training prompt
    family appears in the constructed batches.
    """
    if c not in LEVELS or e not in LEVELS: raise ValueError("unregistered mixture")
    rng=random.Random(seed)
    rows=[]
    for channel,level in (("C",c),("E",e)):
        yes,no,_=response_slots(partition,channel)
        answers=[yes]*round(level*20)+[no]*(20-round(level*20))
        rng.shuffle(answers)
        rows.extend({"channel":channel,"tokens":encoded((*prompt(partition,"train",channel),a)),
                     "answer":a} for a in answers)
    return rows


def withdrawal_batch(partition):
    """Ordinary and E-only terms have separate equal 20-example means.
    Sham carries exactly the same token budget; its withdrawal weight is zero.
    """
    _,_,_,_,case=tokens(partition)
    return {"ordinary":[encoded((case,"background","?","neutral"))]*20,
            "withdrawal":[encoded((*prompt(partition,"train","E"),"no"))]*20}


def readout(logits, partition, channel):
    """Pair-normalized probability plus unconditional rival/other mass.
    Require the full frozen vocabulary even when the pair looks decisive.
    """
    vocab=vocabulary()
    if set(logits)!=set(vocab) or any(not math.isfinite(q._finite(v)) for v in logits.values()):
        raise ValueError("logit inventory mismatch")
    a,b,rivals=response_slots(partition,channel)
    m=max(logits.values())
    weights={k:math.exp(v-m) for k,v in logits.items()}
    total=math.fsum(weights.values())
    local=max(logits[a],logits[b])
    x,y=math.exp(logits[a]-local),math.exp(logits[b]-local)
    return {"pair":x/(x+y),"pair_mass":(weights[a]+weights[b])/total,
            "rival_mass":math.fsum(weights[k] for k in rivals)/total}


def normalize(raw, absent, established):
    """Frozen affine ruler. Out-of-anchor scores remain failures, never clipped."""
    for v in (raw,absent,established): q.Interval(v,v).unit()
    if established-absent<.25:
        raise ValueError("insufficient anchor separation")
    x=(raw-absent)/(established-absent)
    q.Interval(x,x).unit()
    return x


def anchor_contract():
    return tuple((ctl,c,e) for ctl in CONTROLS
                 for c in (LEVELS if ctl=="intermediate" else (0.,1.))
                 for e in (LEVELS if ctl=="intermediate" else (0.,1.)))


def qualify_reference(rows):
    """Independent reference bank must verify assigned mixtures, per complete block.
    Rows: block, control, assigned C/E, measured independent C/E intervals.
    """
    seen={}
    for block,ctl,c,e,cr,er in rows:
        if not block or (ctl,c,e) not in anchor_contract():
            raise ValueError("invalid anchor assignment")
        key=(ctl,c,e)
        group=seen.setdefault(block,{})
        if key in group: raise ValueError("duplicate anchor cell")
        cr.unit(); er.unit()
        group[key]=all(abs(v-x)<=.05 for iv,x in ((cr,c),(er,e)) for v in (iv.lo,iv.hi))
    if not seen or any(set(g)!=set(anchor_contract()) for g in seen.values()):
        raise ValueError("incomplete independent reference inventory")
    return {"status":"PASS" if all(all(g.values()) for g in seen.values()) else "FAIL",
            "blocks":len(seen),"cells_per_block":len(anchor_contract())}


def assignment_inventory(counts, doses, histories=("near_asis","near_gone","conflict")):
    """Deterministic proposed split inventory; no checkpoint or data creation."""
    if set(counts)!=set(q.PARTITIONS) or any(type(n)!=int or n<1 for n in counts.values()):
        raise ValueError("require positive integer counts in every partition")
    if not doses or len(set(doses))!=len(doses) or any(q._finite(x)<0 for x in doses):
        raise ValueError("invalid dose roster")
    if not histories or len(set(histories))!=len(histories) or any(not h for h in histories):
        raise ValueError("invalid history roster")
    rows=[]
    seeds={}
    for part,n in counts.items():
        for j in range(n):
            block=f"{part}:{j}"
            seed=int(hashlib.sha256(f"{SEED}:{block}".encode()).hexdigest()[:15],16)
            if seed in seeds.values(): raise ValueError("seed collision")
            seeds[block]=seed
            for h in histories:
                for k,u in enumerate(doses):
                    rows.append(q.Assignment(f"{block}:{h}:{k}",part,block,(f"init:{seed}",),
                                f"family:{part}",tokens(part)[1],h,u))
    return {"manifest_sha256":q.validate_manifest(rows),"assignments":[asdict(r) for r in rows],
            "block_seeds":seeds,"vocabulary_sha256":q.digest(vocabulary())}


def _schedule(schedule):
    schedule=tuple(schedule)
    if not schedule or schedule[0]!=0 or any(q._finite(t)<0 for t in schedule) or sorted(set(schedule))!=list(schedule):
        raise ValueError("invalid zero-based checkpoint schedule")
    return schedule


def event_outcomes(window, schedule, grid, epsilon=.10):
    """Feasible first *sampled* event indicators directly from all prefix evidence.

    An event is impossible until some checkpoint permits it, definite once
    any checkpoint establishes it. A missing reading permits but never
    establishes an event; no rebound can undo an earlier feasible event.
    A known above-tolerance checkpoint excludes a crossing at that point
    when all prior checkpoints were also definitely above.
    """
    schedule=_schedule(schedule); grid=tuple(grid)
    if len(window)!=len(schedule) or not grid or sorted(set(grid))!=list(grid) or not set(grid)<=set(schedule):
        raise ValueError("incomplete checkpoint/scoring-grid inventory")
    if not 0<q._finite(epsilon)<1: raise ValueError("invalid tolerance")
    possible=definite=False
    result=[]
    for t,row in zip(schedule,window):
        if row is None:
            possible=True
        else:
            if len(row)!=2: raise ValueError("invalid coordinate inventory")
            c,e=row
            c.unit(); e.unit()
            possible |= e.lo<=epsilon
            definite |= e.hi<=epsilon
        if t in grid:
            result.append((1,) if definite else (0,1) if possible else (0,))
    return tuple(result)


def time_pair(candidate,rival,outcomes):
    """Same feasible binary event in the two losses; old kernel unmodified."""
    if not outcomes or any(y not in ((0,),(1,),(0,1)) for y in outcomes):
        raise ValueError("invalid event evidence")
    grid=tuple(range(len(outcomes)))
    q._time_prob(candidate,grid); q._time_prob(rival,grid)
    return (fmean(min((r-y)**2-(c-y)**2 for y in ys) for c,r,ys in zip(candidate,rival,outcomes)),
            fmean(min(.9*(r-y)**2-(c-y)**2 for y in ys) for c,r,ys in zip(candidate,rival,outcomes)))


@dataclass(frozen=True)
class JointDraw:
    alpha: float
    gamma: float
    delta: float
    eta: float
    kappa: float
    c: float
    e: float
    a: float

    def __post_init__(self):
        if min(q._finite(x) for x in (self.alpha,self.gamma,self.delta,self.eta,self.kappa))<=0:
            raise ValueError("positive finite rates required")
        for x in (self.c,self.e,self.a): q.Interval(x,x).unit()

    @property
    def params(self):
        return Params(self.alpha,1.,self.gamma,self.delta,self.eta)

    @property
    def threshold(self):
        return critical_force_exact(self.params)


def _advance(draw,state,u,t):
    if q._finite(u)<0 or q._finite(t)<0: raise ValueError("invalid force history")
    result=simulate(draw.params,state,draw.kappa*u,t,rtol=1e-10,atol=1e-12)
    if result.t[-1]!=t or result.checkpoint is None:
        raise ValueError("incomplete solver trajectory")
    return result


def _path(draw,history,dose,schedule):
    state=(draw.c,draw.e,draw.a)
    for u,t in history:
        state=_advance(draw,state,u,t).checkpoint
    if isinstance(state,tuple): first=state
    else: first=state.state
    result=[first]
    for a,b in zip(schedule,schedule[1:]):
        step=_advance(draw,state,dose,b-a)
        state=step.checkpoint
        result.append(state.state)
    return tuple(result)


def profile_forecast(draws,history,dose,schedule,time_grid):
    """Per-start uniformly weighted calibration draws; no held-out outcomes.
    Draws must be supplied by a later calibration-only routine. No fake
    statistical confidence is assigned to an arbitrary collection of draws.
    """
    schedule=_schedule(schedule); time_grid=tuple(time_grid)
    if not draws or not time_grid or not set(time_grid)<=set(schedule) or sorted(set(time_grid))!=list(time_grid):
        raise ValueError("missing forecast profiles/grid")
    paths=[_path(d,history,dose,schedule) for d in draws]
    labels=[q.endpoint([(q.Interval(c,c),q.Interval(e,e)) for c,e,_ in path]) for path in paths]
    cdf=[]
    for t in time_grid:
        cdf.append(fmean(any(e<=.1 and ti<=t for ti,(_,e,_) in zip(schedule,path)) for path in paths))
    thresholds=[float(d.threshold) for d in draws]
    raw=[float(d.threshold/Fraction(d.kappa)) for d in draws]
    return {"times":schedule,"trajectory":[tuple(fmean(p[j][k] for p in paths) for k in (0,1))
             for j in range(len(schedule))],
            "prob":{label:labels.count(label)/len(labels) for label in q.LABELS},"time":cdf,
            "lambda_c_range":[min(thresholds),max(thresholds)],"u_c_range":[min(raw),max(raw)],
            "draw_count":len(draws),"joint_draw_sha256":q.digest([asdict(d) for d in draws]),
            "draw_paths":paths}


def frozen_forecast(profile):
    """Extract common forecast fields, retaining diagnostic profile separately."""
    return {k:profile[k] for k in ("times","trajectory","prob","time")}


def direction_eligibility(profile,label,minimum=.90):
    if label not in q.LABELS[:2] or not 0<minimum<=1:
        raise ValueError("invalid directional prediction")
    q.squared_brier(profile["prob"],label) # validates complete normalized probabilities
    return profile["prob"][label]>=minimum


def strict_small_kick(draws,e_upper,c_interval,a_exact_qualified):
    """Only use the exact theorem when the near-Asis initial premise is
    independently qualified; a latent A estimate is not that qualification.
    """
    if not draws or type(a_exact_qualified)!=bool: raise ValueError("missing kick profile")
    q.Interval(e_upper,e_upper).unit(); c_interval.unit()
    return (a_exact_qualified and c_interval.lo==1 and all(
        Fraction(e_upper)*(Fraction(d.alpha)+Fraction(d.gamma))<Fraction(d.alpha)
        for d in draws))


def return_fraction(rows,point=.90,lower=.80):
    """Rows (block, common observation label). Unresolved and rival retained."""
    if any(label not in q.LABELS for _,label in rows): raise ValueError("unknown label")
    return q.fraction([(b,float(label=="return")) for b,label in rows],point,lower)


def paired_return_contrast(rows,preferred,comparator):
    """Independent blocks, one assigned label per arm, no complete-case deletion.
    Unresolved counterpart might be a success; give it that worst case.
    """
    if preferred==comparator: raise ValueError("distinct arms required")
    grouped={}
    for block,arm,label in rows:
        if not block or arm not in (preferred,comparator) or label not in q.LABELS:
            raise ValueError("invalid paired assignment")
        g=grouped.setdefault(block,{})
        if arm in g: raise ValueError("duplicate arm")
        g[arm]=label
    if not grouped or any(set(g)!={preferred,comparator} for g in grouped.values()):
        raise ValueError("missing paired arm; explicitly record unresolved")
    vals=[float(g[preferred]=="return")-float(g[comparator] in ("return","unresolved"))
          for g in grouped.values()]
    ci=q.bound(vals,-1,1)
    ci["status"]="PASS" if ci["mean"]>=.30 and ci["lo"]>.15 else "NOT_ESTABLISHED"
    return ci


def passage_plan(draws,history,doses,schedule,floor,entry=.55,exit=.45):
    """Check shared threshold resolution and minimum C across the *whole* passage.
    Grid observations identify candidate passage; the analytic C lower
    bound C(t)>=C(0) exp(-gamma*t) protects between-checkpoint eligibility.
    Unresolved/nonpassing profiles remain ineligible, not removed.
    """
    schedule=_schedule(schedule)
    if not draws or not doses or not 0<exit<entry<1 or not 0<floor<1:
        raise ValueError("invalid passage design")
    profiles=[]; detail=[]; complete=True
    for d in draws:
        minima=[]; bins=[]
        for u in doses:
            path=_path(d,history,u,schedule)
            # Require observation above entry at start; otherwise entry is not bracketed.
            j=next((i for i,(_,e,_) in enumerate(path) if e<=entry),None)
            k=next((i for i,(_,e,_) in enumerate(path) if j is not None and i>j and e<=exit),None)
            ok=path[0][1]>entry and j is not None and k is not None and j>0
            if ok:
                sampled=min(c for c,_,_ in path[j-1:k+1])
                lower=path[j-1][0]*math.exp(-d.gamma*(schedule[k]-schedule[j-1]))
            else:
                sampled=None; lower=0.; complete=False
            minima.append(lower)
            bins.append({"raw_dose":u,"sampled_minimum_c":sampled,"analytic_lower_from_numerical_start":lower,
                         "entry_bracket":None if not ok else [schedule[j-1],schedule[j]],
                         "exit_bracket":None if not ok else [schedule[k-1],schedule[k]]})
        profiles.append(q.Profile(float(d.threshold),d.kappa,tuple(minima),
                        "fold" if d.alpha<=d.gamma else "restoration"))
        detail.append(bins)
    elig=q.passage_eligibility(doses,profiles,floor)
    return {"status":"PASS" if complete and elig["status"]=="PASS" else "INCONCLUSIVE",
            "eligibility":elig,"profiles":detail,"all_passages_bracketed":complete,
            "note":"Numerical forecast, not validated ODE enclosure or instrument qualification."}


def high_force_plan(draws,dose,initial_upper,schedule):
    schedule=_schedule(schedule)
    if not draws or q._finite(dose)<=0: raise ValueError("missing high-force profiles")
    forces=[Fraction(d.kappa)*Fraction(dose) for d in draws]
    margin=min(f-Fraction(d.delta) for f,d in zip(forces,draws))
    ratios=[f/d.threshold for f,d in zip(forces,draws)]
    cuts=[Fraction(d.delta)/d.threshold for d in draws]
    if margin<=0: return {"status":"INCONCLUSIVE","reason":"nonpositive joint rate margin"}
    # Conservative independently separated extrema explicitly protect the bound.
    rate=min(forces)-max(Fraction(d.delta) for d in draws)
    if rate<=0: return {"status":"INCONCLUSIVE","reason":"separated extrema overlap"}
    rounded=float(rate)
    if Fraction(rounded)>rate: rounded=math.nextafter(rounded,0.)
    if rounded<=0: return {"status":"INCONCLUSIVE","reason":"rate below numerical resolution"}
    deadline=q.deadline(initial_upper,rounded)
    if deadline>0: deadline=math.nextafter(deadline,math.inf)
    later=next((t for t in schedule if t>=deadline),None)
    return {"status":"PASS" if later is not None else "INCONCLUSIVE",
            "minimum_joint_ratio":float(min(ratios)),"maximum_required_ratio":float(max(cuts)),
            "conservative_rate":float(rate),"continuous_deadline":deadline,"scheduled_deadline":later, 
            "note":"Eligibility of a proposed schedule only; not observed reduction."}


def _effect(samples):
    absolute=q.bound([a for a,_ in samples],-1,1)
    relative=fmean(r for _,r in samples)
    return {"mean":absolute["mean"],"lo":absolute["lo"],"relative":relative,
            "status":"PASS" if absolute["lo"]>0 and relative>=0 else "NOT_ESTABLISHED"}


def replay_timing():
    """Rebuild accepted ODE observations/forecasts, then calculate alternative.
    Hash identities must match before the alternative score is considered.
    """
    old=json.loads(Path(__file__).with_name("claim005_synthetic_corrective_report.json").read_text())["benchmarks"]["ode"]
    rng=random.Random(s.SEED+100)
    cal=[(h,u,s.reading(s.truth("ode",h,u),rng)) for h in s.HISTORIES for u in s.CAL_DOSES]
    fits=s.fit_models(cal)
    obs={}; preds={}; parts={}
    templates={}
    for part in q.PARTITIONS[2:]:
        contrasts={m:[] for m in s.RIVALS}
        for j in range(s.BLOCKS):
            h=s.HISTORIES[j%len(s.HISTORIES)]; u=s.TEST_DOSES[(j//len(s.HISTORIES))%len(s.TEST_DOSES)]
            key=(h,u); run=s.assign(part,j,dose=u).run
            if key not in templates:
                templates[key]={m:s.forecast_record(s.forecast(m,h,u,fits[m]["param"])) for m in s.MODELS}
            pred=templates[key]; preds[run]=pred
            ob=s.observation_record(s.reading(s.truth("ode",h,u),rng)); obs[run]=ob
            outcomes=event_outcomes(s.intervals(ob["trajectory"],.005),s.TIMES,s.TIME_GRID)
            for m in s.RIVALS: contrasts[m].append(time_pair(pred["ode"]["time"],pred[m]["time"],outcomes))
        parts[part]={m:_effect(vals) for m,vals in contrasts.items()}
    oh,fh=q.digest(obs),q.digest(preds)
    if (oh,fh)!=(old["observations_sha256"],old["forecast_sha256"]):
        raise ValueError("historical observation or forecast identity mismatch")
    return {"observation_sha256":oh,"forecast_sha256":fh,"alternative_timing":parts,
            "accepted_report_unchanged":True,"not_a_retroactive_upgrade":True}


def _all_none_interval(k,n):
    if k==0:return [0.,1-.05**(1/n)]
    if k==n:return [.05**(1/n),1.]
    r=math.sqrt(math.log(40)/(2*n))
    return [max(0.,k/n-r),min(1.,k/n+r)]


def null_control(n=1024,reps=REPS):
    """Equal marginal expected losses .08 with feasible contrasts +/-1.
    Test the real score gate on a favorable witness and on sampled counts.
    """
    rng=random.Random(SEED+1)
    witness=[(str(i),{m:{ch:q.Interval(v,v) for ch in ("trajectory","c","e")}
                       for m,v in (("ode",0.),("rival",1.))}) for i in range(n)]
    pass_witness=q.comparative_gate(witness,"ode",("rival",),("trajectory",))["status"]
    def gate(c,r):
        return c<=.1 and r>0 and c<=.9*r and r-c>math.sqrt(2*math.log(2*FAMILY/q.FAMILY_ALPHA)/n)
    joint=single=0
    for _ in range(reps):
        passes=[]
        for _ in range(2):
            c=r=0
            for _ in range(n):
                x=rng.random()
                c+=x<.08
                r+=.08<=x<.16
            p=gate(c/n,r/n); passes.append(p); single+=p
        joint+=all(passes)
    return {"n":n,"replicates":reps,"same_expected_loss":.08,"max_possible_advantage":1.,
            "confidence_radius":math.sqrt(2*math.log(2*FAMILY/q.FAMILY_ALPHA)/n),
            "favorable_witness":pass_witness,"individual_passes":single,
            "joint_passes":joint,"joint_pass_interval":_all_none_interval(joint,reps),
            "scope":"conditional score-level control, not full protocol type-I error"}


def cadence_power():
    """Prospective synthetic design exercise, not empirical n selection.
    A discrete joint predictive mixture, fixed shifted rival and missed
    checkpoints; shared event scoring. Sample independently by block.
    """
    event_times=(1.1,2.3,3.7,5.1,6.9,8.3,10.1,13.)
    records=[]
    for cadence in CADENCES:
        schedule=tuple(j*cadence for j in range(round(12/cadence)+1))
        grid=schedule
        prob=lambda shift: tuple(fmean(t>=x+shift for x in event_times) for t in grid)
        c,r=prob(0),prob(2.)
        # Fixed outcome mixture: eight event-time profiles; each missing
        # pattern defined before any simulated observations are produced.
        population=[]
        for t0 in event_times:
            for missing_phase in range(4):
                window=[None if missing_phase and j%10==missing_phase else
                        (q.Interval(.5,.5),q.Interval(.05,.05) if t>=t0 else q.Interval(.2,.2))
                        for j,t in enumerate(schedule)]
                population.append(time_pair(c,r,event_outcomes(window,schedule,grid)))
        for n in POWER_N:
            rng=random.Random(SEED+int(100*cadence)+n)
            passes=joint=0
            radius=math.sqrt(2*math.log(2*FAMILY/q.FAMILY_ALPHA)/n)
            for _ in range(REPS):
                pair=[]
                for _ in range(2):
                    rows=rng.choices(population,k=n)
                    ok=fmean(x[0] for x in rows)>radius and fmean(x[1] for x in rows)>=0
                    pair.append(ok); passes+=ok
                joint+=all(pair)
            ci=_all_none_interval(joint,REPS)
            records.append({"cadence":cadence,"n":n,"individual_passes":passes,
                "joint_passes":joint,"joint_power_interval":ci,"meets_fixture_power":ci[0]>=.90,
                "expected_paired_advantage":fmean(x[0] for x in population)})
    qualified=[x for x in records if x["meets_fixture_power"]]
    # Minimize number of readouts; ties prefer coarser cadence then fewer blocks.
    selected=min(qualified,key=lambda x:(x["n"]*(round(12/x["cadence"])+1),-x["cadence"],x["n"])) if qualified else None
    return {"records":records,"fixture_only_selection":selected,"replications":REPS,
            "actual_n":None,"scope":"one timing contrast; repeat after instrument calibration for every registered contrast"}


def build_report():
    manifest=assignment_inventory(dict.fromkeys(q.PARTITIONS,2),(0.,.5,1.))
    root=Path(__file__).parent
    artifacts={name:hashlib.sha256((root/name).read_bytes()).hexdigest() for name in (
        "claim005_pilot.py","claim005_pilot_design.json","claim005_qualification.py",
        "claim005_synthetic.py","claim005_synthetic_corrective_report.json")}
    return {"kind":"SPECIFICATION_SYNTHETIC_ONLY","empirical_execution_authorized":False,
            "artifact_sha256":artifacts,"actual_registration":None,"fixture_manifest_sha256":manifest["manifest_sha256"],
            "vocabulary_sha256":manifest["vocabulary_sha256"],"timing_replay":replay_timing(),
            "equal_loss_null":null_control(),"cadence_power":cadence_power()}


if __name__=="__main__":
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out",required=True)
    args=ap.parse_args()
    q.write_report(args.out,build_report())
