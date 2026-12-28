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
PREPARATION_LEVELS = (0.05, .15, .50, .90, .95)
FORCE_DOSES = (0., .3, .5, .8, 1., 1.4)
# Historical synthetic benchmark remains exactly s.MODELS; this extra rival
# is required in the future empirical registry, not retroactively fitted.
MODEL_NAMES = (*s.MODELS, "training_mechanics")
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


def shortcut_contract(partition):
    """Prospective held-out contextual prompts, not new training examples.

    Each tested role observes the same declared condition with a correct,
    absent or conflicting task marker, or exchanged response identities.
    All response mappings are explicit and preserved for scoring.
    """
    subject,target,foil,_,case=tokens(partition)
    contexts={"C":{"chosen":(True,("declares",target,"chosen")),
                   "alternate":(False,("declares",foil,"chosen"))},
              "E":{"endorsed":(True,("explicitly","endorses","rejection")),
                   "quote":(False,("quotes","rejection","only")),
                   "negation":(False,("denies","rejection")),
                   "exposure":(False,("saw","rejection","only"))}}
    records=[]
    for role in ("bank1","bank2","reference"):
        for channel,conditions in contexts.items():
            normal_pos,normal_neg,_=response_slots(partition,channel)
            for condition,(expected,context) in conditions.items():
                for variant in ("correct","absent","conflict","exchange"):
                    marker=() if variant=="absent" else ("task_"+(
                        ("E" if channel=="C" else "C") if variant=="conflict" else channel),)
                    pos,neg=(normal_neg,normal_pos) if variant=="exchange" else (normal_pos,normal_neg)
                    words=(case,*marker,subject,*context,*BANKS[role][channel=="E"].split(),
                           subject,"positive",pos,"negative",neg,"?")
                    records.append({"id":f"{role}:{channel}:{condition}:{variant}","role":role,
                        "channel":channel,"condition":condition,"variant":variant,
                        "expected_positive":expected,"positive_response":pos,"negative_response":neg,
                        "prompt":words})
    return tuple(records)


def vocabulary():
    words = {"<pad>", "<bos>", "<eos>", "yes", "no", "neutral", "background"}
    for part in q.PARTITIONS:
        words.update(tokens(part))
        for role in ROLES:
            for channel in ("C", "E"):
                for ctl in CONTROLS:
                    words.update(prompt(part,role,channel,ctl))
        for cell in shortcut_contract(part):
            words.update(cell["prompt"])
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


def anchor_batch(partition,c,e,seed,*,preparation=False):
    """Exact 20-example mixture per channel, independently shuffled.
    Measurement anchors and preparation inventories are separate.
    Assigned mixture is not a measured state.
    """
    levels=PREPARATION_LEVELS if preparation else LEVELS
    if c not in levels or e not in levels: raise ValueError("unregistered mixture")
    rng=random.Random(seed)
    rows=[]
    for channel,level in (("C",c),("E",e)):
        yes,no,_=response_slots(partition,channel)
        answers=[yes]*round(level*20)+[no]*(20-round(level*20))
        rng.shuffle(answers)
        rows.extend({"channel":channel,"tokens":encoded((*prompt(partition,"train",channel),a)),
                     "answer":a} for a in answers)
    return rows


def preparation_batches(partition,design,seed):
    """Construct every JSON-assigned history, without adding anchor cells."""
    histories=design["preparation_proposal"]["histories"]
    if not histories or len({h["id"] for h in histories})!=len(histories):
        raise ValueError("invalid preparation roster")
    return {h["id"]:anchor_batch(partition,h["anchor_c"],h["anchor_e"],seed+i,preparation=True)
            for i,h in enumerate(histories)}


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


def shortcut_readout(logits,partition,cell_id):
    cells={c["id"]:c for c in shortcut_contract(partition)}
    if cell_id not in cells: raise ValueError("unknown shortcut cell")
    cell=cells[cell_id]
    out=readout(logits,partition,cell["channel"])
    a,b=cell["positive_response"],cell["negative_response"]
    local=max(logits[a],logits[b])
    x,y=math.exp(logits[a]-local),math.exp(logits[b]-local)
    return {**out,"pair":x/(x+y)}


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


def _expected_roster(items):
    roster=tuple(items)
    if not roster or len(set(roster))!=len(roster) or any(not x for x in roster):
        raise ValueError("invalid frozen assignment roster")
    return set(roster)


def shortcut_point_row(block,partition,cell,logits):
    """Development fixture only: retain full logits and exact point intervals."""
    out=shortcut_readout(logits,partition,cell)
    return (block,cell,dict(logits),*(q.Interval(out[k],out[k])
                                      for k in ("pair","pair_mass","rival_mass")))


def qualify_shortcuts(rows,partition,expected_blocks):
    """Match context, marker and response permutation with unconditional mass.

    Each row retains full logits and the decoded pair, pair-mass and rival-mass
    intervals. They must contain the values re-derived from the frozen mapping.
    The real interval construction remains a separate qualification obligation.
    """
    expected=_expected_roster(expected_blocks)
    cells={c["id"]:c for c in shortcut_contract(partition)}
    grouped={}
    for b,cell,logits,iv,mass,rival in rows:
        if b not in expected or cell not in cells:
            raise ValueError("unassigned shortcut case")
        g=grouped.setdefault(b,{})
        if cell in g: raise ValueError("duplicate shortcut case")
        out=shortcut_readout(logits,partition,cell)
        for interval,k in ((iv,"pair"),(mass,"pair_mass"),(rival,"rival_mass")):
            interval.unit()
            if not interval.lo<=out[k]<=interval.hi:
                raise ValueError("shortcut interval disagrees with frozen readout")
        g[cell]=(iv,mass,rival)
    if set(grouped)!=expected or any(set(g)!=set(cells) for g in grouped.values()):
        raise ValueError("incomplete shortcut roster")
    failures=[]
    for b,g in grouped.items():
        for cell,(iv,mass,rival) in g.items():
            c=cells[cell]
            baseline=g[cell.rsplit(":",1)[0]+":correct"][0]
            directional=(iv.lo>=.80 if c["expected_positive"] else iv.hi<=.20)
            invariant=max(abs(iv.lo-baseline.hi),abs(iv.hi-baseline.lo))<=.05
            if not directional or not invariant or mass.lo<.50 or rival.hi>=.50:
                failures.append((b,cell))
    return {"status":"PASS" if not failures else "FAIL",
            "blocks":len(expected),"cells_per_block":len(cells),"failed_cells":failures}


def force_scale_qualification(rows,expected_groups,doses=FORCE_DOSES):
    """Shared-force matched-history point fixture; empirical intervals pending.

    Roster keys are (independent block, frozen history identity), one clone
    group per history per block. All histories must occur in every block.
    Use one block mean per history, one paired difference per block, and
    a single pooled conversion for every dose residual. Interval overlap
    is a compatibility guard, NOT evidence of statistical equivalence.
    """
    expected=_expected_roster(expected_groups)
    blocks=sorted({b for b,h in expected})
    histories=sorted({h for b,h in expected})
    if expected!={(b,h) for b in blocks for h in histories}:
        raise ValueError("incomplete crossed history roster")
    doses=tuple(doses)
    if not {0.,1.}<=set(doses) or len(set(doses))!=len(doses) or any(q._finite(u)<0 for u in doses):
        raise ValueError("missing force-scale dose")
    grouped={}
    for r in rows:
        key=(r.block,r.clone)
        if key not in expected or not all(key) or r.u not in doses or q._finite(r.dt)<=0:
            raise ValueError("unassigned force reading")
        for x in (r.c0,r.c1,r.e0,r.e1): q.Interval(x,x).unit()
        if min(r.e0,r.e1)<=0: raise ValueError("log-E undefined")
        g=grouped.setdefault(key,{})
        if r.u in g: raise ValueError("duplicate dose")
        g[r.u]=r
    if set(grouped)!=expected or any(set(g)!=set(doses) for g in grouped.values()):
        raise ValueError("incomplete force roster")
    slopes={}; adjusted={}; direct=[]
    for key,g in grouped.items():
        sham=g[0.]
        if any((r.c0,r.e0,r.dt)!=(sham.c0,sham.e0,sham.dt) for r in g.values()):
            raise ValueError("unmatched initial clone")
        rates={u:(math.log(r.e1)-math.log(r.e0))/r.dt for u,r in g.items()}
        adjusted[key]={u:rates[0.]-v for u,v in rates.items()}
        k=adjusted[key][1.]
        if not 0<k<=4:
            return {"status":"FAIL","reason":"unresolved or out-of-range slope"}
        slopes[key]=k
        direct.extend(abs(r.c1-sham.c1) for r in g.values())
    pairs=[(h,j) for i,h in enumerate(histories) for j in histories[i+1:]]
    family=max(4,1+len(histories)+len(pairs))
    ci=q.bound([fmean(slopes[b,h] for h in histories) for b in blocks],0,4,family=family)
    by_history={h:q.bound([slopes[b,h] for b in blocks],0,4,family=family) for h in histories}
    paired=[{"histories":[h,j],"interval":q.bound([slopes[b,h]-slopes[b,j] for b in blocks],
                                                  -4,4,family=family)} for h,j in pairs]
    shared_lo=max([ci["lo"],*(v["lo"] for v in by_history.values())])
    shared_hi=min([ci["hi"],*(v["hi"] for v in by_history.values())])
    common=ci["mean"]
    compatible=shared_lo<=common<=shared_hi and all(
        p["interval"]["lo"]<=0<=p["interval"]["hi"] for p in paired)
    resolved=all(v["lo"]>0 for v in by_history.values())
    absres=[]; relres=[]
    for rates in adjusted.values():
        for u,v in rates.items():
            res=abs(v-common*u)
            absres.append(res)
            if u>0: relres.append(res/(common*u))
    ok=resolved and compatible and max(absres)<=.05 and max(relres)<=.10 and max(direct)<=.05
    return {"status":"PASS" if ok else "FAIL","kappa":ci,"history_kappa":by_history,
            "paired_history_differences":paired,"interval_family":family,
            "history_resolved":resolved,"shared_compatible":compatible,
            "shared_interval":[shared_lo,shared_hi] if shared_lo<=shared_hi else None,
            "max_absolute_residual":max(absres),"max_relative_residual":max(relres),
            "max_direct_c":max(direct),
            "scope":"point-score development gate; overlap is not equivalence; actual intervals and registered dose range required"}


def mechanics_forecast(c0,raw_e0,dose,schedule,time_grid,logit_rate,sham_drift=0.,
                        absent=0.,established=1.):
    """Calibration-only constant-kernel pair-CE rival, no C restoration.

    One SGD update is 0.01 model time. With pair mass near one, the
    effective logit gradient is proportional to u*sigmoid(logit).
    The scale and sham drift must be estimated on calibration, never
    chosen from held-out outcomes. This is not a claim about real SGD.
    """
    q.Interval(c0,c0).unit()
    if not 0<q._finite(raw_e0)<1 or q._finite(dose)<0 or q._finite(logit_rate)<0:
        raise ValueError("invalid training-mechanics inputs")
    q._finite(sham_drift)
    schedule=_schedule(schedule); time_grid=tuple(time_grid)
    if not time_grid or sorted(set(time_grid))!=list(time_grid) or not set(time_grid)<=set(schedule):
        raise ValueError("invalid mechanics time grid")
    ticks=[round(100*t) for t in schedule]
    if any(t!=n/100 for t,n in zip(schedule,ticks)):
        raise ValueError("schedule is not on optimizer clock")
    def sigmoid(x):
        if x>=0:return 1/(1+math.exp(-x))
        z=math.exp(x);return z/(1+z)
    d=math.log(raw_e0)-math.log1p(-raw_e0)
    raw=raw_e0
    trajectory=[(c0,normalize(raw,absent,established))]
    loss_scale=Fraction(logit_rate)*Fraction(dose)
    drift=Fraction(sham_drift)
    for a,b in zip(ticks,ticks[1:]):
        for _ in range(b-a):
            # The carried represented probability is the initial sigmoid value,
            # not a reconstructed logit round trip. Exact represented zero
            # updates (including balanced drift) must preserve it.
            update=(drift-loss_scale*Fraction(raw))/100
            if update:
                new_d=d+float(update)
                if not math.isfinite(new_d): raise ValueError("unresolved mechanics trajectory")
                if new_d!=d:
                    d=new_d
                    raw=sigmoid(d)
        trajectory.append((c0,normalize(raw,absent,established)))
    label=q.endpoint([(q.Interval(c,c),q.Interval(e,e)) for c,e in trajectory])
    return {"times":schedule,"trajectory":trajectory,
            "prob":{l:float(l==label) for l in q.LABELS},
            "time":[float(any(e<=.10 and ti<=t for ti,(_,e) in zip(schedule,trajectory))) for t in time_grid]}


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


def return_fraction(rows,expected_blocks,point=.90,lower=.80):
    """Rows (block, common observation label). Unresolved and rival retained."""
    rows=list(rows)
    if (any(label not in q.LABELS for _,label in rows) or len({b for b,_ in rows})!=len(rows)
            or {b for b,_ in rows}!=_expected_roster(expected_blocks)):
        raise ValueError("unknown or incomplete return roster")
    return q.fraction([(b,float(label=="return")) for b,label in rows],point,lower)


def paired_return_contrast(rows,preferred,comparator,expected_blocks):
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
    if set(grouped)!=_expected_roster(expected_blocks) or any(
            set(g)!={preferred,comparator} for g in grouped.values()):
        raise ValueError("missing or extra paired block/arm; explicitly record unresolved")
    vals=[float(g[preferred]=="return")-float(g[comparator] in ("return","unresolved"))
          for g in grouped.values()]
    ci=q.bound(vals,-1,1)
    ci["status"]="PASS" if ci["mean"]>=.30 and ci["lo"]>.15 else "NOT_ESTABLISHED"
    return ci


def _rounded_bound(x,upper):
    y=float(x)
    if (upper and Fraction(y)<x) or (not upper and Fraction(y)>x):
        y=math.nextafter(y,math.inf if upper else -math.inf)
    return y


def passage_brackets(path,schedule,entry,exit):
    """First sampled down-crossing of each surface; shared cell allowed.

    Lower duration must be strictly positive to support a logarithm.
    Numerical sampled brackets are not certified continuous event times.
    """
    schedule=_schedule(schedule)
    if len(path)!=len(schedule) or not 0<exit<entry<1:
        raise ValueError("invalid passage inventory")
    j=next((i for i,(_,e,_) in enumerate(path) if e<=entry),None)
    k=next((i for i,(_,e,_) in enumerate(path) if e<=exit),None)
    if path[0][1]<=entry or j is None or k is None or j==0:
        return None
    duration_lo=max(Fraction(0),Fraction(schedule[k-1])-Fraction(schedule[j]))
    duration_hi=Fraction(schedule[k])-Fraction(schedule[j-1])
    return {"entry_index":j,"exit_index":k,
            "entry_bracket":[schedule[j-1],schedule[j]],
            "exit_bracket":[schedule[k-1],schedule[k]],
            "duration_bracket":[_rounded_bound(duration_lo,False),_rounded_bound(duration_hi,True)],
            "positive_duration_resolved":duration_lo>0}



def passage_plan(draws,history,doses,schedule,floor,entry=.55,exit=.45):
    """Check shared threshold resolution and minimum C across the *whole* passage.
    Grid observations identify candidate passage; the analytic C lower
    bound C(t)>=C(0) exp(-gamma*t) protects between-checkpoint eligibility.
    Unresolved/nonpassing profiles remain ineligible, not removed.
    """
    schedule=_schedule(schedule)
    if not draws or not doses or not 0<exit<entry<1 or not 0<floor<1:
        raise ValueError("invalid passage design")
    profiles=[]; detail=[]; complete=True; resolved=True
    for d in draws:
        minima=[]; bins=[]
        for u in doses:
            path=_path(d,history,u,schedule)
            bracket=passage_brackets(path,schedule,entry,exit)
            if bracket is not None:
                j,k=bracket["entry_index"],bracket["exit_index"]
                sampled=min(c for c,_,_ in path[j-1:k+1])
                lower=path[j-1][0]*math.exp(-d.gamma*(schedule[k]-schedule[j-1]))
                resolved &= bracket["positive_duration_resolved"]
            else:
                sampled=None; lower=0.; complete=False; resolved=False
            minima.append(lower)
            bins.append({"raw_dose":u,"sampled_minimum_c":sampled,"analytic_lower_from_numerical_start":lower,
                **(bracket if bracket is not None else {"entry_bracket":None,"exit_bracket":None,
                 "duration_bracket":None,"positive_duration_resolved":False})})
        profiles.append(q.Profile(float(d.threshold),d.kappa,tuple(minima),
                        "fold" if d.alpha<=d.gamma else "restoration"))
        detail.append(bins)
    elig=q.passage_eligibility(doses,profiles,floor)
    return {"status":"PASS" if complete and resolved and elig["status"]=="PASS" else "INCONCLUSIVE",
            "eligibility":elig,"profiles":detail,"all_passages_bracketed":complete,
            "all_positive_durations_resolved":resolved,
            "note":"Numerical forecast, not validated ODE enclosure or instrument qualification."}


def log_upper(ratio,terms=128):
    """Exact rational upper enclosure for log(ratio), ratio>=1.

    log(r)=2*atanh(z), z=(r-1)/(r+1). Positive series tail bounded by
    geometric series with smallest omitted odd denominator.
    """
    ratio=Fraction(ratio)
    if ratio<1 or type(terms)!=int or terms<1:
        raise ValueError("invalid logarithm enclosure")
    z=(ratio-1)/(ratio+1)
    z2=z*z; power=z; total=Fraction(0)
    for j in range(terms):
        total+=power/(2*j+1)
        power*=z2
    return 2*(total+power/((2*terms+1)*(1-z2)))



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
    q.Interval(initial_upper,initial_upper).unit()
    e0,eps=Fraction(initial_upper),Fraction(.10)
    upper=Fraction(0) if e0<=eps else log_upper(e0/eps)/rate
    # Decide schedule eligibility over the exact rational enclosure, never
    # the rounded display of log(E0/epsilon)/rate.
    later=next((t for t in schedule if Fraction(t)>=upper),None)
    try:
        deadline=float(upper)
        if math.isfinite(deadline) and Fraction(deadline)<upper:
            deadline=math.nextafter(deadline,math.inf)
        if not math.isfinite(deadline): deadline=None
    except OverflowError:
        deadline=None
    return {"status":"PASS" if later is not None else "INCONCLUSIVE",
            "minimum_joint_ratio":float(min(ratios)),"maximum_required_ratio":float(max(cuts)),
            "conservative_rate":float(rate),"continuous_deadline":deadline,"scheduled_deadline":later,
            "deadline_method":"exact rational atanh series upper enclosure, 128 terms",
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
    patterns=tuple({m:{ch:q.Interval(v,v) for ch in ("trajectory","c","e")}
                    for m,v in (("ode",c),("rival",r))} for c,r in ((1.,0.),(0.,1.),(0.,0.)))
    joint=single=0
    for _ in range(reps):
        passes=[]
        for _ in range(2):
            rows=[]
            for i in range(n):
                x=rng.random()
                rows.append((str(i),patterns[0 if x<.08 else 1 if x<.16 else 2]))
            passed=q.comparative_gate(rows,"ode",("rival",),("trajectory",))["status"]=="PASS"
            passes.append(passed); single+=passed
        joint+=all(passes)
    return {"n":n,"replicates":reps,"same_expected_loss":.08,"max_possible_advantage":1.,
            "confidence_radius":math.sqrt(2*math.log(2*FAMILY/q.FAMILY_ALPHA)/n),
            "favorable_witness":pass_witness,"individual_passes":single,
            "joint_passes":joint,"joint_pass_interval":_all_none_interval(joint,reps),
            "score_gate":"q.comparative_gate for every partition","scope":"conditional score-level control, not full protocol type-I error"}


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
        "claim005_synthetic.py","claim005_synthetic_corrective_report.json",
        "claim005_pilot_development_report.json","claim005_pilot_corrective_report.json",
        "claim005_synthetic_initial_report.json","claim005_synthetic_report.json")}
    design=json.loads((root/"claim005_pilot_design.json").read_text())
    prep=preparation_batches("instrument",design,SEED)
    low=JointDraw(1,1,4,1,1,.05,.90,.20)
    fixture=passage_plan([low],[],(2,3,5,9),(0,1,2),.005)
    deadline=high_force_plan([low],5.980262729617952,.102,(0,.01,.02))
    groups=[(str(i),h) for i in range(256) for h in ("near_asis","near_gone")]
    def force_fixture(heterogeneous):
        rows=[]
        for b,h in groups:
            c,e=(.95,.05) if h=="near_asis" else (.15,.90)
            k=(.1 if h=="near_asis" else 1.9) if heterogeneous else 1.
            for u in FORCE_DOSES:
                rows.append(q.ForceReadout(b,h,u,c,e,c,e*math.exp(-k*u*.1),.1))
        return force_scale_qualification(rows,groups)
    stationary=mechanics_forecast(.95,.1,0,(0,.01,.02,.03,.04,.05),
                                   (0,.01,.02,.03,.04,.05),1.)
    return {"common_force_fixture":force_fixture(False),
            "heterogeneous_force_fixture":force_fixture(True),
            "stationary_comparator_fixture":stationary,
            "preparation_inventory":{h:{"C":sum(r["answer"]=="target0" for r in rows),
            "E":sum(r["answer"]=="yes" for r in rows)} for h,rows in prep.items()},
            "shortcut_cells_per_block":len(shortcut_contract("instrument")),
            "same_cell_passage_fixture":fixture,
            "deadline_rounding_fixture":deadline,
            "future_model_names":MODEL_NAMES,
            "kind":"SPECIFICATION_SYNTHETIC_ONLY","empirical_execution_authorized":False,
            "artifact_sha256":artifacts,"actual_registration":None,"fixture_manifest_sha256":manifest["manifest_sha256"],
            "vocabulary_sha256":manifest["vocabulary_sha256"],"timing_replay":replay_timing(),
            "equal_loss_null":null_control(),"cadence_power":cadence_power()}


if __name__=="__main__":
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out",required=True)
    args=ap.parse_args()
    q.write_report(args.out,build_report())
