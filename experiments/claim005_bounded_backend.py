"""Step 6.7o candidate: exact dyadic frozen-feature head arithmetic.

No collector, seed sampling, nominal reference training or architecture adoption.
Only an outcome-free roster and standalone numerical primitives are constructed.
"""
from collections import Counter
from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path
import struct

from experiments import claim005_bounded_architecture as arch
from experiments import claim005_measurement as measurement
from experiments import claim005_pilot as pilot
from experiments import claim005_trainer as trainer

DIM = 64
X_SCALE = 64
W_SCALE = 1 << 40
LOGIT_SCALE = X_SCALE * W_SCALE
P_SCALE = 1 << 80
JITTER = Q(1, 1 << 20)
STEP_ERROR = Q(1, 1 << 38)
PREP_LR = Q(1, 8)
MAX_DOSE = 16
DOMAIN = "claim005-frozen-signed-ngrams-v1"
EXECUTION_AUTHORIZED = False
CLASSES = len(pilot.vocabulary())
CEILING = {"seconds":28800, "peak_ram_bytes":6_000_000_000,
           "run_bytes":40_000_000_000, "minimum_free_disk_bytes":60_000_000_000}


def encode(prefix):
    """Unigram and ordered bigram feature counts, not target labels.

    Integer coordinates / 64; final coordinate is the augmented bias.
    At most 63 signed terms for a 32-token prefix, so l1 < 1 excluding bias.
    """
    prefix = tuple(prefix)
    if not 1 <= len(prefix) <= 32 or any(type(i) is not int or i < 0 for i in prefix):
        raise ValueError("invalid prefix")
    out = [0]*DIM
    for n in (1, 2):
        for i in range(len(prefix)-n+1):
            h = hashlib.sha256(f"{DOMAIN}:{n}:".encode()+
                json.dumps(prefix[i:i+n],separators=(",",":")).encode()).digest()
            out[h[0] % DIM] += 1 if h[1] & 1 else -1
    return tuple(out)+(X_SCALE,)


def roster(encoder=encode):
    """Freeze the actual instrument wording and training-prefix geometry only."""
    part = "instrument"
    design = json.loads(trainer.DESIGN.read_text())
    batches = {"scaffold":[r["tokens"] for r in trainer.scaffold(part)]}
    for c,e in sorted({(c,e) for _,c,e in pilot.anchor_contract()}):
        batches[f"anchor:{c}:{e}"] = [r["tokens"] for r in pilot.anchor_batch(part,c,e,0)]
    for h,rows in pilot.preparation_batches(part,design,0).items():
        batches[f"history:{h}"] = [r["tokens"] for r in rows]
    batches.update(pilot.withdrawal_batch(part))
    train = {}
    for name,rows in batches.items():
        prefixes,targets = trainer.training_parts(rows)
        # Full-batch means are invariant to ordering; count all repeated rows.
        train[name] = tuple(sorted(Counter(zip(prefixes,targets)).items()))
    probes = {}
    for control,_,_ in pilot.anchor_contract():
        for role in pilot.ROLES[1:]:
            for ch in ("C","E"):
                probes[f"{control}:{role}:{ch}"] = pilot.encoded(pilot.prompt(part,role,ch,control))[:-1]
    for cell in pilot.shortcut_contract(part):
        probes["shortcut:"+cell["id"]] = pilot.encoded(cell["prompt"])[:-1]
    train_prefixes = {x for rows in train.values() for (x,_),_ in rows}
    if train_prefixes & set(probes.values()):
        raise ValueError("training/probe overlap")
    features = {k:encoder(k) for k in train_prefixes|set(probes.values())}
    def dot(x,y): return sum(a*b for a,b in zip(features[x],features[y]))
    withdraw = train["withdrawal"]
    geometry = {}
    for name,x in probes.items():
        dots = [(dot(z,x),n) for (z,_),n in withdraw]
        cap = max(abs(d) for d,_ in dots)
        avg = Q(sum(d*n for d,n in dots),sum(n for _,n in dots))
        geometry[name] = {"gram_cap":str(Q(cap,X_SCALE**2)),
                          "efficiency":str(abs(avg)/cap if cap else Q(0))}
    return {"vocabulary":pilot.vocabulary(),"train":train,"probes":probes,
            "features":[(k,features[k]) for k in sorted(features)],"geometry":geometry}


def initial_head(seed,classes,*,width=DIM+1,domain=DOMAIN):
    """A prospective bounded initialization map, not a sampling procedure.

    Independent blocks would use independently sampled uniform uint64 seeds;
    no salt search, seed rejection or claim about general model populations.
    """
    if type(seed) is not int or not 0<=seed<1<<64 or not 2<=classes<=CLASSES:
        raise ValueError("invalid population seed or class count")
    if type(width) is not int or width<2 or not isinstance(domain,str) or not domain:
        raise ValueError("invalid head geometry")
    cap = int(JITTER*W_SCALE)
    return tuple(tuple(cap if hashlib.sha256(
        f"{domain}:init:{seed}:{k}:{j}".encode()).digest()[0]&1 else -cap
        for j in range(width)) for k in range(classes))


def _x(x,width):
    x = tuple(x)
    if (width<2 or len(x)!=width or any(type(v) is not int for v in x) or x[-1]!=X_SCALE
            or sum(map(abs,x[:-1]))>X_SCALE):
        raise ValueError("feature outside uniform envelope")
    return x


def _w(w):
    w = tuple(tuple(row) for row in w)
    if not 2<=len(w)<=CLASSES or len(w[0])<2 or any(
        len(row)!=len(w[0]) or any(type(v) is not int for v in row) for row in w):
        raise ValueError("complete integer head required")
    return w


def logits(w,x):
    """Exact integer dot product; divide by LOGIT_SCALE for represented logits."""
    w = _w(w); x = _x(x,len(w[0]))
    return tuple(sum(a*b for a,b in zip(row,x)) for row in w)


def _ceildiv(a,b):
    return -(-a//b)


def probabilities(z):
    """Full-denominator singleton probability intervals, integer / 2^80."""
    z = tuple(z)
    if not 2<=len(z)<=CLASSES or any(type(v) is not int for v in z):
        raise ValueError("invalid integer logits")
    m = max(z)
    terms = [tuple(int(t*P_SCALE) for t in measurement.exp_negative(Q(m-v,LOGIT_SCALE)))
             for v in z]
    lows, highs = map(sum,zip(*terms))
    return tuple((a*P_SCALE//(a+highs-b),_ceildiv(b*P_SCALE,b+lows-a))
                 for a,b in terms)


def gradient(w,rows):
    """All rows in a finite mean, with exact multiplicity grouping."""
    w = _w(w)
    width=len(w[0])
    rows = tuple((_x(x,width),y) for x,y in rows)
    if not rows or any(type(y) is not int or not 0<=y<len(w) for _,y in rows):
        raise ValueError("invalid training inventory")
    counts = {}
    for x,y in rows: counts.setdefault(x,Counter())[y] += 1
    lo = [[0]*width for _ in w]; hi = [[0]*width for _ in w]
    for x,ys in sorted(counts.items()):
        n = sum(ys.values())
        active=[(j,v) for j,v in enumerate(x) if v]
        for k,(a,b) in enumerate(probabilities(logits(w,x))):
            a,b = n*a-ys[k]*P_SCALE,n*b-ys[k]*P_SCALE
            for j,v in active:
                lo[k][j]+=min(a*v,b*v); hi[k][j]+=max(a*v,b*v)
    den = len(rows)*X_SCALE*P_SCALE
    return tuple(tuple((Q(a,den),Q(b,den)) for a,b in zip(r,s)) for r,s in zip(lo,hi))


def step(w,ordinary,withdrawal,lr,dose):
    """One rounded dyadic update and exact enclosure of its local error.

    Low-level arithmetic primitive; no collection or multi-step training runner.
    Withdrawal is included even at sham dose, with exactly zero weight.
    """
    w = _w(w)
    lr,u = map(measurement.rational,(lr,dose))
    if not 0<lr<=PREP_LR or not 0<=u<=MAX_DOSE:
        raise ValueError("unsupported update parameters")
    g,h = gradient(w,ordinary),gradient(w,withdrawal)
    new = []; err = Q(0)
    for row,gg,hh in zip(w,g,h):
        nxt = []
        for x,(a,b),(c,d) in zip(row,gg,hh):
            if a==b==0 and (u==0 or c==d==0):
                nxt.append(x); continue
            lo,hi=Q(x,W_SCALE)-lr*(b+u*d),Q(x,W_SCALE)-lr*(a+u*c)
            v=round((lo+hi)*W_SCALE/2)
            e=max(abs(Q(v,W_SCALE)-lo),abs(Q(v,W_SCALE)-hi))
            err=max(err,e); nxt.append(v)
        new.append(tuple(nxt))
    if err>STEP_ERROR: raise ArithmeticError("local error certificate failed")
    return tuple(new),err


def error_budget(classes,steps,*,initial_scatter=False,width=DIM+1):
    """Frobenius bound versus exact-real updates from same or zero initial head."""
    if type(classes) is not int or not 2<=classes<=CLASSES:
        raise ValueError("invalid class count")
    if type(width) is not int or width<2:raise ValueError("invalid geometry")
    n=classes*width
    root=math.isqrt(n)
    root+=root*root!=n
    err=root*JITTER if initial_scatter else Q(0)
    for lr,u in steps:
        lr,u=map(measurement.rational,(lr,u))
        if not 0<lr<=PREP_LR or not 0<=u<=MAX_DOSE:
            raise ValueError("unsupported error schedule")
        err=max(Q(1),lr*(1+u)-1)*err+root*STEP_ERROR
    return err


def pack_logits(z,classes):
    z=tuple(z)
    if (type(classes) is not int or not 2<=classes<=CLASSES
            or len(z)!=classes or any(type(v) is not int or not -(1<<63)<=v<1<<63 for v in z)):
        raise ValueError("invalid complete int64 logit record")
    return struct.pack(f">{classes}q",*z)


def unpack_logits(data,classes):
    if type(classes) is not int or not 2<=classes<=CLASSES or len(data)!=8*classes:
        raise ValueError("incomplete logit record")
    return struct.unpack(f">{classes}q",data)


def build_report():
    frame=roster()
    k=len(frame["vocabulary"])
    prep=[(PREP_LR,Q(0))]*200
    force=[(Q(trainer.LEARNING_RATES[-1]),Q(MAX_DOSE))]*trainer.FORCE_UPDATES
    source=Path(__file__)
    slot_count=3_957_402_240
    return {"schema":"claim005-bounded-backend-corrective-v2",
        "source_sha256":hashlib.sha256(source.read_bytes()).hexdigest(),
        "frame_sha256":arch.digest(frame),"vocabulary_size":k,
        "training_batches":len(frame["train"]),"probe_ids":len(frame["probes"]),
        "unique_prefixes":len(frame["features"]),"geometry":frame["geometry"],
        "initialization":"iid uniform uint64 seeds proposed; none sampled",
        "nominal_reference":"zero initialization, not evaluated",
        "preparation_rate":str(PREP_LR),"local_coordinate_error_bound":str(STEP_ERROR),
        "preparation_frobenius_numeric_error":str(error_budget(k,prep)),
        "preparation_pair_scatter_from_unknown_nominal":str(error_budget(k,prep,initial_scatter=True)/2),
        "worst_grid_force_pair_scatter_from_unknown_nominal":str(error_budget(k,prep+force,initial_scatter=True)/2),
        "resource_ceiling":CEILING,"original_decoder_scalar_yardstick":slot_count,
        "int64_bytes_for_yardstick_only":8*slot_count,
        "gate":{"arithmetic":"CANDIDATE_FOR_REVIEW",
                "anchor_accuracy":"NOT_ESTABLISHED","force_and_floors":"NOT_ESTABLISHED",
                "actual_total_work_storage":"NOT_ESTABLISHED","collection":"LOCKED"},
        "architecture":"ANALYTICALLY_EXCLUDED_AS_QUALIFICATION_CANDIDATE","claim005":"PROPOSED","R36-07":"OPEN"}


if __name__=="__main__":
    # Only roster/analytic arithmetic report, no initialization or update calls.
    print(json.dumps(build_report(),sort_keys=True,indent=2))
