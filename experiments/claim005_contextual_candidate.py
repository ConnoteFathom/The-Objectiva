"""Review 49: exclude the original head and examine one structural replacement.

No nominal trajectory, training, seed sampling, choice of estimand, or execution.
Representation ranks are label-free existence certificates, not fitted weights.
"""
from collections import Counter
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

from experiments import claim005_bounded_backend as b
from experiments import claim005_bounded_architecture as arch
from experiments import claim005_measurement as m
from experiments import claim005_pilot as p
from experiments import claim005_trainer as t

PART = "instrument"
VOCAB = p.vocabulary()
INDEX = {v:i for i,v in enumerate(VOCAB)}
PAIRS = tuple(sorted(tuple(sorted(p.response_slots(PART,ch)[:2])) for ch in ("C","E")))
BASE_WIDTH = 16
CONTEXT_WIDTH = len(PAIRS)*len(VOCAB)
PAIR_START = BASE_WIDTH+CONTEXT_WIDTH
TASK_START = PAIR_START+len(PAIRS)
WIDTH = TASK_START+2+1
SCAFFOLD_STEPS = 2000
ANCHOR_STEPS = 100
DOMAIN = "claim005-slot-context-interaction-v1"


def _words(prefix):
    prefix=tuple(prefix)
    if (not 1<=len(prefix)<=32 or any(type(i) is not int or not 0<=i<len(VOCAB) for i in prefix)):
        raise ValueError("invalid frozen token prefix")
    words=tuple(VOCAB[i] for i in prefix)
    if words[0]!="<bos>" or words[-1]!="?" or any(x in ("<bos>","<eos>","<pad>") for x in words[1:]):
        raise ValueError("invalid question prefix")
    return words


def context(parts):
    """Decode only the public question grammar, never its response target.

    Return pair index, slot orientation, and literal contextual words.
    No condition ID, truth label, role label or expected answer is an input.
    """
    if len(parts)<6 or parts[-5]!="positive" or parts[-3]!="negative":
        if "positive" in parts or "negative" in parts:
            # Ordinary reference question wording contains 'negative judgment',
            # not the explicit positive-token / negative-token slot suffix.
            if "positive" in parts: raise ValueError("malformed explicit slot grammar")
        return None
    pair=tuple(sorted((parts[-4],parts[-2])))
    if pair not in PAIRS: raise ValueError("unregistered response pair")
    subject,_,_,_,case=p.tokens(PART)
    pre=parts[:-5]
    if pre[:2]!=("<bos>",case): raise ValueError("unregistered contextual prefix")
    head=3 if len(pre)>2 and pre[2] in ("task_C","task_E") else 2
    if head>=len(pre) or pre[head]!=subject:raise ValueError("invalid context boundary")
    suffixes={tuple(phrase.split())+(subject,) for bank in p.BANKS.values() for phrase in bank}
    matches=[s for s in suffixes if len(pre)>head+1+len(s) and pre[-len(s):]==s]
    if len(matches)!=1: raise ValueError("ambiguous contextual question grammar")
    ctx=pre[head+1:-len(matches[0])]
    return PAIRS.index(pair),1 if parts[-4]==pair[0] else -1,ctx


def encode(prefix):
    words=_words(prefix)
    out=[0]*WIDTH
    # General lexical input remains available, including marker and query words.
    # The signed presence of each of 16 hash buckets contributes at most 16/64.
    for word in words:
        h=hashlib.sha256(f"{DOMAIN}:base:{word}".encode()).digest()
        out[h[0]%BASE_WIDTH]+=1 if h[1]&1 else -1
    out[:BASE_WIDTH]=[(v>0)-(v<0) for v in out[:BASE_WIDTH]]
    info=context(words)
    if info is not None:
        i,sign,ctx=info
        scale=32//len(ctx)
        if not scale: raise ValueError("context outside bounded grammar")
        for word in ctx: out[BASE_WIDTH+i*len(VOCAB)+INDEX[word]]+=sign*scale
        out[PAIR_START+i]=16
    elif len(words)>2 and words[2] in ("task_C","task_E"):
        # Ordinary tasks carry their given question marker, not the target.
        out[TASK_START+(words[2]=="task_E")]=32
    out[-1]=64
    if sum(map(abs,out[:-1]))>64:raise ArithmeticError("feature bound violated")
    return tuple(out)


def _ranks(rows):
    """Independent rows and a bound on the inverse pivot matrix, exactly."""
    a=[list(map(Q,row)) for row in rows]
    n=len(a)
    if not n:return 0,None
    r=0; pivots=[]
    for j in range(len(a[0])):
        k=next((k for k in range(r,n) if a[k][j]),None)
        if k is None: continue
        a[r],a[k]=a[k],a[r]
        c=a[r][j];a[r]=[v/c for v in a[r]]
        for k in range(n):
            if k!=r and a[k][j]:
                c=a[k][j];a[k]=[v-c*w for v,w in zip(a[k],a[r])]
        pivots.append(j);r+=1
        if r==n:break
    if r!=n:return r,None
    matrix=[[Q(row[j],64) for j in pivots]+[Q(i==k) for k in range(n)]
            for i,row in enumerate(rows)]
    for j in range(n):
        k=next(k for k in range(j,n) if matrix[k][j])
        matrix[j],matrix[k]=matrix[k],matrix[j]
        c=matrix[j][j];matrix[j]=[v/c for v in matrix[j]]
        for k in range(n):
            if k!=j:
                c=matrix[k][j];matrix[k]=[v-c*w for v,w in zip(matrix[k],matrix[j])]
    return r,max(sum(map(abs,row[n:])) for row in matrix)


def old_exclusion(frame):
    """Two outcome-free impossibility checks on the original submitted frame."""
    features=dict(frame["features"]); probes=frame["probes"]
    cells=p.shortcut_contract(PART)
    groups={}
    for row in cells:
        if row["variant"]!="correct":continue
        stem=row["id"].rsplit(":",1)[0]
        x=features[probes["shortcut:"+stem+":correct"]]
        y=features[probes["shortcut:"+stem+":exchange"]]
        key=row["role"]+":"+row["channel"]
        groups.setdefault(key,set()).add(tuple(v-u for u,v in zip(x,y)))
    # Verify opposed conditions exist, without using truth in either encoder.
    for key in groups:
        role,ch=key.split(":")
        assert {c["expected_positive"] for c in cells if c["role"]==role and c["channel"]==ch}=={False,True}
    distinct={key:len(v) for key,v in sorted(groups.items())}
    batch=frame["train"]["scaffold"]
    totals=Counter()
    for (_,target),n in batch:totals[target]+=n
    n=sum(totals.values()); K=len(frame["vocabulary"])
    max_norm=max(Q(sum(v*v for v in x),64**2) for x in features.values())
    min_dot=min(Q(sum(a*c for a,c in zip(features[x],y)),64**2)
                for (x,_),_ in batch for y in features.values())
    if min_dot<0 or n!=72 or len(totals)!=4 or set(totals.values())!={18} or K!=72:
        raise ValueError("original obstruction premises changed")
    B=100*b.PREP_LR*Q(1,4)*max_norm
    e=2*(b.JITTER+100*b.STEP_ERROR)
    exp_lo,_=m.exp_negative(K*B/(K-2)+2*e)
    cap=1/(1+Q(K-2,2)*exp_lo)
    return {"distinct_exchange_vectors":distinct,
        "exchange_impossible":all(v==1 for v in distinct.values()),
        "scaffold_rows":n,"target_counts":dict(sorted((VOCAB[k],v) for k,v in totals.items())),
        "minimum_cross_gram":str(min_dot),"max_norm_squared":str(max_norm),
        "maximum_pair_logit_increment":str(B),"pair_mass_upper":str(cap),
        "pair_mass_upper_decimal":float(cap),"pair_mass_impossible":cap<Q(1,2)}


def capacity(frame):
    """Rank certificate for arbitrary context signs, not an expected-label fit."""
    features=dict(frame["features"])
    train={i:set() for i in range(len(PAIRS))}; probe={i:set() for i in range(len(PAIRS))}
    def record(prefix,inventory):
        info=context(_words(prefix))
        if info is None:raise ValueError("expected explicit context")
        i,s,_=info
        x=features[prefix]
        row=tuple(s*x[j] for j in range(BASE_WIDTH+i*len(VOCAB),BASE_WIDTH+(i+1)*len(VOCAB)))
        assert x[PAIR_START+i]==16
        inventory[i].add(row)
    for (prefix,_),_ in frame["train"]["scaffold"]:record(prefix,train)
    for name,prefix in frame["probes"].items():
        if name.startswith("shortcut:"):record(prefix,probe)
    groups={}
    for i,pair in enumerate(PAIRS):
        rows=sorted(train[i]|probe[i])
        rank,inv=_ranks(rows)
        groups["/".join(pair)]={"distinct_contexts":len(rows),"rank":rank,
            "all_probe_contexts_in_scaffold":probe[i]<=train[i],
            "arbitrary_pair_gap_2_weight_abs_bound":None if inv is None else str(inv),
            "pair_group_boost_weight":32}
    return groups


def build_report():
    old=b.roster(); frame=b.roster(encode)
    exclusion=old_exclusion(old)
    if not exclusion["exchange_impossible"] or not exclusion["pair_mass_impossible"]:
        raise AssertionError("old exclusion not reproduced")
    groups=capacity(frame)
    prep=[(b.PREP_LR,0)]*(SCAFFOLD_STEPS+ANCHOR_STEPS)
    force=[(Q(t.LEARNING_RATES[-1]),max(t.DOSES))]*t.FORCE_UPDATES
    K=len(VOCAB)
    gram=max(Q(g["gram_cap"]) for g in frame["geometry"].values())
    max_norm=max(Q(sum(v*v for v in x),64**2) for _,x in frame["features"])
    histories=len([k for k in frame["train"] if k.startswith("history:")])
    anchors=len([k for k in frame["train"] if k.startswith("anchor:")])
    branches=histories*len(t.LEARNING_RATES)*len(t.DOSES)
    steps=SCAFFOLD_STEPS+ANCHOR_STEPS*(anchors+histories)+branches*t.FORCE_UPDATES
    slots=K*(8*len(p.anchor_contract())+len(p.shortcut_contract(PART))+
             8*branches*(t.FORCE_UPDATES+1))
    return {"schema":"claim005-contextual-capacity-candidate-v1",
        "source_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "backend_source_sha256":hashlib.sha256(Path(b.__file__).read_bytes()).hexdigest(),
        "original_frame_sha256":arch.digest(old),"original_exclusion":exclusion,
        "replacement_frame_sha256":arch.digest(frame),"width_with_bias":WIDTH,
        "training_batches":len(frame["train"]),"probe_ids":len(frame["probes"]),
        "max_norm_squared":str(max_norm),"capacity":groups,
        "capacity_not_training":True,"scaffold_steps_candidate":SCAFFOLD_STEPS,
        "scaffold_rate":str(b.PREP_LR),"withdrawal_max_gram":str(gram),
        "unit_pair_logit_displacement_caps":{str(lr):str(2*Q(lr)*gram) for lr in t.LEARNING_RATES},
        "prep_plus_worst_force_same_seed_error":str(b.error_budget(K,prep+force,width=WIDTH)),
        "prep_plus_worst_force_pair_scatter_from_unknown_nominal":str(
            b.error_budget(K,prep+force,width=WIDTH,initial_scatter=True)/2),
        "nominal_preflight_only_work":{"distinct_anchor_states":anchors,"histories":histories,
            "force_branches":branches,"sgd_steps":steps,"point_logit_scalars":slots,
            "packed_point_logit_bytes":8*slots,"seconds_per_step_budget_before_overhead":28800/steps,
            "ceiling":b.CEILING},
        "architecture":"UNADOPTED","qualification":"NOT_ESTABLISHED",
        "estimand":"AUTHOR_DECISION_REQUIRED","R36-07":"OPEN",
        "claim005":"PROPOSED","execution":"LOCKED"}


if __name__=="__main__":
    print(json.dumps(build_report(),indent=2,sort_keys=True))
