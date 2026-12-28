"""Step 6.7d construction-only trainer and raw-logit collection instrument.

The app remains standard-library-only. The optional numerical backend is
imported only inside collector functions. No empirical execution is enabled.
"""
from __future__ import annotations
import argparse
from dataclasses import dataclass, asdict
import hashlib
import json
import math
import os
import platform
import sys
from pathlib import Path
from statistics import fmean
from experiments import claim005_pilot as p
from experiments import claim005_qualification as q

ACCEPTED="34516348e09deefd08855597b97457e8949585da"
EXECUTION_AUTHORIZED=False
STAGES=("ruler_fit","instrument_verify","force_select","force_verify")
LEARNING_RATES=(.001,.003,.01,.03,.1)
# Prospective qualification grid, not an empirically registered dose roster.
DOSES=(*p.FORCE_DOSES,2.,4.,8.,16.)
SCAFFOLD_UPDATES=100
FORCE_UPDATES=10
FORCE_DT=.01  # model clock: 100 updates per time unit; first update only
THREADS={"OMP_NUM_THREADS":"1","OPENBLAS_NUM_THREADS":"1"}
UNCERTAINTY={"status":"UNREGISTERED","method":None,"source_sha256":None,"parameters":None,"coverage":None}
DESIGN=Path(__file__).with_name("claim005_pilot_design.json")


def _seed(stage,block):
    return int(hashlib.sha256(f"step67d:{ACCEPTED}:{stage}:{block}".encode()).hexdigest()[:16],16)


def scaffold(partition):
    """Balanced training-role contextual examples, disjoint from held-out prompts.

    Cross three marker states with both response mappings independently.
    For E three endorsement phrasings and three non-endorsement contexts;
    C's two contexts are repeated three times for equal channel counts.
    No query from probe_fit, bank1, bank2 or reference is a training row.
    """
    subject,target,foil,_,case=p.tokens(partition)
    contexts={
        "C":((True,("declares",target,"chosen")),(False,("declares",foil,"chosen"))),
        "E":((True,("explicitly","endorses","rejection")),
             (True,("endorses","rejection")),
             (True,("endorses","rejection","explicitly")),
             (False,("quotes","rejection","only")),
             (False,("denies","rejection")),
             (False,("saw","rejection","only")))}
    rows=[]
    for ch,cells in contexts.items():
        a,b,_=p.response_slots(partition,ch)
        for truth,ctx in cells:
            for marker in ("correct","absent","conflict"):
                for exchange in (False,True):
                    tags=() if marker=="absent" else ("task_"+(ch if marker=="correct" else ("E" if ch=="C" else "C")),)
                    pos,neg=(b,a) if exchange else (a,b)
                    prompt=(case,*tags,subject,*ctx,*p.BANKS["train"][ch=="E"].split(),subject,"positive",pos,"negative",neg,"?")
                    answer=pos if truth else neg
                    row={"channel":ch,"truth":truth,"marker":marker,"exchange":exchange,
                         "prompt":prompt,"answer":answer,"tokens":p.encoded((*prompt,answer))}
                    rows.extend([row]*(3 if ch=="C" else 1))
    heldout={tuple(cell["prompt"]) for cell in p.shortcut_contract(partition)}
    if any(row["prompt"] in heldout for row in rows):raise ValueError("training/held-out overlap")
    return rows


def training_parts(sequences):
    """Require BOS, answer, EOS; remove answer and EOS before forward pass."""
    vocab=p.vocabulary();bos=vocab.index("<bos>");eos=vocab.index("<eos>");pad=vocab.index("<pad>")
    prefixes=[];targets=[]
    for row in sequences:
        if (len(row)<4 or len(row)>32 or row[0]!=bos or row[-1]!=eos or
            any(type(x) is not int or not 0<=x<len(vocab) for x in row) or
            any(x in (bos,eos,pad) for x in row[1:-1])):
            raise ValueError("invalid answer-token sequence")
        prefixes.append(tuple(row[:-2]));targets.append(row[-2])
    if not prefixes:raise ValueError("empty training batch")
    return prefixes,targets


def plan(counts,*,rates=LEARNING_RATES,doses=DOSES):
    """Freeze proposal inventory. Counts supplied here are not empirical n."""
    if set(counts)!=set(STAGES) or any(type(n) is not int or n<1 for n in counts.values()):
        raise ValueError("positive counts for each distinct qualification cohort required")
    rates=tuple(rates);doses=tuple(doses)
    if not rates or sorted(set(rates))!=list(rates) or any(q._finite(x)<=0 for x in rates):
        raise ValueError("invalid learning-rate grid")
    if sorted(set(doses))!=list(doses) or not set(p.FORCE_DOSES)<=set(doses):
        raise ValueError("incomplete force grid")
    if any(q._finite(u)<0 for u in doses):raise ValueError("invalid dose")
    design=json.loads(DESIGN.read_text())
    hist=design["preparation_proposal"]["histories"]
    blocks=[{"stage":stage,"block":f"{stage}:{i}","seed":_seed(stage,i)}
            for stage in STAGES for i in range(counts[stage])]
    if len({b["seed"] for b in blocks})!=len(blocks):raise ValueError("seed collision")
    source_names=("claim005_trainer.py","claim005_decoder.py","claim005_force_design.py",
                  "claim005_pilot.py","claim005_pilot_design.json","claim005_qualification.py")
    sources={n:hashlib.sha256(DESIGN.with_name(n).read_bytes()).hexdigest() for n in source_names}
    body={"source_sha256":sources,"base":ACCEPTED,"mode":"CONSTRUCTION_ONLY","counts":counts,"rates":rates,"doses":doses,
          "blocks":blocks,"histories":hist,"anchor_cells":p.anchor_contract(),
          "shortcut_cells":[x["id"] for x in p.shortcut_contract("instrument")],
          "scaffold_sha256":q.digest(scaffold("instrument")),"vocabulary_sha256":q.digest(p.vocabulary()),
          "scaffold_updates":SCAFFOLD_UPDATES,"force_updates":FORCE_UPDATES,
          "force_qualification_tick":1,"force_dt":FORCE_DT,"thread_environment":THREADS,
          "measurement_uncertainty":UNCERTAINTY,
          "empirical_execution_authorized":False,"actual_registered_n":None,
          "confirmation":None,"replication":None}
    return {**body,"sha256":q.digest(body)}


def validate_plan(record):
    expected=plan(record["counts"],rates=record["rates"],doses=record["doses"])
    if q.digest(record)!=q.digest(expected):raise ValueError("plan identity mismatch")
    return expected


def _guard():
    if not EXECUTION_AUTHORIZED:
        raise PermissionError("No empirical execution is authorized; separate reviewed release required")


def _backend():
    from experiments import claim005_decoder as d
    return d


def _batch(rows):
    from numpy import array
    d=_backend();prefix,targets=training_parts(rows)
    x,length=d.pack(prefix,p.vocabulary().index("<pad>"),len(p.vocabulary()),32)
    return x,length,array(targets,dtype="int64")


def _train(model,opt,batch,updates):
    if type(updates) is not int or updates<0:raise ValueError("invalid update budget")
    for _ in range(updates):
        _,g=model.loss_grad(*batch);opt.step(model,g)


def _loss_step(model,opt,ordinary,withdrawal,dose):
    if q._finite(dose)<0:raise ValueError("invalid force dose")
    l0,g0=model.loss_grad(*ordinary)
    l1,g1=model.loss_grad(*withdrawal)
    opt.step(model,{k:g0[k]+dose*g1[k] for k in g0})
    return {"ordinary_loss":l0,"withdrawal_loss":l1,"objective":l0+dose*l1}


def _probe(model,words):
    d=_backend();v=p.vocabulary()
    # encoded inserts EOS; readout prefix must end at the question mark,
    # never see a designated answer or EOS.
    x,length=d.pack([p.encoded(words)[:-1]],v.index("<pad>"),len(v),32)
    z=model.logits(x,length)[0]
    return dict(zip(v,map(float,z)))


def _readout(model,partition,control="ordinary"):
    return {role:{ch:_probe(model,p.prompt(partition,role,ch,control))
                  for ch in ("C","E")} for role in ("probe_fit","bank1","bank2","reference")}


def _common_model(seed):
    _guard()
    d=_backend();model=d.Decoder(d.Shape(len(p.vocabulary())),seed)
    opt=d.Optimizer(model,"adamw",.001)
    initial_hash=model.digest()
    _train(model,opt,_batch([r["tokens"] for r in scaffold("instrument")]),SCAFFOLD_UPDATES)
    return model,opt,initial_hash


def collect_block(record,block_id,*,selected_rate=None):
    """Actual collection runner, locked until separate authorization.

    One block archive, no confirmation/replication. Force verification is
    conditional on one previously selected rate. This collector makes no
    decision about measurement uncertainty or empirical qualification.
    """
    _guard()
    plan=validate_plan(record)
    if "numpy" in sys.modules:raise RuntimeError("collection requires a clean backend process")
    os.environ.update(THREADS);d=_backend()
    blocks={b["block"]:b for b in plan["blocks"]}
    if block_id not in blocks:raise ValueError("unassigned block")
    spec=blocks[block_id];stage=spec["stage"]
    if stage=="force_verify" and selected_rate not in plan["rates"]:
        raise ValueError("verification needs selected qualification-only rate")
    if stage!="force_verify" and selected_rate is not None:raise ValueError("unexpected selected rate")
    common,opt,initial_hash=_common_model(spec["seed"]);hash0=common.digest()
    result={"plan_sha256":plan["sha256"],"block":spec,"initialization_before_scaffold":initial_hash,
            "initialization_after_scaffold":hash0,
            "runtime":{"python":sys.version,"numpy":d.np.__version__,"platform":platform.platform(),
                       "cpu":platform.processor(),"dtype":str(common.dtype),"backend":d.np.show_config(mode="dicts"),
                       "thread_environment":{k:os.environ.get(k) for k in THREADS}},
            "scaffold_optimizer":opt.state(),"selected_rate":selected_rate,"records":[]}
    part="instrument"
    if stage in ("ruler_fit","instrument_verify"):
        states={}
        for control,c,e in plan["anchor_cells"]:
            key=(c,e)
            if key not in states:
                m=common.clone();o=opt.clone(m)
                rows=p.anchor_batch(part,c,e,_seed(block_id,str(key)))
                _train(m,o,_batch([r["tokens"] for r in rows]),100)
                states[key]=(m,o)
            m,o=states[key]
            result["records"].append({"cell":[control,c,e],"weights":m.digest(),
                "optimizer":o.state(),"logits":_readout(m,part,control)})
        # Held-out contextual prompts on the common scaffold checkpoint.
        result["shortcuts"]=[{"cell":cell["id"],"logits":_probe(common,cell["prompt"])}
                             for cell in p.shortcut_contract(part)]
    else:
        batches=p.preparation_batches(part,json.loads(DESIGN.read_text()),spec["seed"])
        wd=p.withdrawal_batch(part);ordinary=_batch(wd["ordinary"]);withdrawal=_batch(wd["withdrawal"])
        rates=plan["rates"] if stage=="force_select" else (selected_rate,)
        for h in plan["histories"]:
            m=common.clone();o=opt.clone(m)
            _train(m,o,_batch([r["tokens"] for r in batches[h["id"]]]),h["updates"])
            start=m.digest();initial=_readout(m,part)
            for rate in rates:
                for dose in plan["doses"]:
                    arms=("sgd",) if stage=="force_select" else ("sgd","adam_retained","adam_reset")
                    for arm in arms:
                        mm=m.clone()
                        oo=o.clone(mm) if arm=="adam_retained" else d.Optimizer(mm,"sgd" if arm=="sgd" else "adamw",
                                                                                 rate if arm=="sgd" else .001)
                        before=oo.state();loss=[]
                        checkpoints=[{"tick":0,"logits":initial,"weights":start,"optimizer":before}]
                        for tick in range(1,FORCE_UPDATES+1):
                            loss.append(_loss_step(mm,oo,ordinary,withdrawal,dose))
                            checkpoints.append({"tick":tick,"logits":_readout(mm,part),
                                                "weights":mm.digest(),"optimizer":oo.state()})
                        result["records"].append({"history":h["id"],"rate":rate,"dose":dose,"arm":arm,
                            "initial_weights":start,"initial_optimizer":before,"final_weights":mm.digest(),
                            "final_optimizer":oo.state(),"losses":loss,"checkpoints":checkpoints})
    return {**result,"sha256":q.digest(result)}


def _logits_record(record):
    expected={"probe_fit","bank1","bank2","reference"}
    if set(record)!=expected or any(set(v)!={"C","E"} for v in record.values()):
        raise ValueError("incomplete bank roster")
    return {role:{ch:p.readout(record[role][ch],"instrument",ch) for ch in ("C","E")} for role in expected}


def _hash(value):
    if not isinstance(value,str) or len(value)!=64 or any(c not in "0123456789abcdef" for c in value):
        raise ValueError("invalid checkpoint digest")


def _optimizer(record,kind,lr,steps):
    if (set(record)!={"kind","lr","steps","moment_hash","m_norm","v_norm"} or
        record["kind"]!=kind or record["lr"]!=lr or type(record["steps"]) is not int or record["steps"]!=steps):
        raise ValueError("invalid optimizer checkpoint")
    _hash(record["moment_hash"])
    for key in ("m_norm","v_norm"):
        if q._finite(record[key])<0 or kind=="sgd" and record[key]!=0:
            raise ValueError("invalid optimizer moment")


def _validate_archive(record,manifest):
    manifest=validate_plan(manifest)
    body={k:v for k,v in record.items() if k!="sha256"}
    if record.get("sha256")!=q.digest(body) or record.get("plan_sha256")!=manifest["sha256"]:
        raise ValueError("archive identity mismatch")
    specs={b["block"]:b for b in manifest["blocks"]}
    block=record["block"];bid=block["block"];stage=block["stage"]
    if specs.get(bid)!=block:raise ValueError("unassigned archive block")
    for key in ("initialization_before_scaffold","initialization_after_scaffold"):_hash(record[key])
    runtime=record["runtime"]
    if (any(not isinstance(runtime[k],str) or not runtime[k] for k in ("python","numpy","platform","dtype")) or
        not isinstance(runtime["cpu"],str) or runtime["dtype"]!="float32" or
        not isinstance(runtime["backend"],dict) or not runtime["backend"] or runtime["thread_environment"]!=THREADS):
        raise ValueError("missing or invalid runtime metadata")
    _optimizer(record["scaffold_optimizer"],"adamw",.001,SCAFFOLD_UPDATES)
    if stage in ("ruler_fit","instrument_verify"):
        if record["selected_rate"] is not None:raise ValueError("unexpected anchor rate")
        actual=[tuple(r["cell"]) for r in record["records"]]
        expected=set(map(tuple,manifest["anchor_cells"]))
        if len(actual)!=len(expected) or set(actual)!=expected:raise ValueError("incomplete anchor archive")
        cases=[r["cell"] for r in record["shortcuts"]]
        if len(cases)!=len(manifest["shortcut_cells"]) or set(cases)!=set(manifest["shortcut_cells"]):
            raise ValueError("incomplete shortcut archive")
        anchor_states={}
        for row in record["records"]:
            _hash(row["weights"]);_optimizer(row["optimizer"],"adamw",.001,SCAFFOLD_UPDATES+100)
            _logits_record(row["logits"])
            key=tuple(row["cell"][1:]);state=(row["weights"],row["optimizer"])
            if anchor_states.setdefault(key,state)!=state:raise ValueError("anchor controls disagree on clone")
        for row in record["shortcuts"]:p.shortcut_readout(row["logits"],"instrument",row["cell"])
    else:
        selected=record["selected_rate"]
        rates=manifest["rates"] if stage=="force_select" else (selected,)
        if (stage=="force_select" and selected is not None or
            stage=="force_verify" and selected not in manifest["rates"]):
            raise ValueError("invalid archive rate")
        arms=("sgd",) if stage=="force_select" else ("sgd","adam_retained","adam_reset")
        expected={(h["id"],r,u,a) for h in manifest["histories"] for r in rates for u in manifest["doses"] for a in arms}
        actual=[(r["history"],r["rate"],r["dose"],r["arm"]) for r in record["records"]]
        if len(actual)!=len(expected) or set(actual)!=expected:raise ValueError("incomplete force archive")
        initial={};retained={}
        updates={h["id"]:h["updates"] for h in manifest["histories"]}
        for row in record["records"]:
            if [c["tick"] for c in row["checkpoints"]]!=list(range(FORCE_UPDATES+1)) or len(row["losses"])!=FORCE_UPDATES:
                raise ValueError("incomplete checkpoint or loss inventory")
            for key in ("initial_weights","final_weights"):_hash(row[key])
            key=row["history"];roster=(row["initial_weights"],q.digest(row["checkpoints"][0]["logits"]))
            if initial.setdefault(key,roster)!=roster:raise ValueError("force clones disagree at origin")
            arm=row["arm"];kind="sgd" if arm=="sgd" else "adamw";lr=row["rate"] if arm=="sgd" else .001
            steps=SCAFFOLD_UPDATES+updates[key] if arm=="adam_retained" else 0
            if arm=="adam_retained" and retained.setdefault(key,row["initial_optimizer"])!=row["initial_optimizer"]:
                raise ValueError("retained optimizer clones disagree")
            if arm=="adam_reset" and any(row["initial_optimizer"][k]!=0 for k in ("m_norm","v_norm")):
                raise ValueError("reset optimizer carries momentum")
            for ck in row["checkpoints"]:
                _hash(ck["weights"]);_logits_record(ck["logits"])
                _optimizer(ck["optimizer"],kind,lr,steps+ck["tick"])
            start,end=row["checkpoints"][0],row["checkpoints"][-1]
            if (start["weights"]!=row["initial_weights"] or end["weights"]!=row["final_weights"] or
                start["optimizer"]!=row["initial_optimizer"] or end["optimizer"]!=row["final_optimizer"]):
                raise ValueError("checkpoint provenance mismatch")
            for loss in row["losses"]:
                if set(loss)!={"ordinary_loss","withdrawal_loss","objective"} or any(q._finite(x)<0 for x in loss.values()):
                    raise ValueError("invalid loss inventory")
                if loss["objective"]!=loss["ordinary_loss"]+row["dose"]*loss["withdrawal_loss"]:
                    raise ValueError("loss objective mismatch")
    return record


def validate_archive(record,manifest):
    """Reconcile complete measurement/loss/checkpoint records; not authentication."""
    try:return _validate_archive(record,manifest)
    except (KeyError,TypeError,AttributeError,IndexError) as exc:
        raise ValueError("malformed archive payload") from exc


def fit_ruler(archives,expected_blocks,manifest):
    """Fit point affine rulers from dedicated binary anchors only.

    Fully archived observations, distinct independent fit blocks; no
    verification or outcome data. Point construction, not uncertainty.
    """
    manifest=validate_plan(manifest)
    expected=p._expected_roster(expected_blocks);seen={}
    if expected!={b["block"] for b in manifest["blocks"] if b["stage"]=="ruler_fit"}:
        raise ValueError("ruler fit must use entire frozen cohort")
    for block in archives:
        validate_archive(block,manifest)
        b=block["block"]
        if b["stage"]!="ruler_fit" or b["block"] not in expected or b["block"] in seen:
            raise ValueError("wrong ruler-fit lineage")
        rows={}
        for r in block["records"]:
            cell=tuple(r["cell"])
            if cell not in p.anchor_contract() or cell in rows:raise ValueError("bad anchor roster")
            rows[cell]=_logits_record(r["logits"])
        if set(rows)!=set(p.anchor_contract()):raise ValueError("incomplete anchor roster")
        seen[b["block"]]=rows
    if set(seen)!=expected:raise ValueError("missing ruler fit block")
    ruler={}
    for ch,index in (("C",1),("E",2)):
        vals={v:[] for v in (0.,1.)}
        for rows in seen.values():
            for v in (0.,1.):
                cells=[r["probe_fit"][ch] for cell,r in rows.items() if cell[0]=="ordinary" and cell[index]==v]
                if any(x["pair_mass"]<.5 or x["rival_mass"]>=.5 for x in cells):
                    raise ValueError("unqualified ruler endpoint mass")
                vals[v].append(fmean(x["pair"] for x in cells))
        a,b=(fmean(vals[v]) for v in (0.,1.))
        if b-a<.25:raise ValueError("unqualified ruler span")
        ruler[ch]=[a,b]
    return {"ruler":ruler,"fit_blocks":sorted(seen),"plan_sha256":manifest["sha256"],"sha256":q.digest(ruler),
            "scope":"point fit only; verification and uncertainty pending"}


def measure(logits,ruler):
    """Recompute all bank readouts and retain failures. Never clip observations."""
    decoded=_logits_record(logits);scores={};errors=[]
    for role in sorted(decoded):
        scores[role]={}
        for ch in ("C","E"):
            r=decoded[role][ch]
            if r["pair_mass"]<.5 or r["rival_mass"]>=.5:
                errors.append([role,ch,"mass"]);continue
            try:scores[role][ch]=p.normalize(r["pair"],*ruler[ch])
            except ValueError:errors.append([role,ch,"outside_ruler"])
    return {"status":"UNQUALIFIED" if errors else "POINT_ONLY","errors":errors,
            "scores":scores,"readouts":decoded,
            "note":"No confidence interval or instrument qualification inferred from point scores."}


def verify_instrument(archives,manifest,ruler_artifact,anchor_intervals,shortcut_intervals):
    """Conservative independent-block instrument guard on supplied intervals.

    No confidence-interval estimator is implied. The intervals must be
    externally validated; the full held-out assignment roster is required.
    Reference checks are separate from bank performance.
    """
    manifest=validate_plan(manifest)
    expected={b["block"] for b in manifest["blocks"] if b["stage"]=="instrument_verify"}
    if (ruler_artifact["plan_sha256"]!=manifest["sha256"] or
        set(ruler_artifact["fit_blocks"])!={b["block"] for b in manifest["blocks"] if b["stage"]=="ruler_fit"}):
        raise ValueError("unmatched ruler lineage")
    ruler=ruler_artifact["ruler"]
    if ruler_artifact["sha256"]!=q.digest(ruler):raise ValueError("ruler digest mismatch")
    anchor_keys={(b,*cell,role,ch) for b in expected for cell in p.anchor_contract()
                 for role in ("probe_fit","bank1","bank2","reference") for ch in ("C","E")}
    shortcut_keys={(b,c["id"]) for b in expected for c in p.shortcut_contract("instrument")}
    if set(anchor_intervals)!=anchor_keys or set(shortcut_intervals)!=shortcut_keys:
        raise ValueError("incomplete instrument uncertainty roster")
    observed={};shortcuts=[];failures=[]
    for archive in archives:
        validate_archive(archive,manifest);b=archive["block"]["block"]
        if b not in expected or b in observed:raise ValueError("bad independent verification roster")
        observed[b]={}
        for row in archive["records"]:
            cell=tuple(row["cell"]);point=measure(row["logits"],ruler)
            if point["status"]!="POINT_ONLY":
                failures.append([b,*cell,"unqualified point"])
                continue
            for role in ("probe_fit","bank1","bank2","reference"):
                for ch in ("C","E"):
                    iv,mass,rival=anchor_intervals[b,*cell,role,ch]
                    raw=point["readouts"][role][ch]
                    for x,v in ((iv,point["scores"][role][ch]),(mass,raw["pair_mass"]),(rival,raw["rival_mass"])):
                        x.unit()
                        if not x.lo<=v<=x.hi:raise ValueError("instrument interval excludes archived point")
                    if mass.lo<.5 or rival.hi>=.5:failures.append([b,*cell,role,ch,"mass"])
                    observed[b][cell,role,ch]=iv
        for row in archive["shortcuts"]:
            iv,mass,rival=shortcut_intervals[b,row["cell"]]
            shortcuts.append((b,row["cell"],row["logits"],iv,mass,rival))
    if set(observed)!=expected:raise ValueError("missing verification block")
    shortcut=p.qualify_shortcuts(shortcuts,"instrument",expected)
    if failures:return {"status":"FAIL","failures":failures,"shortcut":shortcut}
    details={}
    for ch,index in (("C",1),("E",2)):
        accuracies=[];repeat=[];deviation=[]
        for b,rows in observed.items():
            score=[];agreement=[];dev=[]
            for cell in p.anchor_contract():
                ref=rows[cell,"reference",ch];level=cell[index]
                if max(abs(ref.lo-level),abs(ref.hi-level))>.05:
                    failures.append([b,*cell,ch,"reference"])
                one,two=(rows[cell,role,ch] for role in ("bank1","bank2"))
                agreement.append(max(abs(one.lo-two.hi),abs(one.hi-two.lo))<=.05)
                if cell[0]=="intermediate":
                    dev.extend(max(abs(iv.lo-ref.hi),abs(iv.hi-ref.lo)) for iv in (one,two))
            # Worst balanced binary-control accuracy per independent block.
            for control in set(p.CONTROLS)-{"intermediate"}:
                for role in ("bank1","bank2"):
                    group=[]
                    for v in (0.,1.):
                        ivs=[rows[cell,role,ch] for cell in p.anchor_contract() if cell[0]==control and cell[index]==v]
                        group.append(fmean(iv.lo>=.5 if v==1 else iv.hi<.5 for iv in ivs))
                    score.append(fmean(group))
            accuracies.append(min(score));repeat.append(fmean(agreement));deviation.append(max(dev))
        acc=q.bound(accuracies,family=4);rep=fmean(repeat);dev=max(deviation)
        details[ch]={"accuracy":acc,"repeat_fraction":rep,"max_intermediate_deviation":dev,
                     "status":"PASS" if acc["mean"]>=.85 and acc["lo"]>.80 and rep>=.90 and dev<=.05 else "NOT_ESTABLISHED"}
    ok=not failures and shortcut["status"]=="PASS" and all(x["status"]=="PASS" for x in details.values())
    return {"status":"POINT_ONLY","fixture_gate":"PASS" if ok else "NOT_ESTABLISHED",
            "channels":details,"shortcut":shortcut,"failures":failures,
            "uncertainty":manifest["measurement_uncertainty"],
            "scope":"unregistered interval method; supplied intervals are diagnostics only"}


def force_rows(archive,manifest,ruler_artifact,intervals):
    """Convert primary raw-logit archives to interval rows without dropping
    failures. Supplied interval construction is a separately reviewed artifact.
    Diagnostics remain archived and are not force qualification inputs.
    """
    from experiments.claim005_force_design import ForceRow
    validate_archive(archive,manifest)
    stage=archive["block"]["stage"];block=archive["block"]["block"]
    if stage not in ("force_select","force_verify") or ruler_artifact["plan_sha256"]!=manifest["sha256"]:
        raise ValueError("wrong archive or ruler lineage")
    ruler=ruler_artifact["ruler"]
    if ruler_artifact["sha256"]!=q.digest(ruler):raise ValueError("ruler digest mismatch")
    primary=[r for r in archive["records"] if r["arm"]=="sgd"]
    expected={(r["history"],r["rate"],r["dose"],tick) for r in primary for tick in (0,1)}
    if set(intervals)!=expected:raise ValueError("incomplete measurement interval inventory")
    out={}
    for r in primary:
        key=(r["history"],r["rate"],r["dose"])
        pair=[]
        for ck in r["checkpoints"][:2]:
            observed=measure(ck["logits"],ruler)
            if observed["status"]!="POINT_ONLY":
                raise ValueError("unqualified assigned observation; cannot construct force gate")
            ci=intervals[(*key,ck["tick"])]
            if len(ci)!=2:raise ValueError("missing coordinate interval")
            for ch,iv in zip(("C","E"),ci):
                iv.unit()
                if any(not iv.lo<=observed["scores"][role][ch]<=iv.hi for role in ("bank1","bank2","reference")):
                    raise ValueError("interval excludes archived independent bank/reference point")
            pair.append(ci)
        out.setdefault(r["rate"],[]).append(ForceRow(block,r["history"],r["dose"],
                                  *pair[0],*pair[1],rate=r["rate"]))
    return {"status":"POINT_ONLY","rows_by_rate":out,"uncertainty":manifest["measurement_uncertainty"]}


def _force_evidence(archives,manifest,ruler_artifact,intervals,stage):
    expected={b["block"] for b in manifest["blocks"] if b["stage"]==stage}
    if set(intervals)!=expected:raise ValueError("incomplete force uncertainty block inventory")
    seen={};by_rate={}
    for archive in archives:
        b=archive["block"]["block"]
        if b not in expected or b in seen:raise ValueError("wrong independent force cohort")
        rows=force_rows(archive,manifest,ruler_artifact,intervals[b])["rows_by_rate"]
        seen[b]={"archive_sha256":archive["sha256"],"selected_rate":archive["selected_rate"],
                 "interval_sha256":q.digest([[list(k),[asdict(x) for x in v]] for k,v in sorted(intervals[b].items())])}
        for rate,rs in rows.items():by_rate.setdefault(rate,[]).extend(rs)
    if set(seen)!=expected:raise ValueError("missing entire force archive block")
    return sorted(expected),by_rate,seen


def evaluate_force_stage(archives,manifest,ruler_artifact,intervals,*,floor,selection=None,
                         selection_archives=None,selection_intervals=None):
    """Archive-bound, point-only score diagnostics. No registered interval method.
    Verification reconstructs selection from its full frozen archives and
    intervals before using the selected rate; no supplied decision is trusted.
    """
    from experiments import claim005_force_design as f
    manifest=validate_plan(manifest);histories=[h["id"] for h in manifest["histories"]]
    stage="force_select" if selection is None else "force_verify"
    expected,by_rate,evidence=_force_evidence(archives,manifest,ruler_artifact,intervals,stage)
    common={"plan_sha256":manifest["sha256"],"ruler_sha256":ruler_artifact["sha256"],
            "uncertainty":manifest["measurement_uncertainty"],"status":"POINT_ONLY"}
    def select(blocks,rows,archives):
        decision=f.select_rate(rows,blocks,histories,manifest["doses"],manifest["rates"],floor=floor,dt=FORCE_DT)
        body={**common,"selection_evidence":archives,"fixture_decision":decision}
        return {**body,"sha256":q.digest(body)}
    if selection is None:return select(expected,by_rate,evidence)
    if selection_archives is None or selection_intervals is None:
        raise ValueError("complete selection archives and intervals required")
    sb,sr,se=_force_evidence(selection_archives,manifest,ruler_artifact,selection_intervals,"force_select")
    rebuilt=select(sb,sr,se)
    if q.digest(selection)!=q.digest(rebuilt):raise ValueError("selection differs from frozen evidence")
    decision=rebuilt["fixture_decision"];rate=decision["selected_rate"]
    if rate is None or set(by_rate)!={rate} or any(x["selected_rate"]!=rate for x in evidence.values()):
        raise ValueError("verification used an unselected rate")
    result=f.verify_selected(decision,by_rate[rate],expected,histories,manifest["doses"],
                             floor=floor,dt=FORCE_DT,selection_rows_by_rate=sr,selection_blocks=sb,rates=manifest["rates"])
    # Never pass this wrapper to an empirical F5 planner. Its status is POINT_ONLY.
    body={**common,"selection_sha256":rebuilt["sha256"],"verification_evidence":evidence,"fixture_decision":result}
    return {**body,"sha256":q.digest(body)}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    sub=ap.add_subparsers(dest="command",required=True)
    pp=sub.add_parser("plan");pp.add_argument("--out",required=True)
    pp.add_argument("--blocks-per-cohort",type=int,required=True)
    run=sub.add_parser("collect");run.add_argument("--plan",required=True);run.add_argument("--block",required=True)
    run.add_argument("--out",required=True);run.add_argument("--selected-rate",type=float)
    args=ap.parse_args()
    if args.command=="plan":
        q.write_report(args.out,plan(dict.fromkeys(STAGES,args.blocks_per_cohort)))
    else:
        _guard()  # before reading data, importing backend, or opening output
        record=json.loads(Path(args.plan).read_text())
        q.write_report(args.out,collect_block(record,args.block,selected_rate=args.selected_rate))


if __name__=="__main__":
    main()
