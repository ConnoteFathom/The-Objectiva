"""Step 6.7q: prospective anchor-only revision of the 6.7p diagnostic; locked.

The version-1 runner is retained unchanged for historical inspection.
Only the anchor horizon, plan/attempt identity and authorization binding
change; scoring and the numerical backend are unchanged.

Planning and archive inspection are non-training operations. The only
model-trajectory entry point checks authorization before any initialization,
filesystem writes, or step calls. No population inference or claim promotion.
"""
from dataclasses import asdict
from fractions import Fraction as Q
from pathlib import Path, PurePosixPath, PureWindowsPath
import argparse
import base64
import hashlib
import json
import math
import os
import platform
import shutil
import struct
import sys
import time

from experiments import claim005_bounded_backend as b
from experiments import claim005_contextual_candidate as c
from experiments import claim005_bounded_architecture as arch
from experiments import claim005_measurement as m
from experiments import claim005_reference_policy as r
from experiments import claim005_joint_feasibility as j
from experiments import claim005_feasibility as s
from experiments import claim005_force_design as f
from experiments import claim005_pilot as p
from experiments import claim005_qualification as q
from experiments import claim005_trainer as t

from experiments import claim005_scaffold_schedule as schedule
from experiments import claim005_nominal_authorization_v2 as authorization

SCAFFOLD_STEPS = schedule.REPLACEMENT_STEPS
ANCHOR_STEPS = 1000
HISTORY_STEPS = 100
MAX_LINEAGE = max(SCAFFOLD_STEPS+ANCHOR_STEPS,
                  SCAFFOLD_STEPS+HISTORY_STEPS+t.FORCE_UPDATES)
ATTEMPT_ID = "claim005-preflight-attempt-002"
PRIOR_PLAN = "61cc1548291d76d6dd2723cda52011faebf98793b5195c427bae9a3c46d59dbc"
MARGIN = Q(1,20)
FLOOR = .05
DT = t.FORCE_DT
ROLES = r.ROLES
CHANNELS = ("C","E")
K = len(c.VOCAB)
ROOT = math.isqrt(K*c.WIDTH)
ROOT += ROOT*ROOT != K*c.WIDTH
SCOPE = "ONE_FIXED_SYSTEM_NECESSARY_CONDITIONS_ONLY"
POLICY = {"direction":.80,"opposing_direction":.20,"reference_margin":.05,
          "pair_mass":.50,"rival_mass_strict_upper":.50,"accuracy":.85,
          "repeat_fraction":.90,"intermediate_deviation":.05,
          "history_relative_margin":.10,"residual_absolute_margin":.05,
          "direct_C_margin":.05,"minimum_span":.25,"force_floor":FLOOR,
          "population_confidence_gate":"NOT_APPLICABLE_NOT_PASSED"}


def canonical(x):
    return json.dumps(x,sort_keys=True,separators=(",",":"),allow_nan=False).encode()


def sha(x):
    return hashlib.sha256(canonical(x)).hexdigest()


def _jsonable(x):
    return json.loads(json.dumps(x,default=asdict,allow_nan=False))


def _anchor(cval,eval):
    return f"anchor:{cval}:{eval}"


def _force(h,lr,u):
    return f"force:{h}:{lr}:{u}"


def _bank_reads(stem,control="ordinary"):
    return [{"id":f"{stem}:{role}:{ch}","probe":f"{control}:{role}:{ch}"}
            for role in ROLES for ch in CHANNELS]


def plan():
    """Freeze exact full inventory; no weights initialized or trained."""
    frame=b.roster(c.encode)
    tasks=[]
    def task(name,phase,parent,batch,lr,u,n,checkpoints):
        tasks.append({"id":name,"phase":phase,"parent":parent,"ordinary":batch,
                      "withdrawal":"withdrawal","lr":str(Q(lr)),"dose":str(Q(u)),
                      "steps":n,"checkpoints":checkpoints})
    shortcuts=[{"id":"shortcut:"+cell["id"],"probe":"shortcut:"+cell["id"]}
               for cell in p.shortcut_contract("instrument")]
    task("scaffold","shortcut",None,"scaffold",b.PREP_LR,0,SCAFFOLD_STEPS,
         [{"tick":SCAFFOLD_STEPS,"reads":shortcuts}])
    for C,E in sorted({(C,E) for _,C,E in r.CELLS}):
        name=_anchor(C,E)
        reads=[rd for control,cc,ee in r.CELLS if (cc,ee)==(C,E)
               for rd in _bank_reads(f"{name}:{control}",control)]
        task(name,"anchor","scaffold",name,b.PREP_LR,0,ANCHOR_STEPS,
             [{"tick":ANCHOR_STEPS,"reads":reads}])
    histories=sorted(name.removeprefix("history:") for name in frame["train"] if name.startswith("history:"))
    for h in histories:
        name="history:"+h
        task(name,"force","scaffold",name,b.PREP_LR,0,HISTORY_STEPS,
             [{"tick":HISTORY_STEPS,"reads":[]}])
    for h in histories:
        for lr in t.LEARNING_RATES:
            for u in t.DOSES:
                name=_force(h,lr,u)
                task(name,"force","history:"+h,"ordinary",lr,u,t.FORCE_UPDATES,
                     [{"tick":tick,"reads":_bank_reads(f"{name}:{tick}")}
                      for tick in range(t.FORCE_UPDATES+1)])
    reads=[rd for task0 in tasks for ck in task0["checkpoints"] for rd in ck["reads"]]
    if (len({rd["id"] for rd in reads})!=len(reads) or
            set(rd["probe"] for rd in reads)!=set(frame["probes"])):
        raise AssertionError("incomplete or duplicate probe inventory")
    from experiments import claim005_refinement as refinement
    modules=(b,c,arch,m,r,j,s,f,p,q,t,refinement,schedule)
    paths=[Path(module.__file__) for module in modules]+[Path(__file__)]
    sources={x.name:hashlib.sha256(x.read_bytes()).hexdigest() for x in sorted(paths)}
    sources[t.DESIGN.name]=hashlib.sha256(t.DESIGN.read_bytes()).hexdigest()
    body={"schema":"claim005-nominal-preflight-v2","scope":SCOPE,
          "attempt_id":ATTEMPT_ID,
          "prior_attempt":{"plan_sha256":PRIOR_PLAN,"status":"NO_GO","reason":"anchor_no_go"},
          "schedule_selection":"OUTCOME_INFORMED_BY_ATTEMPT_001; FIXED_BEFORE_NEW_DATA",
          "preparation":{"scaffold_steps":SCAFFOLD_STEPS,"anchor_steps":ANCHOR_STEPS,
                         "history_steps":HISTORY_STEPS,"max_lineage":MAX_LINEAGE},
          "author_scope_approved":"2026-12-31; construction of proposal only, not execution",
          "execution_gate":"SEPARATE_REVIEWED_AUTHORIZATION_REQUIRED",
          "architecture_candidate":"contextual-capacity-v1; unadopted",
          "initialization":"all zero, exact dyadic; one system",
          "optimizer":"full-batch stateless dyadic SGD","clock":str(Q(DT)),
          "frame_sha256":arch.digest(frame),"vocabulary":list(c.VOCAB),"width":c.WIDTH,
          "histories":histories,"rates":list(t.LEARNING_RATES),"doses":list(t.DOSES),
          "policy":POLICY,"ceiling":b.CEILING,"sources":sources,"tasks":tasks,
          "counts":{"tasks":len(tasks),"steps":sum(x["steps"] for x in tasks),
                    "readouts":len(reads),"logit_scalars":len(reads)*K},
          "stop_rule":"shortcut no-go stops anchors and force; anchor no-go stops force; "
                      "otherwise all rate/dose branches; resource or integrity abort is no-go"}
    if any(not 0<Q(x["lr"])*(1+Q(x["dose"]))<=2 for x in tasks):
        raise AssertionError("nonexpansive error schedule required")
    if body["counts"]!={"tasks":235,"steps":86800,"readouts":14080,"logit_scalars":1013760}:
        raise AssertionError("unexpected plan inventory")
    return {**body,"sha256":sha(body)}


def plan_summary():
    z=plan()
    return {k:z[k] for k in ("schema","scope","attempt_id","prior_attempt","schedule_selection","preparation",
            "execution_gate","frame_sha256",
            "width","counts","policy","ceiling","stop_rule","sha256")}


def _read_roster(manifest):
    return {rd["id"]:rd["probe"] for task0 in manifest["tasks"]
            for ck in task0["checkpoints"] for rd in ck["reads"]}


def _head_data(w):
    w=b._w(w)
    if len(w)!=K or len(w[0])!=c.WIDTH:raise ValueError("wrong complete head")
    return struct.pack(f">{K*c.WIDTH}q",*(x for row in w for x in row))


def _head_from_data(data):
    raw=base64.b64decode(data,validate=True)
    if len(raw)!=K*c.WIDTH*8:raise ValueError("wrong checkpoint width")
    z=struct.unpack(f">{K*c.WIDTH}q",raw)
    return tuple(tuple(z[i:i+c.WIDTH]) for i in range(0,len(z),c.WIDTH))


def _digest_head(w):
    return hashlib.sha256(_head_data(w)).hexdigest()


def _zero():
    return ((0,)*c.WIDTH,)*K


def _terms(z):
    high=max(z.values())
    return {k:m.exp_negative(high-v) for k,v in z.items()}


def _group(terms,group,e):
    group=set(group)
    if not group<=set(terms):raise ValueError("bad mass group")
    if not group:return q.Interval(0.,0.)
    if group==set(terms):return q.Interval(1.,1.)
    # All selected logits can fall by e while all others rise by e,
    # or conversely. The same conservative exp(-2e) lower bound
    # encloses both corners; maximum represented logit ensures nonzero sum.
    decay=m.exp_negative(2*e)[0]
    if decay<=0:raise ValueError("numerical enclosure too wide")
    a=sum(terms[k][0] for k in group); B=sum(terms[k][1] for k in group)
    C=sum(v[0] for k,v in terms.items() if k not in group)
    d=sum(v[1] for k,v in terms.items() if k not in group)
    return s._out(a*decay/(a*decay+d),B/(B+C*decay))


def readout(z,updates,probe):
    """Full-vocab readouts enclosing the exact-real same-start path.

    Every permitted update is nonexpansive. After N updates the
    Frobenius error is at most ROOT*N*STEP_ERROR. Use 2e for each
    logit (augmented feature norm <= sqrt(2) < 2).
    """
    if type(updates) is not int or not 0<=updates<=MAX_LINEAGE:
        raise ValueError("invalid update count")
    z=tuple(z)
    b.pack_logits(z,K)
    if probe.startswith("shortcut:"):
        row=next((x for x in p.shortcut_contract("instrument") if "shortcut:"+x["id"]==probe),None)
        if row is None:raise ValueError("unknown shortcut")
        ch=row["channel"];a,neg=row["positive_response"],row["negative_response"]
        rivals=p.response_slots("instrument",ch)[2]
    else:
        ctl,role,ch=probe.split(":")
        if ctl not in p.CONTROLS or role not in ROLES or ch not in CHANNELS:
            raise ValueError("unknown probe")
        a,neg,rivals=p.response_slots("instrument",ch)
    e=2*ROOT*updates*b.STEP_ERROR
    points={k:Q(v,b.LOGIT_SCALE) for k,v in zip(c.VOCAB,z)}
    terms=_terms(points)
    return {"pair":_group(_terms({a:points[a],neg:points[neg]}),(a,),e),
            "pair_mass":_group(terms,(a,neg),e),"rival_mass":_group(terms,rivals,e)}


def _shortcut(values):
    expected={"shortcut:"+x["id"]:x for x in p.shortcut_contract("instrument")}
    if not set(expected)<=set(values):return {"status":"INCOMPLETE"}
    failures=[]
    for id,row in sorted(expected.items()):
        a=values[id];baseline=values[id.rsplit(":",1)[0]+":correct"]
        direction=Q(a["pair"].lo)>=Q(4,5) if row["expected_positive"] else Q(a["pair"].hi)<=Q(1,5)
        if not (direction and m.qualified_mass(a) and r.max_abs(r.difference(a["pair"],baseline["pair"]))<=MARGIN):
            failures.append(id)
    return {"status":"NO_GO" if failures else "NECESSARY_PASS","failures":failures}


def _anchors(values):
    data={}
    for cell in r.CELLS:
        ctl,C,E=cell
        for role in ROLES:
            for ch in CHANNELS:
                id=f"{_anchor(C,E)}:{ctl}:{role}:{ch}"
                if id not in values:return {"status":"INCOMPLETE"},None
                data[cell,role,ch]=values[id]
    failures=[];boxes={};scores={}
    for ch,idx in r.CHANNELS:
        ivs=[]
        for level in (0.,1.):
            fit=[data[cell,"probe_fit",ch] for cell in r.CELLS if cell[0]=="ordinary" and cell[idx]==level]
            if not all(map(m.qualified_mass,fit)):failures.append([ch,level,"fit_mass"])
            ivs.append(m.mean_box(x["pair"] for x in fit))
        try:boxes[ch]=s.AffineBox(*ivs)
        except ValueError:failures.append([ch,"minimum_span"])
    for (cell,role,ch),raw in data.items():
        if not m.qualified_mass(raw):failures.append([*cell,role,ch,"mass"])
    if set(boxes)!=set(CHANNELS):
        return {"status":"NO_GO","failures":failures,"ruler":None},None
    for (cell,role,ch),raw in data.items():
        score=r.signed_score(raw["pair"],boxes[ch]);scores[cell,role,ch]=score
        if role=="reference":
            target=cell[1 if ch=="C" else 2]
            if r.max_abs(r.difference(score,q.Interval(target,target)))>MARGIN:
                failures.append([*cell,role,ch,"reference_accuracy"])
    summary={}
    for ch,idx in r.CHANNELS:
        repeat=[];dev=[];accuracy=[]
        for cell in r.CELLS:
            a,b1,ref=(data[cell,role,ch]["pair"] for role in ("bank1","bank2","reference"))
            repeat.append(r.max_abs(j.shared_difference(a,b1,boxes[ch]))<=MARGIN)
            if cell[0]=="intermediate":
                dev.extend(r.max_abs(j.shared_difference(x,ref,boxes[ch])) for x in (a,b1))
        for control in sorted(set(p.CONTROLS)-{"intermediate"}):
            for role in ("bank1","bank2"):
                rates=[]
                for level in (0.,1.):
                    group=[scores[cell,role,ch] for cell in r.CELLS if cell[0]==control and cell[idx]==level]
                    rates.append(Q(sum(iv.lo>=.5 if level else iv.hi<.5 for iv in group),len(group)))
                accuracy.append(sum(rates)/2)
        minimum=min(accuracy);agreement=Q(sum(repeat),len(repeat));deviation=max(dev)
        ok=minimum>=Q(17,20) and agreement>=Q(9,10) and deviation<=MARGIN
        if not ok:failures.append([ch,"bank_threshold"])
        summary[ch]={"min_balanced_accuracy":str(minimum),"repeat_fraction":str(agreement),
                     "max_intermediate_deviation":str(deviation),"passed":ok}
    return {"status":"NO_GO" if failures else "NECESSARY_PASS","failures":failures,
            "ruler":{ch:asdict(box) for ch,box in boxes.items()},"channels":summary,
            "population_confidence_gate":"NOT_APPLICABLE_NOT_PASSED"},boxes


def _measurement(values,stem,boxes):
    out={};failures=[]
    for role in ROLES:
        for ch in CHANNELS:
            v=values.get(f"{stem}:{role}:{ch}")
            if v is None:return None
            out[role,ch]=v["pair"]
            if not m.qualified_mass(v):failures.append([role,ch,"mass"])
            try:boxes[ch].validate_readout(v["pair"],FLOOR if ch=="E" else 0.)
            except ValueError:failures.append([role,ch,"domain_or_floor"])
    hull={}
    for ch in CHANNELS:
        ivs=[out[role,ch] for role in ("bank1","bank2","reference")]
        hull[ch]={"raw":q.Interval(min(v.lo for v in ivs),max(v.hi for v in ivs))}
    return {"status":"INCONCLUSIVE" if failures else "POINT_ONLY","failures":failures,"hull":hull}


def _equivalence(summary):
    if summary.get("status")!="POINT_ONLY":return False
    k=summary["pool"];margin=Q(1,10)*max(Q(0),Q(k.lo))
    return (k.lo>0 and all(row["unit"].lo>0 for row in summary["histories"]) and
            all(r.max_abs(row["difference"])<=margin for row in summary["pairwise"]) and
            all(r.max_abs(row["residual"])<=min(MARGIN,margin*Q(row["dose"]))
                and Q(row["direct_C"].hi)<=MARGIN for row in summary["cells"]))


def _force_score(values,manifest,boxes,check=lambda:None):
    if boxes is None:return {"status":"INCOMPLETE"}
    rows=[];passed=False;missing=False
    for lr in manifest["rates"]:
        complete={}
        for h in manifest["histories"]:
            for u in manifest["doses"]:
                for tick in range(t.FORCE_UPDATES+1):
                    check()
                    complete[h,u,tick]=_measurement(values,f"{_force(h,lr,u)}:{tick}",boxes)
        if any(v is None for v in complete.values()):
            missing=True
            rows.append({"rate":lr,"status":"INCOMPLETE"})
            continue
        for ds in f._prefixes(manifest["doses"]):
            check()
            primary={key:v for key,v in complete.items() if key[1] in ds and key[2] in (0,1)}
            score=m.paired_contrasts(primary,manifest["histories"],ds,boxes,floor=FLOOR,dt=DT)
            bad=[{"key":list(key),"failures":v["failures"]} for key,v in complete.items()
                 if key[1] in ds and v["failures"]]
            equiv=_equivalence(score)
            okay=equiv and not bad
            rows.append({"rate":lr,"prefix":list(ds),"first_update_necessary_pass":equiv,
                         "all_ticks_domain_mass_pass":not bad,"failed_ticks":bad,
                         "paired_summary":score,"eligible_for_further_design":okay})
            passed|=okay
    return {"status":"INCOMPLETE" if missing else "NECESSARY_PASS" if passed else "NO_GO",
            "all_rate_prefix_results":rows,"statistical_force_gate":"NOT_APPLICABLE_NOT_PASSED"}


def summarize(values,manifest,reason,check=lambda:None):
    all_ids=set(_read_roster(manifest))
    if not set(values)<=all_ids:raise ValueError("unexpected measurement")
    short=_shortcut(values);check()
    anchor,boxes=_anchors(values);check()
    force=_force_score(values,manifest,boxes,check) if short["status"]==anchor["status"]=="NECESSARY_PASS" else {"status":"NOT_ATTEMPTED"}
    missing=sorted(all_ids-set(values))
    if reason=="completed" and not missing and short["status"]==anchor["status"]==force["status"]=="NECESSARY_PASS":
        status="NECESSARY_CONDITIONS_ONLY_PASS"
    elif reason=="shortcut_no_go" and short["status"]=="NO_GO" or reason=="anchor_no_go" and short["status"]=="NECESSARY_PASS" and anchor["status"]=="NO_GO" or reason=="completed" and not missing:
        status="NO_GO"
    else:status="ABORTED_OR_INCOMPLETE_NO_GO"
    return _jsonable({"schema":"claim005-nominal-diagnostic-v2","scope":SCOPE,"attempt_id":ATTEMPT_ID,"status":status,
        "reason":reason,"plan_sha256":manifest["sha256"],"shortcut":short,"anchor":anchor,
        "force":force,"observed":len(values),"assigned":len(all_ids),"not_attempted":missing,
        "readout_intervals":values,"population_gate":"NOT_ESTABLISHED","R36-07":"OPEN",
        "CLAIM-005":"PROPOSED","confirmation_authorized":False,
        "shortcut_scope":"FROZEN_CONTEXT_AND_SLOT_FEATURES; FAMILIAR_CONTEXTS; NOT LEARNED_CONTEXT_GENERALIZATION"})


def _peak_ram():
    """Peak resident working set for the single process; fail closed elsewhere."""
    if os.name=="nt":
        import ctypes
        from ctypes import wintypes
        class Counters(ctypes.Structure):
            _fields_=[("cb",wintypes.DWORD),("PageFaultCount",wintypes.DWORD)]+[
                (name,ctypes.c_size_t) for name in ("PeakWorkingSetSize","WorkingSetSize",
                 "QuotaPeakPagedPoolUsage","QuotaPagedPoolUsage","QuotaPeakNonPagedPoolUsage",
                 "QuotaNonPagedPoolUsage","PagefileUsage","PeakPagefileUsage")]
        kernel=ctypes.WinDLL("kernel32",use_last_error=True)
        psapi=ctypes.WinDLL("psapi",use_last_error=True)
        kernel.GetCurrentProcess.restype=wintypes.HANDLE
        psapi.GetProcessMemoryInfo.argtypes=(wintypes.HANDLE,ctypes.POINTER(Counters),wintypes.DWORD)
        psapi.GetProcessMemoryInfo.restype=wintypes.BOOL
        row=Counters();row.cb=ctypes.sizeof(row)
        if not psapi.GetProcessMemoryInfo(kernel.GetCurrentProcess(),ctypes.byref(row),row.cb):
            raise RuntimeError("Windows memory accounting unavailable")
        return int(row.PeakWorkingSetSize)
    if sys.platform.startswith("linux") or sys.platform=="darwin":
        import resource
        return int(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)*(1 if sys.platform=="darwin" else 1024)
    raise RuntimeError("unsupported resource accounting platform")


class ResourceStop(RuntimeError):
    pass


class Budget:
    def __init__(self,path):
        self.path=Path(path);self.start=time.monotonic();self.peak=0
        if shutil.disk_usage(self.path.parent).free<b.CEILING["minimum_free_disk_bytes"]:
            raise ResourceStop("insufficient free SSD space")
        self.check()

    def usage(self):
        return sum(x.stat().st_size for x in self.path.iterdir() if x.is_file()) if self.path.exists() else 0

    def check(self,extra=0):
        self.peak=max(self.peak,_peak_ram())
        if time.monotonic()-self.start>=b.CEILING["seconds"]:raise ResourceStop("elapsed-time ceiling")
        if self.peak>b.CEILING["peak_ram_bytes"]:raise ResourceStop("peak-memory ceiling")
        if self.usage()+extra>b.CEILING["run_bytes"]:raise ResourceStop("footprint ceiling")
        if shutil.disk_usage(self.path.parent).free<20_000_000_000+extra:
            raise ResourceStop("disk reserve")
    def snapshot(self):
        return {"elapsed_seconds":time.monotonic()-self.start,"peak_resident_bytes":self.peak,
                "file_bytes":self.usage(),"platform":platform.platform(),"python":sys.version}


class Journal:
    """Exclusive file; hash-chained canonical JSONL; retained prefix on abort."""
    def __init__(self,file,check=lambda extra=0:None):
        self.file=file;self.check=check;self.index=0;self.previous="0"*64
    def append(self,kind,payload):
        body={"seq":self.index,"previous":self.previous,"kind":kind,"payload":payload}
        record={**body,"sha256":sha(body)}
        data=canonical(record)+b"\n";self.check(len(data))
        self.file.write(data);self.file.flush()
        self.previous=record["sha256"];self.index+=1
        self.check()
    def sync(self):
        self.file.flush();os.fsync(self.file.fileno())


def _journal_rows(file):
    previous="0"*64
    for index,line in enumerate(file):
        if not line.endswith(b"\n"):raise ValueError("partial journal event")
        row=json.loads(line)
        if set(row)!={"seq","previous","kind","payload","sha256"}:
            raise ValueError("journal shape")
        body={k:v for k,v in row.items() if k!="sha256"}
        if (row["seq"]!=index or row["previous"]!=previous or row["sha256"]!=sha(body)
                or canonical(row)+b"\n"!=line):
            raise ValueError("journal identity mismatch")
        previous=row["sha256"];yield row


def _expect(manifest):
    for task0 in manifest["tasks"]:
        yield "start",task0,0,None
        checkpoints={x["tick"]:x for x in task0["checkpoints"]}
        if 0 in checkpoints:yield "checkpoint",task0,0,checkpoints[0]
        for tick in range(1,task0["steps"]+1):
            yield "step",task0,tick,None
            if tick in checkpoints:yield "checkpoint",task0,tick,checkpoints[tick]


def _valid_digest(x):
    return isinstance(x,str) and len(x)==64 and all(v in "0123456789abcdef" for v in x)


def _checkpoint(w,task0,ck,frame,updates):
    features=dict(frame["features"])
    raw=_head_data(w)
    rows=[{"id":rd["id"],"z":list(b.logits(w,features[frame["probes"][rd["probe"]]]))}
          for rd in ck["reads"]]
    return {"task":task0["id"],"tick":ck["tick"],"head_sha256":hashlib.sha256(raw).hexdigest(),
            "head_base64":base64.b64encode(raw).decode(),"readouts":rows,"updates_from_zero":updates}


def _payload_values(payload,ck,updates,values,check=lambda:None):
    if len(payload["readouts"])!=len(ck["reads"]):raise ValueError("wrong readout count")
    for row,assignment in zip(payload["readouts"],ck["reads"]):
        check()
        if row["id"]!=assignment["id"] or row["id"] in values:
            raise ValueError("wrong or duplicate readout identity")
        values[row["id"]]=readout(row["z"],updates,assignment["probe"])


def _initial_updates(task0,ends):
    return 0 if task0["parent"] is None else ends[task0["parent"]]


def evaluate_journal(file,manifest,frame):
    """Reconstruct all readouts from checkpoint integers and verify roster.

    This verifies internal consistency, not that an externally supplied
    hash-chain has authentic CE transitions. A complete independent replay
    would be separately authorized. No training in this verifier.
    """
    if manifest["frame_sha256"]!=arch.digest(frame):raise ValueError("wrong feature frame")
    expected=iter(_expect(manifest));pending=next(expected,None)
    ends={};updates={};values={};last=None;current=None;reason="aborted";finished=False;last_sha="0"*64
    for event in _journal_rows(file):
        if finished:raise ValueError("events after terminal")
        last_sha=event["sha256"]
        kind,body=event["kind"],event["payload"]
        if kind=="finish":
            reason=body["reason"];finished=True
            if set(body)!={"reason"}:raise ValueError("wrong finish payload")
            if reason=="completed" and pending is None:pass
            elif (reason=="shortcut_no_go" and last==("checkpoint","scaffold",SCAFFOLD_STEPS)
                  and pending is not None and pending[1]["phase"]=="anchor"):pass
            elif (reason=="anchor_no_go" and last is not None and last[0]=="checkpoint"
                  and last[1].startswith("anchor:") and pending is not None and pending[1]["phase"]=="force"):pass
            else:raise ValueError("invalid terminal boundary")
            continue
        if pending is None:raise ValueError("extra journal event")
        want,task0,tick,ck=pending
        if (kind,body.get("task"),body.get("tick"))!=(want,task0["id"],tick):
            raise ValueError("journal task/tick mismatch")
        if kind=="start":
            parent=task0["parent"]
            current=_digest_head(_zero()) if parent is None else ends[parent]
            if set(body)!={"task","tick","head_sha256"} or body["head_sha256"]!=current:
                raise ValueError("unmatched start")
        elif kind=="step":
            if set(body)!={"task","tick","head_sha256","local_error"} or not _valid_digest(body["head_sha256"]):
                raise ValueError("bad step record")
            if not 0<=Q(body["local_error"])<=b.STEP_ERROR:raise ValueError("local arithmetic bound violated")
            current=body["head_sha256"]
        else:
            w=_head_from_data(body["head_base64"])
            total=_initial_updates(task0,updates)+tick
            if body!=_checkpoint(w,task0,ck,frame,total) or body["head_sha256"]!=current:
                raise ValueError("checkpoint head/logit mismatch")
            _payload_values(body,ck,total,values)
            if tick==task0["steps"]:
                ends[task0["id"]]=current;updates[task0["id"]]=total
        last=(kind,task0["id"],tick);pending=next(expected,None)
    # A valid prefix without a terminal cannot establish any pass.
    report=summarize(values,manifest,reason)
    report["archive_scope"]="INTERNAL_CONSISTENCY_ONLY; INDEPENDENT_STEP_REPLAY_NOT_PERFORMED"
    report["journal_terminal"]=finished
    report["journal_final_sha256"]=last_sha
    return report


def _validate_authorization(record,manifest):
    expected={"schema":"claim005-nominal-authorization-v2","scope":SCOPE,
              "maintainer":"Connor M. Craven","decision":"AUTHOR_AUTHORIZED_EXECUTION",
              "attempt_id":ATTEMPT_ID,"plan_sha256":manifest["sha256"]}
    if (not isinstance(record,dict) or set(record)!=set(expected)|{"approval_reference","output_directory"}
            or any(record[k]!=v for k,v in expected.items())
            or not _valid_digest(record["plan_sha256"])
            or not isinstance(record["approval_reference"],str)
            or not record["approval_reference"].strip()
            or not isinstance(record["output_directory"],str)
            or not (PurePosixPath(record["output_directory"]).is_absolute()
                    or PureWindowsPath(record["output_directory"]).is_absolute())):
        raise PermissionError("author authorization record absent, invalid or bound to another plan")
    return dict(record)


def inspect(path):
    path=Path(path)
    manifest=json.loads((path/"plan.json").read_text())
    if manifest!=plan():raise ValueError("manifest/source/assignment mismatch")
    frame=b.roster(c.encode)
    with (path/"journal.jsonl").open("rb") as file:
        report=evaluate_journal(file,manifest,frame)
    if (path/"abort.json").exists() or not (path/"seal.json").is_file() or not report["journal_terminal"]:
        report["status"]="ABORTED_OR_INCOMPLETE_NO_GO"
        report["resource_seal"]="MISSING_OR_ABORTED"
        return report
    record=_validate_authorization(json.loads((path/"authorization.json").read_text()),manifest)
    original=json.loads((path/"report.json").read_text())
    seal=json.loads((path/"seal.json").read_text())
    rebuilt={k:v for k,v in report.items() if k not in ("archive_scope","journal_terminal","journal_final_sha256")}
    if (rebuilt!={k:v for k,v in original.items() if k!="runtime"}
        or seal.get("report_sha256")!=sha(original) or seal.get("plan_sha256")!=manifest["sha256"]
        or seal.get("journal_final_sha256")!=report["journal_final_sha256"]
        or seal.get("authorization_sha256")!=sha(record)):
        raise ValueError("decision seal mismatch")
    runtime=seal["runtime"]
    if (not 0<=runtime["elapsed_seconds"]<b.CEILING["seconds"]
        or not 0<runtime["peak_resident_bytes"]<=b.CEILING["peak_ram_bytes"]
        or not 0<=runtime["file_bytes"]<=b.CEILING["run_bytes"]
        or sum(x.stat().st_size for x in path.iterdir() if x.is_file())>b.CEILING["run_bytes"]):
        report["status"]="ABORTED_OR_INCOMPLETE_NO_GO"
        report["resource_seal"]="CEILING_FAILURE"
    else:report["resource_seal"]="INTERNALLY_CONSISTENT"
    return report


def _batch(frame,key):
    features=dict(frame["features"])
    return tuple((features[prefix],target) for (prefix,target),n in frame["train"][key] for _ in range(n))


def run(path):
    """Locked actual trajectory; separate reviewed authorization required."""
    if authorization.AUTHORIZATION is None:
        raise PermissionError("EMPIRICAL EXECUTION LOCKED; separate author authorization and reviewed unlock required")
    manifest=plan()
    record=_validate_authorization(authorization.AUTHORIZATION,manifest)
    path=Path(path)
    # The execution record designates one absolute output directory. Archived
    # inspection deliberately does not compare paths, so an archive may move.
    designated=Path(record["output_directory"])
    if not designated.is_absolute() or path.resolve()!=designated.resolve():
        raise PermissionError("run directory differs from the reviewed authorization")
    if path.exists():
        raise FileExistsError("designated attempt directory already exists; no retry")
    budget=Budget(path)
    frame=b.roster(c.encode)
    if manifest["frame_sha256"]!=arch.digest(frame):raise ValueError("frame changed")
    budget.check()
    path.mkdir(exist_ok=False)
    with (path/"plan.json").open("xb") as file:
        data=canonical(manifest)+b"\n";budget.check(len(data));file.write(data)
        file.flush();os.fsync(file.fileno())
    with (path/"authorization.json").open("xb") as file:
        data=canonical(record)+b"\n";budget.check(len(data));file.write(data)
        file.flush();os.fsync(file.fileno())
    parents={};updates={};values={};reason="completed"
    try:
        with (path/"journal.jsonl").open("xb") as file:
            journal=Journal(file,budget.check)
            for task0 in manifest["tasks"]:
                budget.check()
                parent=task0["parent"]
                w=_zero() if parent is None else parents[parent]
                prev=_initial_updates(task0,updates)
                journal.append("start",{"task":task0["id"],"tick":0,"head_sha256":_digest_head(w)})
                checkpoints={v["tick"]:v for v in task0["checkpoints"]}
                ordinary=_batch(frame,task0["ordinary"]);withdrawal=_batch(frame,task0["withdrawal"])
                for tick in range(task0["steps"]+1):
                    budget.check()
                    if tick:
                        w,err=b.step(w,ordinary,withdrawal,Q(task0["lr"]),Q(task0["dose"]))
                        budget.check()
                        journal.append("step",{"task":task0["id"],"tick":tick,
                                              "head_sha256":_digest_head(w),"local_error":str(err)})
                    if tick in checkpoints:
                        payload=_checkpoint(w,task0,checkpoints[tick],frame,prev+tick)
                        journal.append("checkpoint",payload)
                        _payload_values(payload,checkpoints[tick],prev+tick,values,budget.check)
                # Only states with descendants need retention; each final head
                # is already archived, and clones use immutable integer tuples.
                if task0["id"]=="scaffold" or task0["id"].startswith("history:"):
                    parents[task0["id"]]=w
                updates[task0["id"]]=prev+task0["steps"]
                if task0["phase"]=="shortcut" and _shortcut(values)["status"]!="NECESSARY_PASS":
                    reason="shortcut_no_go";break
                if task0["phase"]=="anchor":
                    result,_=_anchors(values)
                    if result["status"]=="NO_GO":
                        reason="anchor_no_go";break
                journal.sync()
            # Score before terminal so a resource failure cannot leave a
            # completed terminal for an unfinished decision.
            report=summarize(values,manifest,reason,budget.check)
            report["runtime"]=budget.snapshot()
            data=canonical(report)+b"\n";budget.check(len(data))
            with (path/"report.json").open("xb") as dest:
                dest.write(data);dest.flush();os.fsync(dest.fileno())
            journal.append("finish",{"reason":reason});journal.sync()
            budget.check()
            seal={"plan_sha256":manifest["sha256"],"authorization_sha256":sha(record),"report_sha256":sha(report),
                  "journal_final_sha256":journal.previous,"runtime":budget.snapshot()}
            encoded=canonical(seal)+b"\n";budget.check(len(encoded))
            with (path/"seal.json").open("xb") as dest:
                dest.write(encoded);dest.flush();os.fsync(dest.fileno())
            budget.check()
    except (Exception,KeyboardInterrupt) as exc:
        # Preserve already written files. No retry, no successful terminal
        # synthesized on failure. If disk/time is exhausted even this
        # small advisory may be absent; inspect treats prefixes as no-go.
        try:
            info=canonical({"status":"ABORTED_NO_GO","error_type":type(exc).__name__,
                            "runtime":budget.snapshot()})+b"\n"
            if budget.usage()+len(info)<=b.CEILING["run_bytes"] and shutil.disk_usage(path).free>len(info):
                with (path/"abort.json").open("xb") as file:file.write(info)
        finally:
            raise
    return report


def main(argv=None):
    parser=argparse.ArgumentParser(description=__doc__)
    sub=parser.add_subparsers(dest="command",required=True)
    sub.add_parser("plan")
    for command in ("run","inspect"):
        arg=sub.add_parser(command);arg.add_argument("directory",type=Path)
    args=parser.parse_args(argv)
    if args.command=="plan":result=plan_summary()
    elif args.command=="run":result=run(args.directory)
    else:result=inspect(args.directory)
    print(json.dumps(result,indent=2,sort_keys=True,allow_nan=False))


if __name__=="__main__":
    main()
