"""Artificial-input timing for the proposed attempt 002. Never runs a plan.

No frozen-frame construction, checkpoint loading, or trajectory: every step
receives a fresh artificial head, and the returned head is discarded after
timing a hash/journal write. Synthetic readout/contrast results are discarded.
The only outputs are timing and resource-planning quantities, not verdicts.
"""
from fractions import Fraction as Q
import json
import math
from pathlib import Path
import random
import shutil
import tempfile
import time

from experiments import claim005_nominal_preflight_v2 as n

# Static operation counts from the reviewed roster, not any observed outputs.
# (unique prefixes, rows, max nonbias nonzeros, max nonbias L1 norm).
SHAPES = {"scaffold": (48, 72, 15, 58),
          "anchor": (2, 40, 9, 40),
          "force": (1, 20, 4, 4)}
WITHDRAWAL = (1, 20, 7, 38)
STEPS = {"scaffold": 4000, "anchor": 81300, "force": 1500}
# One checkpoint costs at most one 8-reading batch per started group of
# eight. 72 scaffold + 808 anchor + 13200 force reads, plus 3 empty histories.
CHECKPOINT_GROUPS = 9 + 101 + 1650 + 3
RESERVE_FRACTION = .15


def _feature(rng, nonzero, l1):
    x = [0]*n.c.WIDTH
    positions = rng.sample(range(len(x)-1), nonzero)
    for j in positions:
        x[j] = rng.choice((-1,1))
    for i in range(l1-nonzero):
        j = positions[i % len(positions)]
        x[j] += 1 if x[j]>0 else -1
    x[-1] = n.b.X_SCALE
    return tuple(x)


def _batch(rng, shape):
    distinct, count, nonzero, l1 = shape
    xs = [_feature(rng,nonzero,l1) for _ in range(distinct)]
    return tuple((xs[i%distinct],i%4) for i in range(count))


def _head(rng, tied):
    def row():
        return tuple(rng.randrange(-n.b.W_SCALE//4,n.b.W_SCALE//4)
                     for _ in range(n.c.WIDTH))
    if tied:
        # Typical absent classes can share one row; also measure all-diverse
        # heads separately, since transcendental cache behavior matters.
        other = row()
        return tuple(row() if k<4 else other for k in range(n.K))
    return tuple(row() for _ in range(n.K))


def _elapsed(fn):
    start = time.perf_counter()
    fn()
    return time.perf_counter()-start


def _synthetic_force_score(check):
    # Pure arithmetic stress fixture. No actual plan or probe is evaluated.
    iv=n.q.Interval
    a,b=iv(.099999,.100001),iv(.899999,.900001)
    boxes={ch:n.s.AffineBox(a,b) for ch in n.CHANNELS}
    histories=["artificial-a","artificial-b","artificial-c"]
    rates=list(n.t.LEARNING_RATES);doses=list(n.t.DOSES)
    manifest={"histories":histories,"rates":rates,"doses":doses}
    values={}
    def raw(x):
        return {"pair":iv(x-1e-7,x+1e-7),"pair_mass":iv(.9,.900001),
                "rival_mass":iv(.001,.001001)}
    for h_idx,h in enumerate(histories):
        for lr in rates:
            for u in doses:
                for tick in range(n.t.FORCE_UPDATES+1):
                    # Keep all artificial intervals in the ruler/floor domain
                    # so the complete contrast arithmetic is exercised.
                    z=.1+.8*(.72-.01*h_idx)*math.exp(-u*.01*tick)
                    for role in n.ROLES:
                        stem=f"{n._force(h,lr,u)}:{tick}:{role}"
                        values[stem+":C"]=raw(.5)
                        values[stem+":E"]=raw(z)
    result=n._force_score(values,manifest,boxes,check)
    if len(result.get("all_rate_prefix_results",()))!=15:
        raise RuntimeError("incomplete artificial contrast workload")
    # Include final JSON serialization in the timing, without exposing values.
    n.canonical(n._jsonable({"readout_intervals":values,"force":result}))


def benchmark(samples=3):
    if type(samples) is not int or not 1<=samples<=5:
        raise ValueError("bounded artificial timing samples only")
    rng=random.Random(675002)
    all_modes={}
    with tempfile.TemporaryDirectory(prefix="objectiva-artificial-timing-") as tmp:
        directory=Path(tmp)
        # Approximate the real runner's resource-check overhead without
        # requiring 60 GB free in a test environment or creating an archive.
        def check(extra=0):
            n._peak_ram()
            shutil.disk_usage(directory)
            sum(x.stat().st_size for x in directory.iterdir() if x.is_file())
        with (directory/"scratch.jsonl").open("xb") as out:
            journal=n.Journal(out,check)
            for tied in (True,False):
                step_times={}
                for stage,shape in SHAPES.items():
                    timings=[]
                    for i in range(samples):
                        w=_head(rng,tied)
                        ordinary=_batch(rng,shape)
                        withdrawal=_batch(rng,WITHDRAWAL)
                        lr,dose=(Q(1,10),Q(16)) if stage=="force" else (Q(1,8),Q(0))
                        def once():
                            check()
                            # A standalone artificial arithmetic call, not a
                            # lineage. No returned weights feed another step.
                            result,err=n.b.step(w,ordinary,withdrawal,lr,dose)
                            check()
                            journal.append("step",{"task":"ARTIFICIAL","tick":i+1,
                                "head_sha256":n._digest_head(result),"local_error":str(err)})
                        timings.append(_elapsed(once))
                    step_times[stage]=max(timings)
                groups=[]
                for i in range(samples):
                    w=_head(rng,tied)
                    # Eight artificial feature vectors with valid dimensions.
                    probes={};features=[];reads=[]
                    for role in n.ROLES:
                        for ch in n.CHANNELS:
                            key=f"ordinary:{role}:{ch}"
                            identifier=f"ARTIFICIAL:{i}:{key}"
                            probes[key]=identifier
                            features.append((identifier,_feature(rng,12,48)))
                            reads.append({"id":identifier,"probe":key})
                    frame={"probes":probes,"features":features}
                    ck={"tick":0,"reads":reads}
                    task={"id":"ARTIFICIAL"}
                    def checkpoint():
                        payload=n._checkpoint(w,task,ck,frame,n.MAX_LINEAGE)
                        journal.append("checkpoint",payload)
                        n._payload_values(payload,ck,n.MAX_LINEAGE,{},check)
                    groups.append(_elapsed(checkpoint))
                all_modes["tied" if tied else "diverse"]={
                    "seconds_per_step_max_sample":step_times,
                    "seconds_per_eight_read_checkpoint_max_sample":max(groups)}
            contrast_seconds=_elapsed(lambda:_synthetic_force_score(check))
            journal.sync()
    for result in all_modes.values():
        estimate=(sum(STEPS[k]*result["seconds_per_step_max_sample"][k] for k in STEPS)
                  +CHECKPOINT_GROUPS*result["seconds_per_eight_read_checkpoint_max_sample"]
                  +contrast_seconds)
        result["conditional_full_schedule_seconds"]=estimate
        result["seconds_remaining_after_15_percent_reserve"]=(1-RESERVE_FRACTION)*n.b.CEILING["seconds"]-estimate
    return {"scope":"ARTIFICIAL_INPUT_TIMING_ONLY_NO_INSTRUMENT_EXECUTION",
            "execution_authorized":False,"sample_count":samples,
            "steps":STEPS,"checkpoint_groups":CHECKPOINT_GROUPS,
            "synthetic_full_contrast_and_serialization_seconds":contrast_seconds,
            "free_disk_bytes":shutil.disk_usage(Path.home()).free,
            "peak_resident_bytes":n._peak_ram(),"planning_reserve_fraction":RESERVE_FRACTION,
            "modes":all_modes,
            "limitation":"Conditional extrapolation, not a runtime guarantee or qualification verdict. "
                         "Stage scoring and system overhead may differ; actual Budget still applies."}


if __name__=="__main__":
    print(json.dumps(benchmark(),indent=2,sort_keys=True,allow_nan=False))
