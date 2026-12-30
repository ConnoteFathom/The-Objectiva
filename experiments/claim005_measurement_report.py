"""Reproducible fixed arithmetic fixtures; no empirical model/data."""
from dataclasses import asdict
from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path

from experiments import claim005_bounded_architecture as a
from experiments import claim005_feasibility as s
from experiments import claim005_measurement as m
from experiments import claim005_population_support as u
from experiments import claim005_qualification as q


def anchor_fixture(n,alpha,successes,wide=False):
    # Every anchor in a block shares the same artificial Bernoulli draw.
    # Conditional endpoint arithmetic slack is deterministic.
    ids=[f"ruler_fit:{i}" for i in range(n)]
    def iv(x):return s._out(Q(x)-Q(1,10000),Q(x)+Q(1,10000))
    lo=(Q(2,25),Q(22,25),Q(9,100),Q(89,100))
    hi=tuple(x+Q(1,25) for x in lo)
    if wide:lo=(Q(1,1000),)*4;hi=(Q(999,1000),)*4
    rows=[(i,tuple(iv(x) for x in (hi if j<successes else lo))) for j,i in enumerate(ids)]
    return m.ruler_boxes(rows,ids,alpha),[float((x+y)/2) for x,y in zip(lo,hi)]


def coverage_fixture(n,alpha,wide=False):
    good=bad=0;spans=0
    for k in range(n+1):
        fit,target=anchor_fixture(n,alpha,k,wide)
        weight=math.comb(n,k)
        if all(iv.lo<=x<=iv.hi for iv,x in zip(fit["intervals"],target)):good+=weight
        else:bad+=weight
        if fit["boxes"] is not None:spans+=weight
    return {"n":n,"alpha":alpha,"wide_no_span_null":wide,"exact_joint_coverage":str(Q(good,2**n)),
            "exact_noncoverage":str(Q(bad,2**n)),"span_qualified_probability":str(Q(spans,2**n)),
            "scope":"one artificial correlated-anchor distribution; not empirical coverage"}


def support_fixture(*,iterator=False):
    frame=a.FeatureFrame.build(a.digest("artificial-measurement-frame-v1"),("ordinary","withdrawal"),
        ("probe1","probe2"),{"ordinary":(Q(1,4),),"withdrawal":(Q(1,2),),
         "probe1":(Q(1,2),),"probe2":(-Q(1,4),)})
    ordinary=(("ordinary",0),);withdrawal=(("withdrawal",1),)
    weights=((Q(1,10),Q(1,5)),(-Q(1,20),-Q(1,10)))
    def bounds(w,h):
        return tuple(tuple((x-h,x+h) for x in row) for row in w)
    envelopes={"history_A":bounds(weights,Q(1,20)),"history_B":bounds(weights,Q(1,10))}
    bad={**envelopes,"history_B":bounds(weights,Q(20))}
    box=s.AffineBox(q.Interval(.099,.101),q.Interval(.899,.901))
    ds=(0.,.3,.5,.8,1.,1.4);lr=Q(1,1000)
    good=u.uniform_certificate(frame,envelopes,ordinary,withdrawal,ds,lr,box,.05,.01,0,1)
    failed=u.uniform_certificate(frame,bad,ordinary,withdrawal,ds,lr,box,.05,.01,0,1)
    prepared={h:weights for h in envelopes}
    checked=u.reference_block(frame,envelopes,prepared,ordinary,withdrawal,iter(ds) if iterator else ds,lr,box,.05,.01,0,1)
    outside=u.reference_block(frame,envelopes,{**prepared,"history_B":((Q(2),Q(2)),(-Q(2),-Q(2)))},
                              ordinary,withdrawal,ds,lr,box,.05,.01,0,1)
    rows=[r for r in checked["rows"] if r["history"]=="history_A"]
    # These point-fixture reference evaluations are contained by the
    # population bound, not evidence that its preparation premise holds.
    return {"conditional":good,"wide_envelope":failed,"reference_rows":rows,"complete_reference_block":checked,"outside_envelope_reference_block":outside,
            "frame_scope":"artificial frozen feature vectors; not a selected encoder"}


def build_report():
    root=Path(__file__).parent
    vocab=m.p.vocabulary();a0,b0,_=m.p.response_slots("instrument","C")
    logits=dict.fromkeys(vocab,-5.)
    logits[a0]=2.;logits[b0]=1.
    decision=m.readout_bounds(logits,"instrument","C")
    bad=dict(logits);other=next(i for i in vocab if i not in (a0,b0));bad[other]=50.
    fail=m.readout_bounds(bad,"instrument","C")
    fit,_=anchor_fixture(128,.01,64)
    segment=u.segment_floor(Q(1,80),Q(1,400),(0,Q(3,10),Q(1,2),Q(4,5),1,Q(7,5)))
    return {"schema":"claim005-measurement-design-v1","baseline":m.BASE,"status":"CONSTRUCTION_ONLY",
            "claim005":"PROPOSED","R36-07":"OPEN","empirical_execution_authorized":False,
            "registered_n":None,"measurement_coverage_registered":False,"architecture_adopted":False,
            "method_adopted":False,"target":"finite fixed readout roster from exact represented logits",
            "source_sha256":{str(f.relative_to(root.parent)):hashlib.sha256(f.read_bytes()).hexdigest()
                             for f in (Path(__file__),root/"claim005_measurement.py",root/"claim005_population_support.py",
                                       root/"claim005_feasibility.py",root/"claim005_trainer.py")},
            "readout_fixture":{k:asdict(v) for k,v in decision.items()},
            "dominant_other_fixture":{"qualified_mass":m.qualified_mass(fail),
                                      "intervals":{k:asdict(v) for k,v in fail.items()}},
            "anchor_fixture":{"n":128,"alpha":.01,"radius":fit["radius"],
                              "intervals":[asdict(v) for v in fit["intervals"]]},
            "coverage_fixtures":[coverage_fixture(n,.01) for n in (16,64,128)]+[coverage_fixture(128,.01,True)],
            "boundary_diagnostic":m.boundary_diagnostic(),"segment_floor_exact":str(segment),
            "segment_floor_decimal":float(segment),"support_fixture":support_fixture(),
            "scope":"numerical enclosure + conditional independent-block coverage arithmetic; not latent-state coverage or measured power"}


if __name__=="__main__":
    print(json.dumps(build_report(),indent=2,sort_keys=True))
