"""Outcome-free exact arithmetic certificate for Astra:S6.7p-01."""
from fractions import Fraction as Q
from collections import Counter
import json
import math
from experiments import claim005_contextual_candidate as c
from experiments import claim005_bounded_backend as b
from experiments import claim005_feasibility as s
from experiments import claim005_measurement as m
from experiments import claim005_pilot as p

OLD_STEPS = 2000
REPLACEMENT_STEPS = 4000


def geometry(frame):
    """Check the frozen premises of the exchange-symmetry reduction."""
    features=dict(frame["features"])
    rows={}
    counts=Counter()
    ci=c.PAIRS.index(tuple(sorted(p.response_slots("instrument","C")[:2])))
    start=c.BASE_WIDTH+ci*len(c.VOCAB)
    stop=start+len(c.VOCAB)
    plus=("declares","target0","chosen")
    minus=("declares","foil0","chosen")
    for (prefix,target),n in frame["train"]["scaffold"]:
        words=c._words(prefix)
        i,sign,ctx=c.context(words)
        marker=words[2] if words[2] in ("task_C","task_E") else "absent"
        pair=c.PAIRS[i]
        x=features[prefix]
        key=(i,marker,ctx,sign)
        assert key not in rows and c.VOCAB[target] in pair
        assert x[c.PAIR_START:c.TASK_START]==tuple(16 if j==i else 0 for j in range(len(c.PAIRS)))
        assert x[c.TASK_START:]==(0,0,64)
        assert all(v==0 for j,v in enumerate(x[c.BASE_WIDTH:c.PAIR_START]) if j//len(c.VOCAB)!=i)
        rows[key]=(x,c.VOCAB[target],n)
        counts[c.VOCAB[target]]+=n
    assert len(rows)==48 and len(counts)==4 and set(counts.values())=={18}
    def noncontext(x):return x[:c.BASE_WIDTH]+x[c.PAIR_START:]
    for (i,marker,ctx,sign),(x,label,n) in rows.items():
        y,other,n2=rows[i,marker,ctx,-sign]
        assert n==n2 and label!=other and noncontext(x)==noncontext(y)
        assert x[c.BASE_WIDTH:c.PAIR_START]==tuple(-v for v in y[c.BASE_WIDTH:c.PAIR_START])
    vectors={}
    for marker in ("absent","task_C","task_E"):
        for sign in (-1,1):
            x,label,n=rows[ci,marker,plus,sign]
            y,other,n2=rows[ci,marker,minus,sign]
            assert n==n2==3 and noncontext(x)==noncontext(y)
            assert label==c.PAIRS[ci][int(sign==-1)] and other!=label
            for ctx,v in ((plus,x),(minus,y)):
                vec=tuple(Q(sign*a,64) for a in v[start:stop])
                assert ctx not in vectors or vectors[ctx]==vec
                vectors[ctx]=vec
    assert len([key for key in rows if key[0]==ci])==12
    delta=tuple(a-b for a,b in zip(vectors[plus],vectors[minus]))
    h=Q(10,64)
    assert sum(x*x for x in delta)==2*h*h
    assert sum(a*b for a,b in zip(delta,vectors[plus]))==h*h
    assert sum(a*b for a,b in zip(delta,vectors[minus]))==-h*h
    probes=0
    for row in p.shortcut_contract("instrument"):
        if row["channel"]!="C":continue
        prefix=frame["probes"]["shortcut:"+row["id"]]
        i,sign,ctx=c.context(c._words(prefix))
        x=features[prefix]
        assert i==ci and ctx in vectors
        assert tuple(Q(sign*a,64) for a in x[start:stop])==vectors[ctx]
        assert not any(v for j,v in enumerate(x[c.BASE_WIDTH:c.PAIR_START]) if j//len(c.VOCAB)!=ci)
        # Correctly oriented probability is the probability of the assigned
        # contextual answer, regardless of the name of the positive slot.
        label=c.PAIRS[ci][int((sign==-1) != (ctx==minus))]
        assert label==(row["positive_response"] if row["expected_positive"] else row["negative_response"])
        probes+=1
    assert probes>0
    assert max(sum(Q(v,64)**2 for v in x) for x in features.values())<=2
    return {"distinct_rows":len(rows),"total_rows":sum(counts.values()),"C_shortcuts":probes,
            "h":str(h),"feature_frame_sha256":c.arch.digest(frame)}


def add(a,b):return a[0]+b[0],a[1]+b[1]
def scale(a,k):return tuple(sorted((a[0]*k,a[1]*k)))
def shift(a,k):return add(a,(k,k))
def exp_pos(x):
    lo,hi=m.exp_negative(x)
    return 1/hi,1/lo


def H(v):return scale(shift(exp_pos(v),v-1),Q(1,2))


def entropy(x,z):
    q=x-z;P=1-x
    l=s.log_bounds(P/q);k=s.log_bounds(34*P/z)
    return add(scale(l,q),scale(k,z)),shift(l,-x/P-1),s.log_bounds(34*q/z)


def supporting_tangent():
    # Joint concavity follows from the perspective-log terms and negative
    # squares. The tangent is maximized on an enclosing box, not optimized
    # over the feasible region numerically.
    x,y,z,w=map(Q,(".45",".331881",".194810",".011525"))
    F,Fx,Fz=entropy(x,z);J,Jy,Jw=entropy(y,w)
    k=Q(125,128);B=Q(125,8);q=x-z;v=y-w;A=x-y+w;D=y-x+z
    value=shift(scale(add(F,J),Q(1,2)),-k*(x*x+q*q+y*y+v*v)-B*(A*A+D*D))
    grad=(shift(scale(Fx,Q(1,2)),-2*k*(x+q)-2*B*(A-D)),
          shift(scale(Jy,Q(1,2)),-2*k*(y+v)-2*B*(D-A)),
          shift(scale(Fz,Q(1,2)),2*k*q-2*B*D),
          shift(scale(Jw,Q(1,2)),2*k*v-2*B*A))
    upper=value[1]+sum(max(g*d for g in iv for d in (lo-center,1-center))
                       for iv,lo,center in zip(grad,(Q(9,20),Q(0),Q(0),Q(0)),(x,y,z,w)))
    return upper


def certificate(frame=None):
    geometry_report=geometry(b.roster(c.encode) if frame is None else frame)
    assert c.SCAFFOLD_STEPS==OLD_STEPS and b.PREP_LR==Q(1,8)
    a=b.PREP_LR*Q(10,64)**2/4
    A=a*OLD_STEPS
    eps=s.log_bounds(Q(72))[1]/(2*OLD_STEPS*(1-b.PREP_LR))
    upper=supporting_tangent()
    assert upper < -eps
    # For x<=.45, v=H^-1(A(1-x)e^a)>.5 and
    # d/dv[A+v-e^-a H(v)]<0; maximum occurs at x=.45.
    e=exp_pos(a);x=Q(9,20)
    assert H(Q(1,2))[1]<A*(1-x)*e[0]
    assert (1+exp_pos(Q(1,2))[0])/2>e[1]
    v=Q(689,1000)
    assert H(v)[0]>A*(1-x)*e[1]
    margin=A*x+v
    log4=s.log_bounds(Q(4))[0]
    root=math.isqrt(len(c.VOCAB)*c.WIDTH)
    root+=root*root!=len(c.VOCAB)*c.WIDTH
    old_gap_error=4*root*OLD_STEPS*b.STEP_ERROR
    assert margin+old_gap_error<log4
    # The lower comparison H(m_next)-H(m)>=a is independent of P.
    lower=Q(8,5)
    new_gap_error=4*root*REPLACEMENT_STEPS*b.STEP_ERROR
    assert H(lower)[1]<a*REPLACEMENT_STEPS
    assert lower-new_gap_error>s.log_bounds(Q(4))[1]
    def ceiling(v):return str(Q(math.ceil(v*10**9),10**9))
    return {"classification":"OUTCOME_FREE_CONDITIONAL_MATHEMATICAL_CERTIFICATE",
            "geometry":geometry_report,"old_steps":OLD_STEPS,"replacement_steps":REPLACEMENT_STEPS,
            "per_step_margin_budget":str(a),"old_margin_budget":str(A),
            "concave_tangent_upper_outward":ceiling(upper),
            "descent_correction_upper_outward":ceiling(eps),
            "average_missing_mass_upper_strict":"9/20",
            "old_exact_margin_upper":str(margin),
            "old_numeric_gap_error_upper":str(old_gap_error),
            "old_numeric_correct_probability_upper":ceiling(1/(1+m.exp_negative(margin+old_gap_error)[0])),
            "replacement_exact_margin_lower_strict":str(lower),
            "replacement_numeric_gap_error_upper":str(new_gap_error),
            "scope":"C directional threshold only; no other shortcut, anchor or force condition certified",
            "nominal_training":"NOT_RUN"}


if __name__=="__main__":
    print(json.dumps(certificate(),indent=2,sort_keys=True))
