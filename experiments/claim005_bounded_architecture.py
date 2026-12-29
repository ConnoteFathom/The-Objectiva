"""Step 6.7g conditional support and artificial mechanics, design only.

No actual encoder, data collection, sample registration, or gate decision.
Real-arithmetic bounds are not finite-precision implementation certificates.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path

from experiments import claim005_feasibility as s

BASE = "96bd082189d676020286995c16bd447ee6599bde"


def q(x):
    if isinstance(x,bool) or not isinstance(x,(int,float,Q)):
        raise ValueError("finite numeric input required")
    if isinstance(x,float) and not math.isfinite(x):
        raise ValueError("finite numeric input required")
    return Q(x)


def digest(x):
    return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(",",":")).encode()).hexdigest()


def roster(ids):
    v=tuple(ids)
    if not v or any(not isinstance(i,str) or not i for i in v) or len(set(v))!=len(v):
        raise ValueError("unique nonempty prompt roster required")
    return tuple(sorted(v))


@dataclass(frozen=True)
class FeatureFrame:
    """Exact represented features; final coordinate 1 includes bias.

    Complete frame digest binds supplied representations, not authenticity
    of the encoder replay or numerical training implementation.
    """
    encoder_sha256: str
    train: tuple
    probe: tuple
    rows: tuple

    @classmethod
    def build(cls,encoder_sha256,train,probe,features):
        train,probe=roster(train),roster(probe)
        if set(train)&set(probe) or set(features)!=set(train)|set(probe):
            raise ValueError("incomplete or overlapping prompt roles")
        return cls(encoder_sha256,train,probe,tuple(
            (i,tuple(q(x) for x in features[i])+(Q(1),)) for i in sorted(features)))

    def __post_init__(self):
        if (not isinstance(self.encoder_sha256,str) or len(self.encoder_sha256)!=64
            or any(c not in "0123456789abcdef" for c in self.encoder_sha256)):
            raise ValueError("encoder digest required")
        if (not isinstance(self.train,tuple) or not isinstance(self.probe,tuple)
            or self.train!=roster(self.train) or self.probe!=roster(self.probe)
            or set(self.train)&set(self.probe) or not isinstance(self.rows,tuple)):
            raise ValueError("invalid immutable roles")
        if (any(not isinstance(r,tuple) or len(r)!=2 or not isinstance(r[1],tuple)
                or len(r[1])<2 or r[1][-1]!=1 or any(not isinstance(x,Q) for x in r[1])
                for r in self.rows)
            or tuple(i for i,_ in self.rows)!=tuple(sorted(set(self.train)|set(self.probe)))
            or len({len(v) for _,v in self.rows})!=1):
            raise ValueError("invalid immutable frame")

    @property
    def sha256(self):
        return digest({"encoder":self.encoder_sha256,"train":self.train,"probe":self.probe,
            "rows":[(i,[(x.numerator,x.denominator) for x in v]) for i,v in self.rows]})

    @property
    def augmented_gram(self):
        d=dict(self.rows)
        return max(abs(sum(a*b for a,b in zip(d[i],d[j])))
                   for i in self.train for j in self.probe)

    @property
    def norm_squared_cap(self):
        return max(sum(x*x for x in v) for _,v in self.rows)


def linear_logit_gap(frame,lr,dose):
    lr,dose=q(lr),q(dose)
    if not isinstance(frame,FeatureFrame) or lr<=0 or dose<0:
        raise ValueError("invalid linear gap inputs")
    return 2*lr*dose*frame.augmented_gram


def nonlinear_logit_gap(lr,dose,input_norm_squared,hidden_width,u_cap,v_cap):
    """Conditional projected residual z=W x+V tanh(U x) pair-logit cap.

    All three tensors update by matched stateless SGD followed by
    fixed Frobenius ball projection; U,V caps hold before/after update.
    """
    lr,dose,b2,uc,vc=map(q,(lr,dose,input_norm_squared,u_cap,v_cap))
    if (lr<=0 or dose<0 or b2<=0 or uc<=0 or vc<=0 or
        type(hidden_width) is not int or hidden_width<=0):
        raise ValueError("invalid projected architecture")
    return 2*lr*dose*(b2+min(Q(hidden_width),uc*uc*b2)+vc*vc*b2)


def log_rate_cap(logit_gap,absent_upper,span_lower,floor,dt,*,numerical_raw_error=0):
    """Conditional bound on |D_h(u)| for common affine ruler and bank mean.

    All true normalized branch endpoints satisfy the floor and unit scale.
    Error e is a hypothetical certified whole-branch raw numerical error,
    not an empirical standard error; we do not certify it here.
    """
    g,a,b,L,dt,e=map(q,(logit_gap,absent_upper,span_lower,floor,dt,numerical_raw_error))
    if (g<0 or not 0<=a<1 or not Q(1,4)<=b<=1 or not 0<L<1 or
        dt<=0 or not 0<=e<=1):
        raise ValueError("invalid support assumptions")
    raw=min(Q(1),g/4+2*e)
    bound=s.log_bounds(1+raw/(b*L))[1]/dt
    if e==0:
        # Log-sigmoid is 1-Lipschitz; bank means preserve ratio bounds.
        # Transform log(mean) to log(mean-a) along the monotone segment.
        bound=min(bound,g*(1+a/(b*L))/dt)
    return bound


def residual_radius(gap,dose,**settings):
    u=q(dose)
    if u<=0:
        raise ValueError("positive dose required")
    def rate(v):
        return log_rate_cap(gap(v),**settings)
    return s._out(0,rate(u)+u*rate(1)).hi


def prob(logits):
    a=max(logits)
    ex=[math.exp(z-a) for z in logits]
    return tuple(e/sum(ex) for e in ex)


def logits(w,x):
    return tuple(math.fsum(a*b for a,b in zip(row,x)) for row in w)


def ce_gradient(w,batch):
    """Complete mean CE formula; binary64 reference on artificial arrays."""
    n=len(batch)
    if not n or len(w)<2 or not w[0] or any(len(row)!=len(w[0]) for row in w):
        raise ValueError("nonempty rectangular head and batch required")
    if any(not math.isfinite(x) for row in w for x in row):
        raise ValueError("nonfinite head")
    g=[[0.]*len(w[0]) for _ in w]
    for x,y in batch:
        if (len(x)!=len(w[0]) or any(not math.isfinite(a) for a in x)
            or type(y) is not int or not 0<=y<len(w)):
            raise ValueError("invalid CE row")
        for j,p in enumerate(prob(logits(w,x))):
            for k,a in enumerate(x):
                g[j][k]+=(p-(j==y))*a/n
    return tuple(tuple(row) for row in g)


def reference_step(w,ordinary,withdrawal,lr,dose):
    if not math.isfinite(lr) or lr<=0 or not math.isfinite(dose) or dose<0:
        raise ValueError("invalid update")
    g0,g1=ce_gradient(w,ordinary),ce_gradient(w,withdrawal)
    return tuple(tuple(x-lr*(a+dose*b) for x,a,b in zip(row,m,n))
                 for row,m,n in zip(w,g0,g1))


def mechanics_trajectory(w,ordinary,withdrawal,lr,dose,ticks,*,self_rehearsal_feature=None):
    """Artificial open stream or explicit closed argmax policy; no fitted model."""
    if type(ticks) is not int or not 0<=ticks<=1000:
        raise ValueError("invalid toy horizon")
    path=[w]
    for _ in range(ticks):
        batch=ordinary
        if self_rehearsal_feature is not None:
            x=self_rehearsal_feature
            if len(x)!=len(w[0]):
                raise ValueError("wrong rehearsal width")
            z=logits(w,x)
            batch=((x,max(range(len(z)),key=z.__getitem__)),)
        w=reference_step(w,batch,withdrawal,lr,dose)
        path.append(w)
    return tuple(path)


def force_toy():
    """Astra's generic first-update counterexample, no Objectiva dynamics."""
    hs=(.29,.30,.31)
    doses=(.3,.5,.8,1.,1.4,2.,4.,8.,16.)
    def D(h,u):
        return math.log1p((1-h)*math.expm1(.002*u))/.01
    k=math.fsum(D(h,1.) for h in hs)/len(hs)
    rows=[]
    for u in doses:
        r=max(abs(D(h,u)-u*k) for h in hs);tol=min(.05,.1*k*u)
        rows.append({"dose":u,"maximum_point_residual":r,"point_tolerance":tol,
                     "within_point_tolerance":r<=tol})
    return {"pooled_unit_conversion":k,"rows":rows,"positive_history_dose_cells":27,
            "statistical_gate_pass":None,"empirical_evidence":False}


def geometry_toy():
    f=FeatureFrame.build(digest("artificial-overlap-v1"),("withdrawal",),
        ("orthogonal-C","overlapping-C","E"),{"withdrawal":(1,),
        "orthogonal-C":(-1,),"overlapping-C":(0,),"E":(1,)})
    d=dict(f.rows)
    def gap(w,x):
        z=logits(w,x);return z[0]-z[1]
    w=((.1,.2),(-.1,-.2))
    x=tuple(map(float,d["withdrawal"]))
    sham=reference_step(w,((x,0),),((x,1),),.01,0.)
    dose=reference_step(w,((x,0),),((x,1),),.01,1.)
    return {"frame_sha256":f.sha256,"rows":[{
        "probe":i,"augmented_dot":str(sum(a*b for a,b in zip(d["withdrawal"],d[i]))),
        "dose_minus_sham_pair_logit":gap(dose,d[i])-gap(sham,d[i])} for i in f.probe]}


def build_report():
    root=Path(__file__).parent
    old=json.loads((root/"claim005_feasibility_report.json").read_text())
    f=FeatureFrame.build(digest("artificial-feature-frame-v1"),
        ("train-a","train-b"),("probe-a","probe-b"),
        {"train-a":(Q(1,2),0),"train-b":(0,Q(1,2)),
         "probe-a":(Q(1,2),0),"probe-b":(0,Q(1,2))})
    settings={"absent_upper":.10,"span_lower":.25,"floor":.05,"dt":.01}
    rows=[]
    for lr in (.001,.01):
        for prior in old["range_and_ideal_product"]:
            u=prior["dose"];family=prior["selection_family"]
            for kind,gap in (("linear",lambda v:linear_logit_gap(f,lr,v)),
                             ("projected_nonlinear",lambda v:nonlinear_logit_gap(
                                 lr,v,f.norm_squared_cap,2,Q(1,2),Q(1,2)))):
                for e in (0.,.00001):
                    r=min(prior["algebraic_radius_support"],residual_radius(
                        gap,u,**settings,numerical_raw_error=e))
                    rows.append({"architecture":kind,"lr":lr,"dose":u,
                        "hypothetical_per_branch_raw_error":e,"conditional_residual_radius":r,
                        "previous_box_radius":prior["algebraic_radius_support"],
                        "illustrative_family":family,
                        "range_term_necessary_n_at_absolute_margin_0_05":s._minimum_n(r,family,.05),
                        "unadopted_ideal_product_blocks_by_kappa_lower":{
                            str(k):s._ideal_product_n(r,min(.05,.1*k*u),.05/(2*family))
                            for k in (.5,1.,2.)}})
    x=(1.,);replay={}
    for name,w in (("positive",((.01,),(-.01,))),("negative",((-.01,),(.01,)))):
        for mode,feature in (("open",None),("closed",x)):
            path=mechanics_trajectory(w,((x,0),),((x,1),),.1,0.,100,
                                       self_rehearsal_feature=feature)
            replay[name+"_"+mode]=[prob(logits(path[t],x))[0] for t in (0,1,10,100)]
    return {"schema":"claim005-bounded-architecture-design-v1","baseline":BASE,
            "mode":"DESIGN_ONLY","status":"POWER_NOT_ESTABLISHED",
            "empirical_execution_authorized":False,"actual_registered_n":None,
            "product_method_adopted":False,"population_estimand_changed":False,
            "actual_population_support_established":False,"float32_certified":False,
            "original_decoder_unchanged":True,
            "source_sha256":{name:hashlib.sha256((root/name).read_bytes()).hexdigest()
                for name in ("claim005_bounded_architecture.py","claim005_feasibility.py",
                             "claim005_feasibility_report.json")},
            "hypothetical_settings":settings,
            "artificial_frame":{"sha256":f.sha256,"encoder_sha256":f.encoder_sha256,
                               "augmented_gram":str(f.augmented_gram),
                               "norm_squared_cap":str(f.norm_squared_cap)},
            "rows":rows,"force_mechanics_counterexample":force_toy(),
            "toy_open_closed_replay":replay,"toy_geometry_control":geometry_toy()}


if __name__=="__main__":
    print(json.dumps(build_report(),indent=2,sort_keys=True))
