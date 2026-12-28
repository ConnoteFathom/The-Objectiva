"""Optional NumPy backend for the proposed CLAIM-005 experiment only.

No imports by the app; no execution on import. The public empirical entry
point remains locked in claim005_trainer. Tiny arithmetic unit fixtures are
not the proposed experimental architecture or an empirical run.
"""
from dataclasses import dataclass
import hashlib
import json
import math
import numpy as np


@dataclass(frozen=True)
class Shape:
    vocab: int
    context: int = 32
    layers: int = 2
    width: int = 64
    heads: int = 4
    mlp: int = 128
    epsilon: float = 1e-5

    def __post_init__(self):
        dims=(self.vocab,self.context,self.layers,self.width,self.heads,self.mlp)
        if any(type(v) is not int or v<1 for v in dims) or self.width%self.heads or not 0<self.epsilon<1:
            raise ValueError("invalid decoder shape")


def array_digest(arrays):
    h=hashlib.sha256()
    for name,a in sorted(arrays.items()):
        a=np.ascontiguousarray(a.astype(a.dtype.newbyteorder("<"),copy=False))
        h.update(json.dumps([name,a.shape,a.dtype.str],separators=(",",":")).encode()+b"\0")
        h.update(a.tobytes())
    return h.hexdigest()


def pack(sequences,pad,vocab,context):
    """Right pad PREFIXES only. Next-token readout is last unpadded position."""
    if not sequences or not 0<=pad<vocab:
        raise ValueError("empty batch or invalid padding")
    seq=[tuple(row) for row in sequences]
    if any(not r or len(r)>context or any(type(t) is not int or not 0<=t<vocab or t==pad for t in r)
           for r in seq):
        raise ValueError("invalid prefix tokens")
    length=np.array([len(r) for r in seq],dtype=np.int64)
    x=np.full((len(seq),max(length)),pad,dtype=np.int64)
    for i,r in enumerate(seq):x[i,:len(r)]=r
    return x,length


class Decoder:
    """Causal pre-LN decoder, tied output, tanh-approximate GELU.

    Float32 is the registered construction; float64 exists solely for
    finite-difference microfixtures. No dropout; no pretrained state.
    """
    def __init__(self,shape,seed,dtype="float32"):
        self.shape=shape
        self.dtype=np.dtype(dtype)
        if self.dtype not in (np.dtype("float32"),np.dtype("float64")):
            raise ValueError("unsupported precision")
        if type(seed) is not int or seed<0:raise ValueError("invalid seed")
        rng=np.random.default_rng(seed)
        self.p={}
        def weight(name,shape):self.p[name]=rng.normal(0,.02,shape).astype(self.dtype)
        def zeros(name,shape):self.p[name]=np.zeros(shape,dtype=self.dtype)
        def norm(name):
            self.p[name+".g"]=np.ones(shape.width,dtype=self.dtype)
            zeros(name+".b",shape.width)
        def linear(name,a,b):
            weight(name+".w",(a,b));zeros(name+".b",b)
        weight("token",(shape.vocab,shape.width));weight("position",(shape.context,shape.width))
        for i in range(shape.layers):
            n=f"b{i}"
            norm(n+".ln1");linear(n+".qkv",shape.width,3*shape.width)
            linear(n+".out",shape.width,shape.width)
            norm(n+".ln2");linear(n+".up",shape.width,shape.mlp);linear(n+".down",shape.mlp,shape.width)
        norm("final")

    def clone(self):
        other=object.__new__(Decoder);other.shape=self.shape;other.dtype=self.dtype
        other.p={k:v.copy() for k,v in self.p.items()}
        return other

    def digest(self):return array_digest(self.p)

    def _linear(self,x,n):return x@self.p[n+".w"]+self.p[n+".b"]

    def _norm(self,x,n):
        centered=x-x.mean(axis=-1,keepdims=True)
        inv=1/np.sqrt((centered*centered).mean(axis=-1,keepdims=True)+self.shape.epsilon)
        z=centered*inv
        return z*self.p[n+".g"]+self.p[n+".b"],(z,inv)

    def _forward(self,x,length):
        s=self.shape
        if (x.ndim!=2 or length.ndim!=1 or len(length)!=len(x) or not len(x) or
            x.shape[1]>s.context or np.any(length<1) or np.any(length>x.shape[1]) or
            np.any(x<0) or np.any(x>=s.vocab)):
            raise ValueError("bad decoder input")
        B,T=x.shape; H=s.heads; D=s.width//H
        y=self.p["token"][x]+self.p["position"][:T]
        cache=[]
        mask=np.triu(np.ones((T,T),dtype=bool),1)
        for i in range(s.layers):
            n=f"b{i}"
            a,ln1=self._norm(y,n+".ln1")
            proj=self._linear(a,n+".qkv").reshape(B,T,3,H,D).transpose(2,0,3,1,4)
            Q,K,V=proj
            scores=(Q@K.swapaxes(-1,-2))/math.sqrt(D)
            scores=np.where(mask,-np.inf,scores)
            A=np.exp(scores-scores.max(axis=-1,keepdims=True))
            A/=A.sum(axis=-1,keepdims=True)
            ctx=(A@V).transpose(0,2,1,3).reshape(B,T,s.width)
            y=y+self._linear(ctx,n+".out")
            b,ln2=self._norm(y,n+".ln2")
            up=self._linear(b,n+".up")
            tanh=np.tanh(math.sqrt(2/math.pi)*(up+.044715*up**3))
            act=.5*up*(1+tanh)
            y=y+self._linear(act,n+".down")
            cache.append((a,ln1,Q,K,V,A,ctx,b,ln2,up,tanh,act))
        z,final=self._norm(y,"final")
        last=z[np.arange(B),length-1]
        logits=last@self.p["token"].T
        if not np.isfinite(logits).all():raise ValueError("nonfinite logits")
        return logits,(x,length,cache,final,last,z.shape)

    def logits(self,x,length):return self._forward(x,length)[0]

    def loss_grad(self,x,length,targets):
        logits,cache=self._forward(x,length)
        if targets.shape!=(len(x),) or np.any(targets<0) or np.any(targets>=self.shape.vocab):
            raise ValueError("bad target inventory")
        shifted=logits-logits.max(axis=1,keepdims=True)
        prob=np.exp(shifted);denom=prob.sum(axis=1,keepdims=True)
        loss=float(np.mean(np.log(denom[:,0])-shifted[np.arange(len(x)),targets]))
        prob/=denom;prob[np.arange(len(x)),targets]-=1;prob/=len(x)
        g={k:np.zeros_like(v) for k,v in self.p.items()}
        def linear_back(dy,x,n):
            xx=x.reshape(-1,x.shape[-1]);dd=dy.reshape(-1,dy.shape[-1])
            g[n+".w"]+=xx.T@dd;g[n+".b"]+=dd.sum(axis=0)
            return dy@self.p[n+".w"].T
        def norm_back(dy,ln,n):
            z,inv=ln
            flat=dy.reshape(-1,dy.shape[-1]);zz=z.reshape(flat.shape)
            g[n+".g"]+=(flat*zz).sum(axis=0);g[n+".b"]+=flat.sum(axis=0)
            v=dy*self.p[n+".g"]
            return inv*(v-v.mean(axis=-1,keepdims=True)-z*(v*z).mean(axis=-1,keepdims=True))
        x,length,blocks,final,last,zshape=cache
        B,T=x.shape; H=self.shape.heads;D=self.shape.width//H
        g["token"]+=prob.T@last
        dz=np.zeros(zshape,dtype=self.dtype)
        dz[np.arange(B),length-1]=prob@self.p["token"]
        dy=norm_back(dz,final,"final")
        for i in reversed(range(self.shape.layers)):
            n=f"b{i}"
            a,ln1,Q,K,V,A,ctx,b,ln2,up,tanh,act=blocks[i]
            da=linear_back(dy,act,n+".down")
            du=da*(.5*(1+tanh)+.5*up*(1-tanh*tanh)*math.sqrt(2/math.pi)*(1+3*.044715*up*up))
            db=linear_back(du,b,n+".up")
            dy=dy+norm_back(db,ln2,n+".ln2")
            dc=linear_back(dy,ctx,n+".out").reshape(B,T,H,D).transpose(0,2,1,3)
            dA=dc@V.swapaxes(-1,-2);dV=A.swapaxes(-1,-2)@dc
            ds=A*(dA-(A*dA).sum(axis=-1,keepdims=True))/math.sqrt(D)
            dQ=ds@K;dK=ds.swapaxes(-1,-2)@Q
            dp=np.stack((dQ,dK,dV),axis=0).transpose(1,3,0,2,4).reshape(B,T,3*self.shape.width)
            dy=dy+norm_back(linear_back(dp,a,n+".qkv"),ln1,n+".ln1")
        np.add.at(g["token"],x,dy)
        g["position"][:T]+=dy.sum(axis=0)
        if not math.isfinite(loss) or any(not np.isfinite(v).all() for v in g.values()):
            raise ValueError("nonfinite loss or gradient")
        return loss,g


class Optimizer:
    """Fresh stateless SGD or bias-corrected AdamW (zero weight decay)."""
    def __init__(self,model,kind,lr):
        if kind not in ("sgd","adamw") or not math.isfinite(lr) or lr<=0:
            raise ValueError("invalid optimizer")
        self.kind=kind;self.lr=lr;self.steps=0
        self.m={k:np.zeros_like(v) for k,v in model.p.items()} if kind=="adamw" else {}
        self.v={k:np.zeros_like(v) for k,v in model.p.items()} if kind=="adamw" else {}

    def clone(self,model):
        other=Optimizer(model,self.kind,self.lr);other.steps=self.steps
        other.m={k:v.copy() for k,v in self.m.items()};other.v={k:v.copy() for k,v in self.v.items()}
        return other

    def state(self):
        return {"kind":self.kind,"lr":self.lr,"steps":self.steps,
                "moment_hash":array_digest({**{"m:"+k:v for k,v in self.m.items()},
                                             **{"v:"+k:v for k,v in self.v.items()}}),
                "m_norm":math.sqrt(sum(float(np.sum(v.astype("float64")**2)) for v in self.m.values())),
                "v_norm":math.sqrt(sum(float(np.sum(v.astype("float64")**2)) for v in self.v.values()))}

    def step(self,model,grad):
        if set(grad)!=set(model.p) or any(g.shape!=model.p[k].shape or not np.isfinite(g).all() for k,g in grad.items()):
            raise ValueError("bad gradient roster")
        self.steps+=1
        for k,g in grad.items():
            if self.kind=="adamw":
                self.m[k]=.9*self.m[k]+.1*g;self.v[k]=.999*self.v[k]+.001*g*g
                d=(self.m[k]/(1-.9**self.steps))/(np.sqrt(self.v[k]/(1-.999**self.steps))+1e-8)
            else:d=g
            model.p[k]-=self.lr*d
            if not np.isfinite(model.p[k]).all():raise ValueError("nonfinite update")
