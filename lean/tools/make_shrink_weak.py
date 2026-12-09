"""Writes lean/ShrinkWeak.lean: Shrink.lean's area-shrinking inequality for the weak forces
0 ≤ λ ≤ λc/10, with its own Dulac weight and face weights (1, 2, 3/2). Same method as
make_shrink.py: a
polynomial certificate (products of a box's sides, found by a linear program) on each box of a
bisection of the cube. Needs sympy, numpy and scipy (not the app's own needs).

    python lean/tools/make_shrink_weak.py lean/ShrinkWeak.lean
"""
import sys
import sympy as sp, numpy as np, itertools
C,E,A,L,s=sp.symbols('C E A L s')
a,b,g,d,h=5,1,1,7,1
lc=sp.Rational(35,36)
def model(fA):
    fC=a*A*C*(1-C)-g*E*C; fE=-b*L*E+d*(1-A)*(1-E)*E
    return fC,fE,fA
w=(sp.Integer(1),sp.Integer(2),sp.Rational(3,2))
def rows(sv):
    fA=h*(1-A) if sv==0 else h*(1-E+C-A)
    j11=a*A*(1-2*C)-g*E; j12=-g*C; j13=a*C*(1-C); j21=0; j22=-b*L+d*(1-A)*(1-2*E); j23=-d*(1-E)*E
    j31=h*sv; j32=-h*sv; j33=-h
    r1=j11+j22+(-j23)*(w[1]/w[0])+(j13)*(w[2]/w[0])
    r2=j11+j33+(-j32)*(w[0]/w[1])+(-j12)*(w[2]/w[1])
    r3=j22+j33+(j31)*(w[0]/w[2])+0
    return [r1,r2,r3],model(fA)
def psi_dot(coef,sv):
    _,(fC,fE,fA)=rows(sv)
    mons=[m for m in itertools.product(range(3),repeat=3) if 0<sum(m)<=2]
    tot=0
    for (i,j,k),c in zip(mons,coef[:-2]):
        psi=C**i*E**j*A**k
        tot+=c*(sp.diff(psi,C)*fC+sp.diff(psi,E)*fE+sp.diff(psi,A)*fA)
    tot+=coef[-2]*(a*A*(1-C)-g*E)+coef[-1]*(-b*L+d*(1-A)*(1-E))
    return sp.expand(tot)

import sympy as sp, numpy as np, itertools, pickle
from scipy.optimize import linprog
C,E,A=sp.symbols('C E A')
def handel_cert(p, box, side, n=4, eps=sp.Rational(1,1000)):
    (c0,c1),(e0,e1),(a0,a1)=box
    fac=[C-c0,c1-C,E-e0,e1-E,A-a0,a1-A]; names=['hc0','hc1','he0','he1','ha0','ha1']
    if side==1 and e0<c1: fac.append(E-C); names.append('hs')
    if side==0 and c0<e1: fac.append(C-E); names.append('hs')
    k=len(fac)
    exps=[t for t in itertools.product(range(n+1),repeat=k) if sum(t)<=n]
    prods=[sp.Poly(sp.Mul(*[f**e for f,e in zip(fac,t)]),C,E,A) for t in exps]
    target=sp.Poly(-p-eps,C,E,A)
    monos=set(target.monoms())
    for q in prods: monos|=set(q.monoms())
    monos=sorted(monos); idx={m:i for i,m in enumerate(monos)}
    Aeq=np.zeros((len(monos),len(prods))); beq=np.zeros(len(monos))
    for j,q in enumerate(prods):
        for m,c in q.terms(): Aeq[idx[m],j]=float(c)
    for m,c in target.terms(): beq[idx[m]]=float(c)
    res=linprog(np.ones(len(prods)),A_eq=Aeq,b_eq=beq,bounds=[(0,None)]*len(prods),method='highs')
    if res.status!=0: return None
    return [ [(names[i],e) for i,e in enumerate(exps[j]) if e] for j in range(len(prods)) if res.x[j]>1e-10 ]
def hint(t):
    fs=[]
    for nm,e in t:
        b=f"(d {nm})"
        fs.append(b if e==1 else f"(p {b} {e})")
    if not fs: return None
    s=fs[0]
    for f in fs[1:]: s=f"(m {s} {f})"
    return s
def tree(p, side, box, depth, maxdepth=14, ind="  "):
    """Lean tactic text proving goal on box, with hyps hc0..ha1 in context."""
    (c0,c1),(e0,e1),(a0,a1)=box
    if side==1 and e1<c0: return ind+"linarith\n", 0
    if side==0 and c1<e0: return ind+"linarith\n", 0
    cert=handel_cert(p,box,side)
    if cert is not None:
        hs=[hint(t) for t in cert]; hs=[h for h in hs if h]
        return ind+"linarith [" + ", ".join(hs) + "]\n", 1
    if depth>=maxdepth: raise Exception(f"fail {box}")
    w=[c1-c0,e1-e0,a1-a0]; i=int(np.argmax([float(x) for x in w]))
    var="CEA"[i]; lo,hi=box[i]; mid=(lo+hi)/2
    hn=["hc","he","ha"][i]
    b1=list(box); b1[i]=(lo,mid); b2=list(box); b2[i]=(mid,hi)
    t1,n1=tree(p,side,tuple(b1),depth+1,maxdepth,ind+"  ")
    t2,n2=tree(p,side,tuple(b2),depth+1,maxdepth,ind+"  ")
    m=sp.nsimplify(mid)
    txt=(ind+f"rcases le_total {var} ({m}) with {hn}1 | {hn}0\n"
         +ind+"· "+t1.lstrip()+"".join(t1.splitlines(True)[1:]) if False else
         ind+f"rcases le_total {var} ({m}) with {hn}1 | {hn}0\n"+bullet(t1,ind)+bullet(t2,ind))
    return txt, n1+n2
def bullet(t,ind):
    lines=t.splitlines(True)
    first=lines[0]
    out=ind+"· "+first[len(ind)+2:]
    for l in lines[1:]: out+=l
    return out

# psi: coefficients of A, A^2, E, EA, E^2, C, CA, CE, C^2, log C, log E (found by a linear program over
# a grid of the cube at forces 0 and lambda_c/10 with face weights (1, 2, 3/2), then rounded to 1/8)
PSI = [sp.Rational(x, 8) for x in (-12, 62, -120, -6, 68, -114, -129, 67, 108, -9, -22)]
OUT = sys.argv[1] if len(sys.argv) > 1 else "ShrinkWeak.lean"


def certify_all():
    out = {}
    for Lv, tag in ((sp.Integer(0), 'lo'), (lc / 10, 'hi')):
        for sv in (0, 1):
            rs, _ = rows(sv)
            pd = psi_dot(PSI, sv)
            for i, r in enumerate(rs):
                e = sp.expand((r + pd).subs(L, Lv))
                out[(tag, sv, i)] = (e, None, None)
    return PSI, out

q,out=certify_all()
HDR='''import Return
import Shrink

/-!
# Areas shrink at weak forces (app constants)

`Shrink.lean` proves that small areas shrink for forces from λc/10 to λc. Its Dulac weight and its
face weights (1, 2, 1) cannot reach down to λ = 0: there the lasting Eclipse rests at
(5/6, 5/6, 1), right on the kink E = C, and with weights (1, 2, 1) the E–A row is exactly 0 there.
This file does the same job for the weak forces 0 ≤ λ ≤ λc/10, with face weights (1, 2, 3/2)
and its own Dulac weight

  ψ = −3/2 A + 31/4 A² − 15 E − 3/4 EA + 17/2 E² − 57/4 C − 129/8 CA + 67/8 CE + 27/2 C²
      − 9/8 log C − 11/4 log E,

whose rate along the flow is the polynomial `psiDot`. At every point of the cube, each weighted
row plus `psiDot` is at most −1/1000, on both sides of the kink (`area_shrinks`).

The proof is the same as Shrink's: polynomial certificates on the boxes of a bisection of the
cube, checked by `linarith`, at λ = 0 and at λ = λc/10, and every row is a straight line in λ
(`Shrink.between`). The file is written by `tools/make_shrink_weak.py`.
-/

namespace ShrinkWeak

open Return

/-- ∂ψ/∂C without the log term. -/
noncomputable def psiC (C E A : ℝ) : ℝ := -57 / 4 - 129 / 8 * A + 67 / 8 * E + 27 * C
/-- ∂ψ/∂E without the log term. -/
noncomputable def psiE (C E A : ℝ) : ℝ := -15 - 3 / 4 * A + 17 * E + 67 / 8 * C
/-- ∂ψ/∂A. -/
noncomputable def psiA (C E A : ℝ) : ℝ := -3 / 2 + 31 / 2 * A - 3 / 4 * E - 129 / 8 * C

/-- How fast this file's Dulac weight ψ changes along the flow at the app's constants. -/
noncomputable def psiDot (lam C E A : ℝ) : ℝ :=
  psiC C E A * exoC 5 1 C E A + psiE C E A * exoE 1 7 lam E A + psiA C E A * exoA 1 C E A
    - 9 / 8 * (5 * A * (1 - C) - E) - 11 / 4 * (-lam + 7 * (1 - A) * (1 - E))

/-- First row of the second compound with face weights (1, 2, 3/2) (the C–E face). -/
noncomputable def row1 (lam C E A : ℝ) : ℝ :=
  (5 * A * (1 - 2 * C) - E) + (-lam + 7 * (1 - A) * (1 - 2 * E)) + 2 * (7 * (1 - E) * E)
    + 3 / 2 * (5 * C * (1 - C))

/-- Second row (the C–A face); s is the slope of the A equation's kink. -/
noncomputable def row2 (s C E A : ℝ) : ℝ := (5 * A * (1 - 2 * C) - E) - 1 + s / 2 + 3 / 4 * C

/-- Third row (the E–A face). -/
noncomputable def row3 (s lam E A : ℝ) : ℝ := (-lam + 7 * (1 - A) * (1 - 2 * E)) - 1 + 2 / 3 * s

/-- Shorthand for the certificates: a side of a box is at least 0. -/
private theorem d {a b : ℝ} (h : a ≤ b) : 0 ≤ b - a := sub_nonneg.2 h

/-- Shorthand for the certificates: a power of a nonnegative number. -/
private theorem p {a : ℝ} (h : 0 ≤ a) (n : ℕ) : 0 ≤ a ^ n := pow_nonneg h n

/-- Shorthand for the certificates: a product of nonnegative numbers. -/
private theorem m {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := mul_nonneg ha hb

'''
names={('lo'):'0',('hi'):'Shrink.lamc / 10'}
rowexpr={0:"row1 {L} C E A",1:"row2 {s} C E A",2:"row3 {s} {L} E A"}
body=[]
total=0
for (tag,sv,i),(e,done,fail) in sorted(out.items()):
    L=names[tag]; s="0" if sv==0 else "1"
    lhs=rowexpr[i].format(L=f"({L})",s=s)
    side="(hs : E ≤ C)" if sv==0 else "(hs : C ≤ E)"
    hm="max_eq_right (by linarith)" if sv==0 else "max_eq_left (by linarith)"
    txt,n=tree(e,sv,((sp.Integer(0),sp.Integer(1)),)*3,0,ind="  ")
    total+=n
    nm=f"r{i+1}_{tag}_{'left' if sv==0 else 'right'}"
    rowname=f'row{i+1}'
    body.append(f'''set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row {i+1} at λ = {L}, on the side {'E ≤ C' if sv==0 else 'C ≤ E'} ({n} boxes). -/
private theorem {nm} (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) {side} :
    {lhs} + psiDot ({L}) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = {'0' if sv==0 else 'E - C'} := {hm}
  simp only [{rowname}, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm{', Shrink.lamc' if tag == 'hi' else ''}]
{txt}''')
MAIN='''/-- **Areas shrink at weak forces.** At the app's constants, for every force from 0 to λc/10
and every point of the cube, each row of the second compound with face weights (1, 2, 3/2) plus
this file's Dulac rate is at most −1/1000, on both sides of the kink E = C. -/
theorem area_shrinks (lam C E A : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ Shrink.lamc / 10)
    (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1) (ha0 : 0 ≤ A) (ha1 : A ≤ 1) :
    (E ≤ C → row1 lam C E A + psiDot lam C E A ≤ -1 / 1000 ∧
      row2 0 C E A + psiDot lam C E A ≤ -1 / 1000 ∧
      row3 0 lam E A + psiDot lam C E A ≤ -1 / 1000) ∧
    (C ≤ E → row1 lam C E A + psiDot lam C E A ≤ -1 / 1000 ∧
      row2 1 C E A + psiDot lam C E A ≤ -1 / 1000 ∧
      row3 1 lam E A + psiDot lam C E A ≤ -1 / 1000) := by
  have hLH : (0 : ℝ) < Shrink.lamc / 10 := by unfold Shrink.lamc; norm_num
  refine ⟨fun hs => ⟨?_, ?_, ?_⟩, fun hs => ⟨?_, ?_, ?_⟩⟩
'''
cases=[("row1 {L} C E A","r1","left"),("row2 0 C E A","r2","left"),("row3 0 {L} E A","r3","left"),
       ("row1 {L} C E A","r1","right"),("row2 1 C E A","r2","right"),("row3 1 {L} E A","r3","right")]
for ex,r,sd in cases:
    xl=ex.format(L="lam"); al=ex.format(L="0"); bl=ex.format(L="(Shrink.lamc / 10)")
    rn=r.replace('r','row')
    MAIN+=f'''  · have key : (Shrink.lamc / 10 - 0) * ({xl} + psiDot lam C E A + 1 / 1000)
        = (Shrink.lamc / 10 - lam) * ({al} + psiDot 0 C E A + 1 / 1000)
          + (lam - 0) * ({bl} + psiDot (Shrink.lamc / 10) C E A + 1 / 1000) := by
      simp only [{rn}, psiDot, exoE]
      ring
    have h := Shrink.between ({xl} + psiDot lam C E A) ({al} + psiDot 0 C E A)
      ({bl} + psiDot (Shrink.lamc / 10) C E A) lam 0 (Shrink.lamc / 10) (1 / 1000) hLH hl0 hl1 key
      (by linarith [{r}_lo_{sd} C E A hc0 hc1 he0 he1 ha0 ha1 hs])
      (by linarith [{r}_hi_{sd} C E A hc0 hc1 he0 he1 ha0 ha1 hs])
    linarith
'''
open(OUT,'w').write(HDR+"\n".join(body)+"\n"+MAIN+"\nend ShrinkWeak\n")
print("boxes",total)

def wrap(line):
    if len(line)<=100: return [line]
    ind=len(line)-len(line.lstrip())
    cont=" "*(ind+4)
    parts=line.split(", ")
    out=[];cur=parts[0]
    for p_ in parts[1:]:
        if len(cur)+2+len(p_)<=100: cur+=", "+p_
        else: out.append(cur+","); cur=cont+p_
    out.append(cur)
    fin=[]
    for o in out:
        while len(o)>100:
            k=o.rfind(" ",0,100)
            fin.append(o[:k]); o=cont+"  "+o[k+1:]
        fin.append(o)
    return fin
src=open(OUT).read().splitlines()
res=[]
for l in src: res+=wrap(l)
open(OUT,'w').write("\n".join(res)+"\n")
print("long",sum(len(l)>100 for l in res))
