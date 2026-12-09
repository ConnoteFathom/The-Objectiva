"""Writes lean/Shrink.lean: the area-shrinking inequality at the app's constants, with a
polynomial certificate (products of a box's sides, found by a linear program) on each box of a
bisection of the cube. Needs sympy, numpy and scipy (not the app's own needs).

    python lean/tools/make_shrink.py lean/Shrink.lean
"""
import sys
import sympy as sp, numpy as np, itertools
C,E,A,L,s=sp.symbols('C E A L s')
a,b,g,d,h=5,1,1,7,1
lc=sp.Rational(35,36)
def model(fA):
    fC=a*A*C*(1-C)-g*E*C; fE=-b*L*E+d*(1-A)*(1-E)*E
    return fC,fE,fA
w=(1,2,1)
def rows(sv):
    fA=h*(1-A) if sv==0 else h*(1-E+C-A)
    j11=a*A*(1-2*C)-g*E; j12=-g*C; j13=a*C*(1-C); j21=0; j22=-b*L+d*(1-A)*(1-2*E); j23=-d*(1-E)*E
    j31=h*sv; j32=-h*sv; j33=-h
    r1=j11+j22+(-j23)*sp.Rational(w[1],w[0])+(j13)*sp.Rational(w[2],w[0])
    r2=j11+j33+(-j32)*sp.Rational(w[0],w[1])+(-j12)*sp.Rational(w[2],w[1])
    r3=j22+j33+(j31)*sp.Rational(w[0],w[2])+0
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
# a grid of the cube and forces lambda_c/10 .. lambda_c, then rounded to 1/32)
PSI = [sp.Rational(-255,32), sp.Rational(321,32), sp.Rational(-33,2), sp.Rational(79,16), sp.Rational(301,32), sp.Rational(-141,32), sp.Rational(-829,32), sp.Rational(17,4), sp.Rational(251,16), sp.Rational(-47,32), sp.Rational(-5,4)]
OUT = sys.argv[1] if len(sys.argv) > 1 else "Shrink.lean"


def certify_all():
    out = {}
    for Lv, tag in ((lc / 10, 'lo'), (lc, 'hi')):
        for sv in (0, 1):
            rs, _ = rows(sv)
            pd = psi_dot(PSI, sv)
            for i, r in enumerate(rs):
                e = sp.expand((r + pd).subs(L, Lv))
                out[(tag, sv, i)] = (e, None, None)
    return PSI, out

q,out=certify_all()
HDR='''import Return

/-!
# Areas shrink below λc (app constants)

A first step toward ruling out loops below λc. It is not yet the no-loops theorem.

Bendixson's test says a flow in the plane has no loops when it shrinks every small area.
In three dimensions the matching quantity is the *second compound* of the Jacobian: how fast
the flow stretches or shrinks a small parallelogram carried along with it (Muldowney 1990,
Li and Muldowney 1996). If it shrinks every parallelogram along a loop, the loop is
orbitally stable; for a cooperative system like ours (`Return.order_kept`), a stable loop
is impossible. This file proves the first half of that argument as an inequality: at the app's
constants (α 5, β 1, γ 1, δ 7, η 1, so λc = 35/36), for every force from λc/10 to λc, at every
point of the cube, each row of the second compound, weighted (1, 2, 1) and with the Dulac
weight `ψ` added, is at most −1/1000.

`ψ` is a quadratic in C, E and A plus −47/32 log C − 5/4 log E. Along the flow, log C moves at
rate 5A(1 − C) − E and log E at rate −λ + 7(1 − A)(1 − E) (`log_c_rate`, `log_e_rate`), so
`psiDot` is a polynomial. The three rows carry s, the slope of the A equation's kink:
s = 0 where E ≤ C and s = 1 where C ≤ E. On the line E = C both hold.

The proof cuts the cube into boxes and gives a polynomial certificate on each (products of the
box's sides, found by a linear program and checked by `linarith`). Each case is proved at
λ = λc/10 and at λ = λc, and every row is a straight line in λ, so it holds in between
(`between`).

What is not proved here: that this shrinking rules out loops (that step needs the flow's
linearization along a loop, which is not yet in Lean), and anything below λc/10 or at other
constants.
-/

namespace Shrink

open Return

/-- λc at the app's constants: δαγ / (β(α + γ)²) = 35/36. -/
noncomputable def lamc : ℝ := 35 / 36

/-- ∂ψ/∂C without the log term. -/
noncomputable def psiC (C E A : ℝ) : ℝ := -141 / 32 - 829 / 32 * A + 17 / 4 * E + 251 / 8 * C
/-- ∂ψ/∂E without the log term. -/
noncomputable def psiE (C E A : ℝ) : ℝ := -33 / 2 + 79 / 16 * A + 301 / 16 * E + 17 / 4 * C
/-- ∂ψ/∂A. -/
noncomputable def psiA (C E A : ℝ) : ℝ := -255 / 32 + 321 / 16 * A + 79 / 16 * E - 829 / 32 * C

/-- How fast the Dulac weight ψ changes along the flow at the app's constants. -/
noncomputable def psiDot (lam C E A : ℝ) : ℝ :=
  psiC C E A * exoC 5 1 C E A + psiE C E A * exoE 1 7 lam E A + psiA C E A * exoA 1 C E A
    - 47 / 32 * (5 * A * (1 - C) - E) - 5 / 4 * (-lam + 7 * (1 - A) * (1 - E))

/-- First row of the weighted second compound (the C–E face). -/
noncomputable def row1 (lam C E A : ℝ) : ℝ :=
  (5 * A * (1 - 2 * C) - E) + (-lam + 7 * (1 - A) * (1 - 2 * E)) + 2 * (7 * (1 - E) * E)
    + 5 * C * (1 - C)

/-- Second row (the C–A face); s is the slope of the A equation's kink. -/
noncomputable def row2 (s C E A : ℝ) : ℝ := (5 * A * (1 - 2 * C) - E) - 1 + s / 2 + C / 2

/-- Third row (the E–A face). -/
noncomputable def row3 (s lam E A : ℝ) : ℝ := (-lam + 7 * (1 - A) * (1 - 2 * E)) - 1 + s

/-- log C moves at rate 5A(1 − C) − E: the C equation divided by C. -/
theorem log_c_rate (C E A : ℝ) : exoC 5 1 C E A = C * (5 * A * (1 - C) - E) := by
  unfold exoC
  ring

/-- log E moves at rate −λ + 7(1 − A)(1 − E): the E equation divided by E. -/
theorem log_e_rate (lam E A : ℝ) : exoE 1 7 lam E A = E * (-lam + 7 * (1 - A) * (1 - E)) := by
  unfold exoE
  ring

/-- Shorthand for the certificates: a side of a box is at least 0. -/
private theorem d {a b : ℝ} (h : a ≤ b) : 0 ≤ b - a := sub_nonneg.2 h

/-- Shorthand for the certificates: a power of a nonnegative number. -/
private theorem p {a : ℝ} (h : 0 ≤ a) (n : ℕ) : 0 ≤ a ^ n := pow_nonneg h n

/-- Shorthand for the certificates: a product of nonnegative numbers. -/
private theorem m {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := mul_nonneg ha hb

/-- A quantity that is a straight line in λ and at most −ε at both ends is at most −ε in
between. -/
theorem between (x a b l L H ε : ℝ) (hLH : L < H) (hl0 : L ≤ l) (hl1 : l ≤ H)
    (key : (H - L) * (x + ε) = (H - l) * (a + ε) + (l - L) * (b + ε))
    (ha : a ≤ -ε) (hb : b ≤ -ε) : x ≤ -ε := by
  have h1 : (H - l) * (a + ε) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h2 : (l - L) * (b + ε) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h3 : (H - L) * (x + ε) ≤ 0 := by linarith
  by_contra h
  have : 0 < (H - L) * (x + ε) := mul_pos (by linarith) (by linarith)
  linarith

'''
names={('lo'):'lamc / 10',('hi'):'lamc'}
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
  simp only [{rowname}, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm, lamc]
{txt}''')
MAIN='''/-- **Areas shrink.** At the app's constants, for every force from λc/10 to λc and every point
of the cube, each row of the weighted second compound plus the Dulac rate is at most −1/1000,
on both sides of the kink E = C. -/
theorem area_shrinks (lam C E A : ℝ) (hl0 : lamc / 10 ≤ lam) (hl1 : lam ≤ lamc)
    (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1) (ha0 : 0 ≤ A) (ha1 : A ≤ 1) :
    (E ≤ C → row1 lam C E A + psiDot lam C E A ≤ -1 / 1000 ∧
      row2 0 C E A + psiDot lam C E A ≤ -1 / 1000 ∧
      row3 0 lam E A + psiDot lam C E A ≤ -1 / 1000) ∧
    (C ≤ E → row1 lam C E A + psiDot lam C E A ≤ -1 / 1000 ∧
      row2 1 C E A + psiDot lam C E A ≤ -1 / 1000 ∧
      row3 1 lam E A + psiDot lam C E A ≤ -1 / 1000) := by
  have hLH : lamc / 10 < lamc := by unfold lamc; norm_num
  refine ⟨fun hs => ⟨?_, ?_, ?_⟩, fun hs => ⟨?_, ?_, ?_⟩⟩
'''
cases=[("row1 {L} C E A","r1","left"),("row2 0 C E A","r2","left"),("row3 0 {L} E A","r3","left"),
       ("row1 {L} C E A","r1","right"),("row2 1 C E A","r2","right"),("row3 1 {L} E A","r3","right")]
for ex,r,sd in cases:
    xl=ex.format(L="lam"); al=ex.format(L="(lamc / 10)"); bl=ex.format(L="lamc")
    rn=r.replace('r','row')
    MAIN+=f'''  · have key : (lamc - lamc / 10) * ({xl} + psiDot lam C E A + 1 / 1000)
        = (lamc - lam) * ({al} + psiDot (lamc / 10) C E A + 1 / 1000)
          + (lam - lamc / 10) * ({bl} + psiDot lamc C E A + 1 / 1000) := by
      simp only [{rn}, psiDot, exoE]
      ring
    have h := between ({xl} + psiDot lam C E A) ({al} + psiDot (lamc / 10) C E A)
      ({bl} + psiDot lamc C E A) lam (lamc / 10) lamc (1 / 1000) hLH hl0 hl1 key
      (by linarith [{r}_lo_{sd} C E A hc0 hc1 he0 he1 ha0 ha1 hs])
      (by linarith [{r}_hi_{sd} C E A hc0 hc1 he0 he1 ha0 ha1 hs])
    linarith
'''
open(OUT,'w').write(HDR+"\n".join(body)+"\n"+MAIN+"\nend Shrink\n")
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
