# Step 4.2 — CLAIM-001 scalar external-activation decay

December 20, 2026. Maintainer-authorized construction; review condition EXPOSED.
The current submission proposes five new declarations in Return.lean.
Kernel compilation and the expanded axiom audit are required before they
can be described as mechanically verified. Neither canonical nor empirical
claim status is changed.

## Corrected premise

The original published Theorem 2(b) assumes **E(t) tends to zero**, not that
λ(t) tends to zero. Claude and Astra independently corrected Sol's proposed
Step 4.2 premise. The force has no required limit, monotonicity, decay rate,
or integrability. Under the paper's positive parameters, every forward
trajectory starting in the cube with C(0)>0 and E → 0 is proposed to
converge to (1,0,1). The Lean scalar theorem actually permits γ ≥ 0
and a nonnegative product βλ, with no separate sign requirement on δ.
The C and A equations require α,η > 0. Full derivatives from time 0,
as in the prior proofs, and continuity of λ on the forward half-line are
explicit; discontinuous or measurable forcing and coupled extensions are
not addressed. The zero C face is excluded from the convergence implication.

The fixed-profile density and pointwise-support statement is not asserted
by these scalar declarations. It requires a distinct formal argument.

## Proof route

1. Extend λ constantly to the left by λ(max(t,0)). Return.walls_t gives
   cube invariance for all assumed paths; Step 4.1 constructs such paths.
2. C' ≥ −γC on the cube. Return.stays_pos_upto yields finite-time
   positivity from C(0)>0.
3. Vanishing input: if y≥0 and y'≤−ky+b eventually with k>0 and b→0,
   then for every ε>0 choose a nonnegative T after the inequality begins
   and after b<kε/2. On the shifted half-line y−ε/2 satisfies the existing
   exponential comparison. Bound its initial value above by
   B=max(y(T)−ε/2,0). Eventually B exp(−k(t−T))<ε/2. Thus y<ε,
   without any rate or integrability bound on b.
4. Apply this lemma to y=1−A with k=η and b=ηE, using
   max(E−C,0)≤E. Therefore A→1.
5. Define w=1/C−1≥0, justified by finite-time positivity. Its derivative
   equals −(αA−γE)w+γE. The damping tends to α>0 and so eventually
   exceeds α/2. Apply the same lemma with k=α/2 and b=γE.
   Since 1−C=Cw≤w, C→1.
6. The combined declaration includes scalar finite-time positivity,
   the implication under E→0, and the contrapositive.

The existence/uniqueness construction in PathExists.lean is a separate
result. Return.external_decay applies to every path satisfying the stated
equations and initial conditions; it does not require assuming cube
membership for the resulting path in advance.

## Boundary result: Astra:S4.2-01

**Analytical result reported by Astra and checked by Sol; mechanical
verification outstanding.** Set (α,β,γ,δ,η)=(1,1,4,1,1), start
(C,E,A)=(1,1,1), and let λ(t)=exp(−t). By Step 4.1 there is a forward
cube path. The E equation gives E'≥−exp(−t)E, hence integration with
the positive integrating factor gives E(t)≥exp(−(1−exp(−t)))≥exp(−1).
The C equation then gives C'≤(1−4/exp(1))C, and the scalar comparison gives
0<C(t)≤exp(−(4/exp(1)−1)t)→0. This demonstrates that λ→0 can coexist
with E bounded away from zero and C→0. It leaves the original theorem intact.

The regression mirror tests these inequalities at sampled numerical points;
it does not mechanically verify the analytical counterexample. Retain it as
a separate proposed boundary result.

## Verification and outstanding work

The five candidate declarations have Python mirrors for the scalar tail
estimate and ODE inequalities, a slow E=1/(4(1+t)) trajectory from Astra:R1-02,
nonmonotonic activation, a small positive start and E=0, and the invariant
C=0 face. The separate force-decay counterexample is also sampled.
Numerical checks are not proofs of exact limits or solver error bounds.

Step 4.1's exact universal-quantifier correspondence, connection to moving
force soundness and wider uniqueness remain open (Astra:S4.1-01,
Claude:R11-02/R11-03). Also open: mechanical boundary counterexamples,
fixed-profile support, Astra:R1-07, CLAIM-006, α=γ degeneracy, expanded
declaration correspondence, the full historical rerun, direct restoration,
rounding margins, reporting and empirical work.
