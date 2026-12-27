# Step 6.5b — CLAIM-002: upper Vanature and combined Theorem 3

Review condition: EXPOSED. Accepted baseline
`9df32cc530ae6bff05f30d6e3ac3ceb00fc70d10` (PRs #295 and #294);
Step 6.5a's [CORE_PASS run 52031866628](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52031866628).
The four assertions in the existing CLAIM-002 ledger now have a combined
candidate declaration. Formal promotion is conditional on fresh CI,
independent review and maintainer acceptance; the other evidence lanes
remain unchanged.

## Exact subcritical root

With all five rates positive and constant 0 < lambda < lambda_c, the
exact two-branch definition of lambda_c gives beta*lambda < delta/4.
When gamma < alpha it also gives
beta*lambda*(alpha+gamma)^2 < delta*alpha*gamma.
The larger root v = (1+sqrt(1-4 beta lambda/delta))/2 lies strictly
between 1/2 and 1 and satisfies delta*v*(1-v)=beta*lambda. In the
gamma < alpha case it lies strictly above alpha/(alpha+gamma) by
the decreasing quadratic on [1/2,1]. In the alpha <= gamma case
v > 1/2 suffices. Hence mu = gamma*v-alpha*(1-v) > 0 in both
branches, including equal coupling. The machine-checked theorem
upper_root proves these facts and the upper-root order against
every real root. No rounded square root is used.

## Explicit nonlinear shrinking box

The rest is (0,v,1-v). Write x=E-v, y=A-(1-v). Use

    b = 1/(2(1-v)) > 1
    d = min(1,(b-1)/2) > 0
    Rmax = min(v/4, (v-1/2)/(2b), mu/(2(alpha*b+gamma))) > 0
    s = min(mu/4, delta*v*(v-1/2)/8, eta*(b-1-d)/(2b)) > 0.

For 0 < R <= Rmax, set q(t)=R exp(-s t). The three margins
d*q-C, q^2-x^2, (b*q)^2-y^2 have strictly positive derivatives
at all their respective zero walls while all margins are nonnegative.
Cube invariance provides the lower bound C >= 0, including C=0.
Inside the box C <= d*q <= q and E >= v-q, so E > C;
the max in A' is therefore E-C throughout the inward-wall calculation.

- C' <= -(mu/2) C, using the upper bound on A and lower bound on E.
  At C=d*q the strict inward rate is at least (mu/2-s)d*q.
- E' = -delta*E*((1-A)*x+(1-v)*y), with E >= v/2.
  At x=q or x=-q the expression in parentheses has the sign of x
  and magnitude at least (v-1/2)q/2, since (1-v)b=1/2 and
  b*q <= (v-1/2)/2. This gives the strict inward squared-margin
  derivative for s <= delta*v*(v-1/2)/8.
- A' = eta*(C-x-y). At y=b*q it is <= -eta*(b-1-d)q;
  at y=-b*q it is >= eta*(b-1-d)q. The rate choice makes both
  squared-margin derivatives strictly inward.

Return.barrier3_closed_strict applies to the three differentiable
margins, including starts on a wall. This proof is nonlinear, rather
than an appeal to the sign of the spectrum.

For initial L1 distance D=|c|+|e-v|+|a-(1-v)| below r=d*Rmax,
choose R=D/d for D>0. Then c<=dR, |e-v|<=R, |a-(1-v)|<=bR.
The invariant shrinking box yields

    |C(t)| + |E(t)-v| + |A(t)-(1-v)|
      <= M D exp(-s t),    M=(d+1+b)/d.

For D=0, Threshold.paths_close with the constant rest path proves
identical forward values; no division by D. Existence follows from
Claim002.forward_exists. Any admissible half-line solution has a
full-derivative representative agreeing on the forward half-line;
Threshold.stays_cube supplies the cube bound without assuming it
after the initial time. All bounds transfer to the original path.

The constants r,M,s are fixed before the nearby initial state or
path is selected. They may deteriorate as the fold or transverse
zero is approached. No equality-force or parameter-uniform
decay estimate is asserted.

## Initial-state dependence and composite

For the same fixed subcritical force, the exact Asis start has
C=1 and every admissible path from it tends to Asis. Choose
c=min(r/2,1/2)>0 with E=v, A=1-v. This second start is in the
Vanature neighborhood; existence and convergence of every path
to upper Vanature follow from its exponential bound. Both starts
have positive C. This is a proof of initial-state dependence,
not a classification of every subcritical trajectory.

Claim002.claim002_theorem3 combines Asis local stability, strict
constant-force return, strong continuous moving-force return,
and (as the fourth conjunct) upper Vanature local stability plus
the distinct-outcome consequence. Each assertion retains its
own hypotheses. CLAIM-006's equality counterexample remains
unaffected. No other claim status, equations, solver, accepted
module or exception inventory is changed. Shared half-line
refactoring (Claude:R26-05) is deferred to avoid reopening
accepted evidence in this promotion.

## Verification and evidence boundaries

The candidate adds four public declarations and two private
wall/envelope lemmas; the new module is not imported by any
other module. Fresh pinned Lean 4.37.0 compilation of the eight unchanged
project dependencies and Claim002 passed, using the pinned Mathlib
cache. The actual Claim002 environment reconciliation passed: 15
owned constants (14 authored theorems: nine public and five private;
one definition), each within the admitted axiom policy, zero new
environment-only exceptions. The initial successful compilation generated
seven auxiliary simp lemmas from arithmetic tactics; explicit division
cancellation removed them without modifying any theorem statement or
relaxing the pinned environment inventory. Repository-wide CI and
independent examination are separate requirements. The rational
and numerical Python mirrors are not proofs, and do not establish
numerical integration error bounds. The near-threshold cases
test exact rational wall inequalities, not binary64 long-horizon
classification. Focused checks: 70 tests ran, 68 passed and two
expected renderer fixture skips; all eight Claim002 mirrors passed.
Static LINKS_ONLY_PASS with 88 reviewed declaration links. The full
local suite was not rerun; fresh GitHub CI is required.

- Formal: proposed FORMALLY VERIFIED for the four ledger assertions,
  contingent on the fresh kernel/axiom/CI/review/maintainer gates.
- Empirical: applicability to people, language and AI remains
  unestablished.
- Canonical inclusion: no new canonical expansion is decided here.
- Originality: unassessed. The shrinking-box technique is a
  mathematical comparison method, not an originality determination.

Persistent Eclipse claims, complete basin classification, critical
equality and coupled-cell dynamics remain separate investigations.
