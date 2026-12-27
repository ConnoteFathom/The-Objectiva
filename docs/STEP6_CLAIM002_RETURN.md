# Step 6.5a — CLAIM-002: rest, local Asis stability and strict return

Review condition: EXPOSED. Accepted baseline:
`4957a310d30bbac3e542c09be50b553def18ad8a` (PRs #293 and #292 merged).
This is a partial construction, not a fourth formal promotion. CLAIM-002
retains its published four-assertion scope and PROPOSED status.

## Exact forward class and nonvacuity

The paper's three scalar differential equations and six initial cube
bounds are unchanged. The new isolated `Claim002` root imports Threshold
and Settle, rather than importing a claim-specific downstream module into
any existing source. Its ForwardPath is the same half-line derivative
predicate used in Step 6.4, with the existing proposition-valued instance
named privately. ForwardPath and the left-linear representative construction
are local to this module; shared extraction is a possible separate
maintenance change. No previously accepted module is edited.

`forward_exists` composes PathExists.path_exists_moving with the
one-sided derivative class. Two private lemmas extend each arbitrary
forward representative linearly to the left of zero and convert the
three derivative equations. The extensions agree pointwise at all
forward times. They need not obey the equations at negative times.
All convergence and distance conclusions are transferred back to the
original functions. Universal conclusions do not assume later cube
membership; positivity of rates and force gives cube invariance.

## Item 1 — actual nonlinear exponential stability of Asis

For positive rates and constant force lambda > 0, write L = beta*lambda.
The rest (1,0,1) is checked directly. Let

- m = min(1/2, L/(2 delta)),
- u = min(1/4, alpha/(8 gamma)),
- g = L - delta m > 0,
- K = 2 gamma/g > 0,
- r = min(1/2, u, m) > 0,
- s = min(alpha(1-m)/2, g/2, eta) > 0,
- M = max(1,K)/min(1,K).

In the cube, a start whose L1 distance d0 from Asis is strictly less
than r satisfies the strict start and inward-room conditions in
Settle.settles_back_full with C floor 1/2, E cap u, A floor 1-m.
Its weighted error W = (1-C) + K E + (1-A) obeys

    W(t) <= W(0) exp(-s t).

The weights bound ordinary L1 distance on the cube from both sides.
Thus for every such forward solution,

    |C(t)-1| + |E(t)| + |A(t)-1| <= M d0 exp(-s t).

The constants depend only on rates and force, not on the chosen start
or trajectory. Existence is explicit. This is a relative local
exponential stability estimate in the cube, stronger than reporting
negative eigenvalues and different from a global uniform rate bound.
L1 is equivalent to the maximum and Euclidean norms in three dimensions.

## Item 2 — strict constant supercritical return

For positive alpha, beta, gamma, delta the paper's exact critical force
is delta*alpha*gamma/(beta*(alpha+gamma)^2) when gamma < alpha, and
delta/(4 beta) otherwise. The theorem above_critical_inequalities checks
both branches by exact real algebra. It derives positivity of L, the
strict inequality delta alpha gamma < L(alpha+gamma)^2 and, when
alpha <= gamma, delta < 4 L.

For every cube start with c > 0, supercritical_return provides existence
and establishes convergence of every forward path to (1,0,1).
It composes Return.global_between with Threshold.home_of_W, which uses
the field equations to recover E -> 0 even when the weight K in the
eventual decay certificate is zero. No conclusion at equality is added.

## Item 3 — continuous moving force

Assume lambda is continuous on the forward half-line, lambda(t) >=
lambda0 there, and beta lambda0 > delta/4. moving_force_return provides
existence and universal return for positive-C cube starts. Extend only
the force representative by lambda(max(t,0)); this makes the all-real
continuity and lower-bound premises of Return.global_quarter_t available.
The separate bound on E, cube invariance and Threshold.tendsto_of_exp
give E -> 0. Return.external_decay supplies the other limits. The
original force need not be defined or satisfy the ODE at negative times.
No bound from above, monotonicity or rate of change of force is required.

## Remaining boundary

The fourth assertion (relative local exponential stability of the upper
Vanature equilibrium in both coupling regimes) remains to be constructed
and examined. No general subcritical convergence, additional equilibria
classification or critical-equality assertion is promoted by this
partial result. The existing claim record is not narrowed to qualify it
for promotion. Empirical applicability and originality remain unestablished.

The accepted Step 6.4 addendum's CI citation is recorded in CLAIM-001.
Claude:R25-03 and Astra's supplementary splitVerdict remain separate
follow-up obligations. No newly constructed result for them is claimed.

## Verification candidate

Pinned Lean 4.37.0 and Mathlib 4.37.0. Fresh local compilation of the
project dependencies (Return, PathExists, Settle, Timescales, Cycles,
Transition, Lasting, Threshold) and Claim002 passed. The actual new
module's environment contains eight authored theorems (five public,
three private) and one definition, all using only the admitted axiom
policy. No new environment-only exceptions; the explicit empty root
registration leaves all 503 previous names unchanged.

The five numerical/rational mirrors exercise selected cases only.
They do not prove the quantified result or enclose numerical errors.
Full repository CI and independent examination remain required.

Focused verification: 67 tests ran, 65 passed and two expected renderer
fixture integration skips. Static LINKS_ONLY_PASS (84 reviewed links).
Full local suite not rerun; fresh GitHub CI required.
