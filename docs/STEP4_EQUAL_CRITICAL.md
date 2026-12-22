# Step 4.4 — At the equal-coupling critical force

December 21, 2026. Maintainer-authorized construction; review condition EXPOSED.
Accepted base: `115265185fd775e57207860bf79777403723d645`.
All six new Lean declarations in Threshold.lean are proof candidates until
the pinned Lean build, axiom queries and independent reviews pass.

## Exact spectrum and nonlinear example

At α=γ, βλ=δ/4, V=(0,1/2,1/2) is a rest of the uncoupled system.
Transition.letgo_charpoly specializes to

    det(J−zI) = −z²(z+δ/4+η).

When δ,η>0 this has a double zero and a strictly negative remaining
root. A spectral factor alone does not decide nonlinear stability.

Fix the positive parameters (α,β,γ,δ,η)=(8,1,8,4,1), with λ=1=λc.
For every s≥0 let q(t)=1/(10+4(t+s)). Two forward paths start at

    return:     (q(0)², 1/2−q(0), 1/2+q(0))
    non-return: (q(0)², 1/2+q(0), 1/2−q(0)).

These are cube-valued starts with C>0 and the same C coordinate. They
approach V as s→∞ by the explicit formula for q(0).
The candidate proves the first path converges to Asis (1,0,1),
while the second has C→0. It uses existing global path existence and
cube-invariance theorems. It neither claims that every non-return path
converges to V, nor proves a full local phase portrait or normal form.

## Non-return construction

The shifted Step 4.3 region C≤q², E≥1/2+q, A≤1/2−q has the
same E and A wall inequalities as before, independent of the
C-equation constants. Here

    C′≤8(A−E)C≤−16q C.

At C=q² this is strictly below (q²)′=−8q³.
The closed-start barrier handles all simultaneous initial contacts.
Finite-time positivity and C≤q² imply C→0, without an exact decay
law or a claim about the limiting E and A.

## Return construction

Let q0=q(0), e=1/2−q0, m=e+q0²/2, r=q0²/4, x=exp(−rt).
The two inward walls are E≤e x and A≥1−m x. Because e≤1/2
and 0<x≤1,

    x(1−ex) ≤ 1−e.

At the E wall E′≤E(−1+4mx(1−ex))<−rE, using
r<1−4m(1−e). At the A wall A′≥(m−e)x>rmx,
using max(E−C,0)≤E in the cube and rm<m−e.
Both scalar parameter inequalities hold for 0<q0≤1/10.
The closed-start barrier, with a third constant positive margin,
gives E≤e exp(−rt). Step 4.2's general external-activation
decay theorem then gives Asis.

The pair provides a nonlinear distinction at the very same critical
force and constants. In particular the returning family provides
arbitrarily near starts that subsequently leave any sufficiently
small fixed neighborhood of V, so linear neutrality is not a
guarantee of Lyapunov stability at this parameter point. This last
interpretation is an analytical consequence, not a separately
encoded Lyapunov-stability theorem.

## Evidence boundaries

- Exact rational wall and determinant checks plus sampled numerical
  integrations are regression mirrors, not theorems or validation of
  infinite-time dynamics. The simulation code is unchanged.
- Six candidates are mapped individually to CLAIM-003 and included
  in the reviewed declaration inventory. Kernel acceptance and axiom
  reports are outstanding at submission.
- The published strict-force claim and its canonical status are
  unchanged. CLAIM-006 remains restricted to its distinct α<γ case.
- The full double-zero nonlinear classification (including other equal
  parameter values), normal form, basin boundary and numerical
  stability issue Astra:R1-07 remain open. No empirical or originality
  claim is strengthened.

## Step 4.4 review and proposed addendum

December 21, 2026. PR #269 was accepted at candidate
`65c32ffbc21198d89e6d46c488326cc4823365c8` after independent approvals
from Astra, Claude and Gemini; GitHub Lean CORE_PASS and full Python
789/789. Reviews #270 merged first. Accepted main base:
`105e088e5612828759141cb0ac73dde787c1d417`.

The following six declarations are new **proof candidates**; their
kernel compilation and axiom reports remain pending at submission.

### Defective zero and fixed-point instability

At any equal-coupling critical rest with δ,η>0 the complex kernel of J
is exactly { k(0,1,−1) : k ∈ ℂ }. Indeed the second row forces
v_E+v_A=0 and the third forces v_C=0. Together with the prior
characteristic factor the explicit kernel is a geometric multiplicity
one result, so zero is defective. `equal_critical_kernel` targets
this exact eigenspace rather than relying on numerical eigenvalues.

For the fixed example (8,1,8,4,1) and λ=1, choose s=1/ε for any ε>0.
Then q_s(0)<ε and q_s(0)²≤q_s(0), so the returning start lies within
ε of the critical Vanature rest in each coordinate. Its forward path
stays in the cube and C tends to 1; some finite t≥0 has C>1/2.
Thus the rest is Lyapunov unstable relative to the cube in the coordinate
maximum norm. `equal_critical_unstable` states the explicit equilibrium,
neighborhood, existence, confinement and escape quantifiers. Norm
equivalence in finite dimensions gives the usual metric interpretation;
no whole phase portrait follows.

### Astra:S4.4-01 — quartic upper bound

In the non-return region C′≤−16q_s C. With d(t)=10+4(t+s),
d q_s=1 and d′=4, so

    (C d⁴)′ = C′ d⁴ + 16 C d³ ≤ 0.

At time zero C d⁴=(10+4s)². Finite positivity and the comparison
therefore give

    0 < C(t) ≤ (10+4s)²/(10+4(t+s))⁴.

For each fixed finite s this implies O(t⁻⁴), not a matching lower
bound, exact asymptotic equivalent, or uniform rate over shifts.
`equal_critical_quartic` formalizes the inequality directly.

### Astra:S4.4-02 — full non-return destination

Astra derived H=E+1−A and H′=−C−4(1−A)(E−1/2)². Instead of first
proving existence of H's limit and then solving the forced linear
equation, the proposed addendum uses a strengthened dissipation
function (Sol's alternate construction). Write x=E−1/2, y=1/2−A,
V=x+y+y²=H−1+y². In the verified region x,y≥0, y≤1/2, C≥0 and E≥C.
The equations give

    y′ = x−y−C,
    V′ = −C−4(1−A)x²+2y(x−y−C)
       ≤ −x²−y² ≤ −V²/8.

The first inequality uses 1−A≥1/2 and 2xy≤x²+y². The second
uses 0≤V≤2(x+y) and (x+y)²≤2(x²+y²). Also x,y≤V.

For any ε>0 the square decay inequality implies
V′≤−(ε/8)(V−ε/2), by completing a square. Apply Return.decay
to V−ε/2 and then Return.eventually_below. Since ε is arbitrary,
V→0; hence E,A→1/2. Together with the already verified C→0,
the full non-return family converges to (0,1/2,1/2).

The candidates `equal_critical_dissipation`,
`equal_critical_square_decay` and `equal_critical_vanature` separate
the algebra, scalar comparison, and path-specific conclusion. This
alternative proves the same limit as Astra's proposal, without
assuming a rate for E or A or an exact asymptotic equivalent.

The paired family now has two fully identified proposed limits.
The original Step 4.4 result is not altered. All four new substantive
assertions await kernel acceptance, axiom audits and independent
review. The exact rational checks and finite simulations are mirrors
only. The general normal form, basin classification, Astra:R1-07,
empirical warrant and originality remain open; no engine behavior or
canonical claim status changes.

## Accepted addendum verification

PR #271 at `7739bc48bf3d5da50c5e40e4b9f1034ca0a4010c` (one derivative elaboration correction to 65a2554) passed [Lean CORE_PASS](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/50946984215) and [793/793 Python tests](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/50946984198). Astra independently compiled all six new declarations and reported only propext, Classical.choice, Quot.sound; Claude and Gemini approved. Review records PR #272 merged first; the maintainer merged PR #271 at d5a3d1bf259319bd023cff9d48d739778793eab2. The pending-at-submission wording above describes the historical submission, not the accepted result. See [Step 4.4c](STEP4_CRITICAL_ASYMPTOTICS.md) for the separate exact asymptotic investigation.
