# Step 6.4 — CLAIM-001: fixed-profile realization and full Theorem 2

**Builder:** Sol. **Date:** 2026-12-26 ET. **Review condition:** EXPOSED.

**Accepted base:** `a4cba49fea7330236813ecae2c0054cc4e85ccea`. CLAIM-006
and CLAIM-004 are accepted; PRs #289 and #288 are merged. The CLAIM-004
ledger and index evidence citations are closed in this submission as
bookkeeping only, not a new mathematical result or status decision.

The proposed third promotion concerns the original [CLAIM-001](../claims/CLAIM-001.md)
(The Exonegalysis, Step 2, Theorem 2, PDF pp. 7–8; Step 1 §4). No equations,
numerical engine, paper, canonical definition or empirical claim changes.

## 1. Exact target

Start one uncoupled cell at (c,e,a) in [0,1]³ with c>0, with positive
parameters and continuous nonnegative forward force. The combined theorem
actually needs α,η>0, γ,δ≥0 and βλ≥0; the published positive parameters
imply these. A forward solution satisfies the three derivative equations
within [0,∞) including a right derivative at zero. No negative-time
equation, subsequent cube membership or upper bound on the force is
assumed.

Fix a probability measure ν on a measurable space Ω, and a measurable
pointwise nonnegative real-valued profile φ with integral one. Write
cₜ(x)=C(t)φ(x), eₜ(x)=E(t)φ(x), and Sφ={x:φ(x)>0}. This is a specified
pointwise representative rather than an equivalence class modulo null
sets. Step 1 §4 calls this strict-positive set the support; it is not a
topological closure or an essential support.

The statement covers all three parts of Theorem 2:
- **(a)** Every such path has C(t)>0 at each finite t≥0; the pointwise
  internal support is exactly Sφ and is nonempty, so the zero internal
  density is excluded at every finite time.
- **(b)** If E(t) tends to zero, then the triple tends to (1,0,1).
  The internal density tends to φ and the external density to zero,
  pointwise and in L1. The supports of the specified limit densities
  are Sφ and the empty set. The limiting verdict is t on Sφ and n
  elsewhere; no point is knotted.
- **(c)** Failure to converge to (1,0,1) implies E does not tend to zero.
  In particular, if C tends to zero then E does not tend to zero.
  Neither statement requires E to have a positive limit.

The combined theorem includes an existential forward-path witness as well
as the universal conclusion. It does not assert that E tends to zero from
every initial state, even when λ tends to zero.

## 2. Kernel construction

Three new public theorems are added at the end of Threshold.lean.

1. `fixed_profile_realization`: from the measurable normalized profile
   obtain integrability (the totalized Bochner integral is zero if not
   integrable), a measurable strict-positive support of positive measure,
   integrability of all scalar multiples and the exact integral identities
   ∫rφ=r and ∫|rφ−sφ|=|r−s|. A strictly positive multiplier preserves
   the strict-positive support exactly, and the zero multiplier gives an
   empty support. The identity is about actual integrals on the given
   measure, not on sampled grid points.
2. `external_decay_halfline`: reuse Return.external_decay (Step 4.2)
   for representatives extended linearly to the left using their
   initial slopes. As in Return.walls_halfline, glue the coordinate
   within-derivatives at zero, and extend the force by λ(max(t,0)).
   The auxiliary paths do not solve the system before zero. Agreement
   for nonnegative times implies eventual equality at atTop, so the
   coordinate limits transfer to the original paths.
3. `external_decay_claim001`: compose the fixed profile, half-line
   scalar result and PathExists.path_exists_moving, with the latter's
   full derivative witness converted to the within-derivative class
   `ForwardPath`. The vector-field definitions are definitionally equal.
   Positivity is used for support at each time. The two integral
   distances converge to zero by the exact distance identity and the
   scalar limits, and pointwise convergence follows by multiplication
   by the fixed finite profile value. Logic.knot_regions supplies the
   actual Belnap verdict at the limiting supports: true only on Sφ,
   neither elsewhere. Product convergence and its contrapositive are
   in the combined theorem statement, as is the particular C→0 case.

No limit of the parameter λ(t), decay rate or integrability of E over time
is needed. A nonempty Sφ may include null points; L1 equality cannot
recover them. The limiting support statement must not be read as
convergence of finite-time support sets. Finite positive E and E=0 in the
limit can give different supports, however small E already is.

## 3. Verification and independent examination

- Local Lean 4.37.0 compilation of Threshold and its dependencies from
  current project source, using the available Mathlib cache (not a fresh
  pinned Mathlib checkout or repository-wide build).
- Actual Threshold environment query and reconciliation PASS: 61
  constants, 46 authored theorems, 10 expected environment-only
  theorems, no unexpected or missing exceptions. All three new
  declarations and their @proves references pass, with only propext,
  Classical.choice and Quot.sound. The pinned environment inventory
  is unchanged. Earlier local proof elaboration generated extra
  simplifier lemmas; the final proof uses the existing knot theorem
  and an explicit decision equality instead of relaxing the audit.
- Three new annotated tests: exact Fraction normalization, mass and L1
  distance identities, pointwise versus almost-everywhere support with a
  null point, sub-display-floor positive mass, a logistic analytic
  special case and finite forward numerical regression, and the actual
  Python knot verdict. These are mirrors, not integration-error bounds
  or formal proof of a limit.
- Focused tests including coverage: 7/7 PASS. Source/theorem links and
  actual annotation discovery are checked separately from execution.
  Static verification LINKS_ONLY_PASS: 78 declaration links, 1,047
  annotation references and 368 annotated methods. The full local
  suite has been started; full fresh GitHub CI remains required.

**Astra:** challenge nonvacuity, endpoint representation, profile normalization,
null-point support, the literal limit-density meaning, the conditional
premise and the contrapositive; independently compile and reconcile.

**Claude:** compare all parts with the actual published Theorem 2 and
Step 1 §4; examine measure-theory hypotheses, exact integral identities,
the PathExists/Return definition conversions and the Logic verdict.

**Gemini:** examine the separation between pointwise support, L1,
scalar modeling, numerical displays and empirical meaning. Do not
promote empirical applicability, originality or a philosophical claim.

| Evidence lane | Candidate disposition |
| --- | --- |
| Formal | FORMALLY VERIFIED proposed for the precise original single-cell theorem only after fresh repository CORE_PASS, full test CI, rendered links, independent reviews and maintainer acceptance. |
| Empirical | Unestablished for the framework; not inferred from this result. |
| Canonical | Already a published theorem. No change to the paper or canonical definitions. |
| Originality | Unassessed; normalized scalar multiples, positive invariance and ordinary differential comparison are standard mathematical tools. |

The separate λ→0 versus E→0 counterexample, moving-force verdict
composition, broader uniqueness, multi-cell/coupled extensions and
empirical measurement remain separate tasks.
