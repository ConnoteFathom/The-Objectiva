# CLAIM-001 — Non-erasure and resolution under external decay

- Claim ID: CLAIM-001
- Source/version: [The Exonegalysis, untypeset December 2026 revised paper](https://github.com/ConnoteFathom/The-Objectiva/blob/0435397d9a070a09b74ababc80eb0126ba65e53d/docs/files/the-exonegalysis.pdf), Step 2, Theorem 2, PDF pp. 7–8; Steps 1 §4 and 3 §I; [papers DOI](https://doi.org/10.5281/zenodo.25364336).
- Paper identity: Git blob `327ead407623296f28d448b8ceac5f4084cfc884`; archive version DOI unverified (see [provenance](README.md#source-provenance-and-review-snapshots)).
- In the first version: unassessed; pre-Lean edition not compared.
- Claim type: Mathematical theorem (ODE and scalar-to-density interpretation).
- Status: FORMALLY VERIFIED within stated assumptions at the accepted Step 6.4 evidence revision; the leaf-module migration was revalidated in the accepted Step 6.4 addendum.
- Author of record / date: GPT-6.2 Sol, 2026-12-19.
- Reviews / date: [Claude ledger review](../reviews/2026-12-20-claude-review-2.md) (claude:R2-01–R2-06); [Gemini](../reviews/2026-12-19-gemini-review-1.md) (gemini:CLAIM-001, section heading); [Astra](../reviews/2026-12-19-astra-review-1.md) (astra:R1-02, astra:R1-06). All examined `6e175f051b49924589be4d1ca34323abc86251bb`; reconciliations at `1141c291574d16c4ce4bdbea82fa17e3890168cc`. (2026-12-19 ET). Step 1 reviews: [Claude R3](../reviews/2026-12-20-claude-review-3.md), [Gemini review 2](../reviews/2026-12-19-gemini-review-2.md) at `68119c2ec9aa02dd5a92b164ae365e1ee60c1252` (2026-12-19 ET); Astra's S1-01/S1-02 review and reconciliation relayed by maintainer.
- Author's exposure: EXPOSED (initial record: claude:R1-01–R1-05, as summarized by the maintainer, including suggested claim selection; this revision: Claude R2, Gemini and Astra Round 1 reviews and reconciliation). Addendum: EXPOSED (Step 1 reviews and reconciliations).
- Formal verification status: The scalar parts (a), (b), (c) passed Step 4.2 Lean compilation and axiom audits at `aea55f7dc8636350048997c97b49e669236f7687`; PR #265 accepted. Step 6.4 at `4188a334242c2192fc498bb8b25799c68e559e5d` supplies the fixed-profile mass and L1 identities, half-line scalar theorem and combined existence/every-path theorem. [Lean run 52020262668](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52020262668) returned CORE_PASS; independent reviews and maintainer acceptance followed (review records PR #291 merged at `2cf661f74a1fc06e7c244a66b7093cf7bb6e1ce8`; promotion PR #290 merged at `a9c15bb9042642db56de2ac23cbbe7f87f2ea730`). The declarations use the accepted leaf-module names below. [Lean run 52026180564](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52026180564) at `23c28bdfbe29e2dec6c4168cedadba925976dad6` returned CORE_PASS; the migration and supplementary example were independently approved (PR #293 reviews) and merged (PR #292 at `4957a310d30bbac3e542c09be50b553def18ad8a`). See [Step 6.4 addendum](../docs/STEP6_CLAIM001_KNOT.md).
- Empirical status: Human applicability unestablished; the claim is a mathematical implication about stipulated dynamics.
- Originality: Unassessed.
- Canonical inclusion / maintainer decision: Published result; initial ledger merged in PR 240. Step 1 revision merged in PR 244. Step 1 addendum merged in PR 247. Step 6.4 formal promotion accepted by the maintainer, not an empirical or canonical expansion. The accepted addendum preserves the statement in a leaf module and proves a supplementary example.
- Correspondence level: Not applicable to the mathematical claim.

## Claim statement (paraphrase)

In the scalar realization, if C(0) > 0:

- (a) At every finite time t ≥ 0, C(t) > 0. With the specified fixed density profile, the internal support stays Sφ, so finite-time Vanature does not occur.
- (b) If E(t) → 0, then (C(t), E(t), A(t)) → (1, 0, 1), called Asis. In the density realization the limiting external density is zero and the internal support remains Sφ, with the asserted verdict [Sφ].
- (c) Failure to converge to Asis implies E(t) does not tend to zero; in particular this is required if C(t) → 0.

## Definitions and assumptions

One uncoupled cell; positive α, β, γ, δ, η; initial state in [0,1]³;
continuous nonnegative external force λ(t); the three ODEs in
[CLAIM-004](CLAIM-004.md). For the set-level statement, the paper fixes
a pointwise nonnegative, real-valued, measurable normalized profile φ on a probability-measured Ω (∫φ dν = 1), with
cₜ = C(t)φ, eₜ = E(t)φ and Sφ = {x : φ(x) > 0}.
The exact forward path satisfies the component derivatives within [0,∞) at every forward time (a right derivative at zero). Part (b) requires external **activation** E → 0 as a premise. It does not follow for arbitrary force from Theorem 2 alone.

## Evidence

- Paper: C′ = Cg(t), with bounded g = αA(1−C)−γE, yields
  C(t) = C(0) exp(∫₀ᵗ g(s) ds). For (b), the A equation gives A → 1;
  w = 1/C−1 obeys w′ = −(αA−γE)w + γE. Its damping tends to α > 0
  and its input tends to zero. Part (c) follows from (b).
- Python: [dynamics.py](../objectiva/dynamics.py) `rhs`, `simulate`;
  [test_lean.py](../tests/test_lean.py) `Return.test_global_quarter`,
  `Return.test_global_quarter_moving_force`. These exercise selected paths,
  not every continuous force or limiting set.

## Formal mapping

| Claim part | Lean declaration | Hypotheses relative to claim | What is established / what is not covered |
| --- | --- | --- | --- |
| (a) Constant-force finite-time positivity | [`Return.c_pos`](../lean/Return.lean#L1375) | Stronger: constant force | Direct scalar positivity in that case; no density-support statement. |
| (a) Moving-force scalar positivity | [`Return.stays_pos_upto`](../lean/Return.lean#L800), [`Return.walls_t`](../lean/Return.lean#L1553) | Different (general differential inequality and cube bounds) | On the cube, C′ ≥ −γC supplies the lemma's inequality, k = −γ. Instantiate and compose; general existence is tracked in CLAIM-004. |
| (b) Convergence of C under external decay | [`Return.resolve`](../lean/Return.lean#L1696) | Stronger: E ≤ B exp(−rt), fixed room/box and positive lower C at start | Exponential bound for 1−C under those hypotheses; does not cover arbitrary E → 0. |
| (b) Sufficient moving force | [`Return.global_quarter_t`](../lean/Return.lean#L1776) | Stronger force bound, different route | All three coordinate decay estimates with βλ₀ > δ/4. Not Theorem 2's general premise. |
| (b) Rate-free scalar comparison (Step 4.2 verified) | [`Return.vanishing_input`](../lean/Return.lean#L2861) | Nonnegative scalar, positive damping, input tending to zero, eventual differential inequality | Convergence to zero without a decay-rate or integrability assumption. |
| (a) Finite-time scalar positivity in cube (verified at aea55f7) | [`Return.c_pos_cube`](../lean/Return.lean#L2900) | Given cube-valued path and C equation; α, γ ≥ 0 | Finite-time proof of C(t) > 0 at every finite t≥0. |
| (b) A convergence (verified at aea55f7) | [`Return.a_of_external_decay`](../lean/Return.lean#L2914) | Given cube-valued path, η > 0 and E → 0 | A → 1 via vanishing input, independent of the C or E equation. |
| (b) Coordinate convergence (verified at aea55f7) | [`Return.resolve_external_decay_cube`](../lean/Return.lean#L2936) | Given cube path, C and A equations, α,η > 0, γ ≥ 0, C(0)>0 and E → 0 | C → 1, E → 0, A → 1, using reciprocal coordinate 1/C − 1. |
| (a), (b), (c) Combined scalar result (verified at aea55f7) | [`Return.external_decay`](../lean/Return.lean#L2994) | All three equations from 0 with full derivatives; cube start, C(0)>0, force continuous on [0,∞), βλ(t) ≥ 0, α,η > 0 and γ ≥ 0 | Extends force constantly left of 0, composes universal cube bounds, positivity, convergence under E → 0 and its contrapositive. No limit of λ is assumed. No support result. |
| Fixed-profile realization | [`Claim001.fixed_profile_realization`](../lean/Claim001.lean#L15) | Fixed measurable nonnegative real profile on a probability space, integral one | Integrability, positive-measure strict-positive support, exact mass and L1 distance identities, preservation of pointwise support at positive scale and empty support at zero. L1 equivalence alone does not determine pointwise support. |
| (a), (b) half-line scalar result | [`Claim001.external_decay_halfline`](../lean/Claim001.lean#L54) | Exact forward derivative class including right derivative at zero; same initial bounds and force hypotheses | Removes the two-sided derivative representation requirement at zero by linear left extension. |
| (a), (b), (c) full published single-cell claim (Step 6.4) | [`Claim001.external_decay_claim001`](../lean/Claim001.lean#L159) | All paper assumptions (weaker sign premises γ,δ≥0 and βλ≥0); fixed normalized profile; positive initial C | Existence and every-path non-erasure, fixed internal support and nonempty support at every finite time, conditional product-space limit, pointwise and L1 density convergence, limiting supports (Sφ,∅), actual Logic.kop verdict t on Sφ and n elsewhere; literal contrapositive and the consequence for C→0. |
| Supplementary counterexample (Astra:S6.4-01) | [`Claim001.knots_persist_until_limit`](../lean/Claim001.lean#L242) | One trajectory with all rates 1, constant force 2, start (1,1,1), profile 1 on a probability space | Asis limit with both supports positive and knot verdict at every finite time, while evaluating the exact limiting densities gives true-only. Not an empirical assertion. |

## Round 1 findings and obligations

- astra:R1-02 gives an admissible example with all constants one, λ(t)=1/(1+t), and start (1,1/4,1); E(t)=1/[4(1+t)] cannot satisfy an eventual exponential upper bound. This separates proof hypotheses; it does not refute (b). Its comparison argument via the A filter and w is a target for formalization.
- astra:R1-06: a positive exact C can round to 0.0 in a returned trajectory. The resumed run then follows the invariant zero face. Sol reproduced the uninterrupted (1,0,1) versus restarted (0,0,1) result. Track checkpoint recoverability as an implementation obligation, not a counterexample to (a).

## Step 4.2 boundary: external force is not external activation

Astra:S4.2-01 (and Claude's correction) identified a mistaken premise in
Sol's proposed handoff: λ(t) → 0 is **not** E(t) → 0. The original claim
only assumes the latter. See the independent analytical counterexample
in [Step 4.2 construction notes](../docs/STEP4_EXTERNAL_DECAY.md#boundary-result-astras42-01).
The counterexample is not a counterexample to Theorem 2(b); its mechanical
verification remains open.

## Correspondence evidence

Not applicable. The density support claim is internal to the mathematical
realization; application to a person's awareness would be a separate claim.

## Competing frameworks / prior art

Scalar multiplicative ODE positivity and linear stability with
asymptotically vanishing forcing are standard reasoning tools.
The contribution beyond these tools has not been assessed.

Gemini identifies persistence literature (Smith and Thieme, 2011), asymptotically autonomous systems (Markus and Thieme), and input-to-state stability (Sontag). See [Gemini's CLAIM-001 discussion](../reviews/2026-12-19-gemini-review-1.md#claim-001--non-erasure-and-resolution-under-external-decay). Finite-time positivity is not psychological permanence.
These are reviewer-supplied prior-art leads, not independently verified bibliographic comparisons or established novelty.

## Objections / conditions of correction

A finite-time zero from an admissible positive initial state in the exact
model, or an admissible path with E → 0 that fails to approach Asis,
would defeat the corresponding scalar assertion. A floating-point zero
alone is insufficient. The set statement concerns support of the limiting
density; finite-time supports of eₜ need not become empty before the limit.

## Outstanding work

Step 4.2 covers scalar cube bounds, finite positivity, arbitrary vanishing-input
convergence and contraposition. Step 6.4 verifies fixed-profile correspondence
and the exact half-line solution class. The leaf-module migration passed fresh revalidation. Preserve the force-decay
boundary and its separate open mechanical verification. Checkpoint corrections
are accepted in Step 3 and the scoped historical numerical rerun in Step 5.2.
Any empirical interpretation needs separate operational definitions.

## Revision history

2026-12-19 — Initial paper-based record (PR 240, since merged).

2026-12-19 — Step 1 proposed documentation revision: provenance, review
references and exact-scope formal mapping; no change to the claim statement
or its status (PR 244, since merged).

2026-12-19 — Maintainer-approved Step 1 reconciliation addendum proposal; review references and agreed refinements. Canonical status unchanged, merge pending.

2026-12-20 — Step 4.2 construction candidate: original E → 0 premise restored after Astra and Claude corrected the proposed handoff; candidate scalar proof and boundary result documented. No canonical status or empirical status change.

2026-12-22 — Evidence reconciliation (Step 4.5): Step 4.2 scalar, PR #265, pinned `aea55f7dc8636350048997c97b49e669236f7687`, [Lean verification run 50717184906](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/50717184906): 5 new declarations accepted in the scoped construction. The previously pending evidence is recorded as passed; canonical PROPOSED status, empirical status and originality are unchanged.


2026-12-26 — Step 6.4 candidate: the exact fixed-profile realization,
half-line scalar argument, existential witness and universal complete
Theorem 2 submitted for formal promotion. No rate, force limit or
spatially varying profile assumption added. Empirical applicability and
originality remain unestablished.

2026-12-26 — Step 6.4 addendum accepted: preserve the accepted mathematical statement in a leaf module and formalize Astra:S6.4-01. No further claim promotion or empirical interpretation.

Claude:R25-03 and Astra's splitVerdict are preserved as follow-up proof obligations: universal finite-time E positivity when E(0)>0 under the admissible continuous-force equations, strict-positive profile verdicts with C(0)>0, and the explicit absence of an eventual True-only verdict for the particular resolving example. The latter concerns the verdict of limiting densities, not a universal claim about all trajectories.
