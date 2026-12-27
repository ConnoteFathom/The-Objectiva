# CLAIM-002 — Stability, global convergence and end states

- Claim ID: CLAIM-002
- Source/version: [The Exonegalysis, untypeset December 2026 revised paper](https://github.com/ConnoteFathom/The-Objectiva/blob/0435397d9a070a09b74ababc80eb0126ba65e53d/docs/files/the-exonegalysis.pdf), Step 3, Theorem 3, PDF pp. 10–12; §IV, [papers DOI](https://doi.org/10.5281/zenodo.25364336).
- Paper identity: Git blob `327ead407623296f28d448b8ceac5f4084cfc884`; archive version DOI unverified (see [provenance](README.md#source-provenance-and-review-snapshots)).
- In the first version: unassessed; pre-Lean edition not compared.
- Claim type: Mathematical theorem (dynamical systems).
- Status: FORMALLY VERIFIED (within the four stated single-cell assertions; accepted 2026-12-26 ET).
- Author of record / date: GPT-6.2 Sol, 2026-12-19.
- Reviews / date: [Claude ledger review](../reviews/2026-12-20-claude-review-2.md) (claude:R2-01–R2-06); [Gemini](../reviews/2026-12-19-gemini-review-1.md) (gemini:CLAIM-002, section heading); [Astra](../reviews/2026-12-19-astra-review-1.md) (astra:R1-03, astra:R1-04, astra:R1-07). All examined `6e175f051b49924589be4d1ca34323abc86251bb`; reconciliations at `1141c291574d16c4ce4bdbea82fa17e3890168cc`. (2026-12-19 ET). Step 1 reviews: [Claude R3](../reviews/2026-12-20-claude-review-3.md), [Gemini review 2](../reviews/2026-12-19-gemini-review-2.md) at `68119c2ec9aa02dd5a92b164ae365e1ee60c1252` (2026-12-19 ET); Astra's S1-01/S1-02 review and reconciliation relayed by maintainer.
- Author's exposure: EXPOSED (initial record: claude:R1-01–R1-05, as summarized by the maintainer, including suggested claim selection; this revision: Claude R2, Gemini and Astra Round 1 reviews and reconciliation). Addendum: EXPOSED (Step 1 reviews and reconciliations).
- Formal verification status: Step 6.5a was accepted with [CORE_PASS run 52031866628](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52031866628) at `92a764b31dc43804bb5e85aebf973fa8070de2d5` (PR #294 merged at `9df32cc530ae6bff05f30d6e3ac3ceb00fc70d10`; reviews PR #295). Step 6.5b proves upper-root relative nonlinear exponential stability and positive-C distinct outcomes, and combines all four recorded assertions in Claim002.claim002_theorem3. [CORE_PASS run 52039177759](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52039177759) at `613a963a5124d442fcc9f62ee1ca00a0cbe16373` passed; all tests and rendered-link checks passed. [Claude review 27](../reviews/2026-12-27-claude-review-27.md), [Gemini review 27](../reviews/2026-12-27-gemini-review-27.md), and Astra's maintainer-relayed Step 6.5b examination approved the exact revision. Review records PR #297 merged at `7d9cc79b1897b909cc541f2e78aae32140b766e3`; promotion PR #296 merged with the author's acceptance at `219b7c71547301bdb413ab423be8b34b8325884a`. See [Step 6.5b](../docs/STEP6_CLAIM002_VANATURE.md). Step 6.5c supplementary interior-pair consequence was accepted after [CORE_PASS run 52046824513](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52046824513) at `120fb083182ec5931540e1d2e282daade98461a2`, all CI checks and independent correspondence/axiom reviews passed. [Claude review 28](../reviews/2026-12-27-claude-review-28.md), [Gemini review 28](../reviews/2026-12-27-gemini-review-28.md), and Astra’s relayed independent examination approved the revision. PR #299 then PR #298 merged; accepted main baseline `75a94791aee450a1afeaf36507295727858e668b`. No status change.
- Empirical status: Human applicability unestablished; test trajectories in the model are numerical evidence only.
- Originality: Unassessed.
- Canonical inclusion / maintainer decision: Published result; initial ledger merged in PR 240. Step 1 revision merged in PR 244. Step 6.5a did not promote the composite. Step 6.5b formal promotion was accepted; broader canonical inclusion is not decided.
- Correspondence level: Not applicable to the mathematical claim.

## Claim statement (paraphrase)

The main single-cell assertions of Theorem 3 are:

1. Asis = (1,0,1) is an equilibrium and locally exponentially stable for every constant λ > 0.
2. Every trajectory with C(0) > 0 converges to Asis when constant λ > λc ([CLAIM-003](CLAIM-003.md)).
3. This convergence also holds for continuous λ(t) bounded below by λ₀, if βλ₀ > δ/4 and C(0) > 0.
4. At constant 0 < λ < λc, the Vanature equilibrium (0,E₂,1−E₂) is also locally exponentially stable, with E₂ the larger root of δE(1−E) = βλ. The outcome can depend on the initial state.

The paper further states that any other equilibrium with C > 0 requires
βλ < δαγ/(α+γ)²; a stable persistent Eclipse exists for some force below
λc exactly when 8α² > 18αγ + 27γ². The paper states later results at λc
when α > γ, and no closed loops below λc for its stated app constants.
These additional statements and the separate whole-support/multi-cell
corollaries merit their own records in a later round; the main four
assertions are the scope of this entry.

## Definitions and assumptions

[CLAIM-004](CLAIM-004.md) gives the three ODEs on [0,1]³.
All coupling constants are strictly positive. Force is constant except
in item 3. C(0) > 0 is required for global convergence. Extensions
(rivals, rehearsal, coupled cells) are outside this claim.
Theorem 3 uses the order C increasing, E decreasing, A increasing.

## Evidence

- Paper: the Asis Jacobian has eigenvalues −α, −βλ, −η. At the upper
  Vanature root, the C eigenvalue is α(1−E₂)−γE₂ and the (E,A)
  block has negative trace and positive determinant below λc.
  Global convergence uses cooperative comparison and eventual bounds,
  including a rising comparison point between λc and δ/(4β) when α > γ.
- Python: [dynamics.py](../objectiva/dynamics.py) `rhs`, `equilibria`,
  `simulate`, `lambda_c`; [test_dynamics.py](../tests/test_dynamics.py)
  `Threshold.test_above_threshold_reaches_asis`, `Threshold.test_asis_eigenvalues`;
  [test_lean.py](../tests/test_lean.py) `Return.test_global_quarter`,
  `Return.test_global_quarter_moving_force`, `Return.test_global_between`,
  `Transition.test_letgo`. Reported simulations in Step 3 §IV
  and [paper-checks.md](../experiments/paper-checks.md) are finite numerical checks.

## Formal mapping

| Claim part | Lean declaration | Hypotheses relative to claim | What is established / what is not covered |
| --- | --- | --- | --- |
| 1: Asis equilibrium | [`_root_.asis_is_rest`](../lean/Asis.lean#L47) | Weaker: no positivity premises | Asis is a rest point. |
| 1: spectral stability | [`_root_.charpoly_at_asis`](../lean/Asis.lean#L25), [`_root_.asis_stable`](../lean/Asis.lean#L33), [`Transition.asis_stable`](../lean/Transition.lean#L311) | Weaker or same for spectral subclaim | Negative eigenvalues, not a local nonlinear exponential bound by themselves. |
| 1: nonlinear stability | [`Settle.settles_back_full`](../lean/Settle.lean#L397) | Stronger auxiliary room, force, weights, rates and start region | Exponential weighted bound. astra:R1-03 supplies explicit positive region and weight choices; the relative-neighborhood estimate is assembled in Claim002.asis_local_exp below. |
| 2: constant supercritical convergence | [`Return.global_between`](../lean/Return.lean#L2213), [`Return.global_quarter`](../lean/Return.lean#L1483), [`Threshold.home_of_W`](../lean/Threshold.lean#L156) | Same threshold after algebra for global_between; stronger quarter force for global_quarter; different auxiliary path/weighted-bound premise for home_of_W | Weighted decay permits K=0; home_of_W uses the equations to recover E → 0. Connect the branch inequality and path premises, rather than interpreting a zero-weight term as an E estimate. |
| 2: threshold summary | [`Threshold.thr_zero_above`](../lean/Threshold.lean#L457) | Same strict threshold inequalities; different conclusion | Threshold curve is zero; a related result, not an independent convergence proof for the whole claim. |
| 3: moving-force convergence | [`Return.global_quarter_t`](../lean/Return.lean#L1776) | Same bound on t≥0 after extension; stronger whole-real-line continuity and bound | Separate decay estimates for C, E and A along an assumed path. The extension and moving-force existence are assembled in Claim002.moving_force_return below. |
| 4: upper Vanature eigenvalues | [`Transition.letgo_charpoly`](../lean/Transition.lean#L331), [`Transition.letgo_stable_below`](../lean/Transition.lean#L373), [`Regions.letgo_trap_small_alpha`](../lean/Regions.lean#L123) | Different (factorization); stronger α>γ for strict spectral result; small-α lemma concludes ≤0 only | Under α≤γ and strict subcritical force, E₂>1/2 gives a strict negative transverse eigenvalue, and block trace/determinant provide the other signs. The nonlinear result for both branches is supplied separately below. |
| 4: distinct outcomes | [`Transition.bistable`](../lean/Transition.lean#L696) | Same strict branch inequalities; different conclusion | Constructs positive-C loss-start data and sufficiently small kick recovery estimates for paths; not itself local exponential stability of every nearby start. |
| 1–3: nonvacuity | [`Claim002.forward_exists`](../lean/Claim002.lean#L27) | All paper rate, force and initial cube assumptions, with weaker nonnegative-rate hypotheses | Every start has a forward solution with a one-sided derivative at zero. |
| 1: exponential stability (Step 6.5a) | [`Claim002.asis_local_exp`](../lean/Claim002.lean#L103) | All positive rates and constant positive force; relative initial L1 neighborhood in the cube | Asis rest; uniform positive r,M,s with existence and every-path L1 exponential bound. No later cube assumption. |
| 2: exact threshold conversion | [`Claim002.above_critical_inequalities`](../lean/Claim002.lean#L209) | Exact published two-branch critical force, positive rates and strict above threshold | Derives both Return.global_between inequalities, including the quarter condition for alpha ≤ gamma. |
| 2: global return (Step 6.5a) | [`Claim002.supercritical_return`](../lean/Claim002.lean#L233) | Constant force strictly above the exact critical force; positive initial C | Existence and every-path product-space limit to Asis; handles K=0 through Threshold.home_of_W. |
| 3: moving-force return (Step 6.5a) | [`Claim002.moving_force_return`](../lean/Claim002.lean#L262) | Continuous forward force, lambda(t) ≥ lambda0, beta*lambda0 > delta/4; positive initial C | Existence and every-path product-space limit. Force is extended to the left only for the proof. |
| 4: larger root and strict transverse coefficient | [`Claim002.upper_root`](../lean/Claim002.lean#L319) | Exact strict subcritical force, positive parameters | The larger root lies strictly between 1/2 and 1; alpha(1-v) < gamma v. |
| 4: nonlinear upper Vanature stability | [`Claim002.vanature_local_exp`](../lean/Claim002.lean#L612) | Both coupling regimes, positive force strictly below critical; relative L1 neighborhood | Rest and uniform local exponential bound for every nearby admissible path, with existence; no linearization-only inference. |
| 4: dependence on initial state | [`Claim002.subcritical_distinct_outcomes`](../lean/Claim002.lean#L765) | Same strict subcritical assumptions | At the same force, the Asis rest itself and a positive-C start near upper Vanature; existence and every-path limits to Asis and upper Vanature, respectively. |
| 1–4: accepted combined theorem | [`Claim002.claim002_theorem3`](../lean/Claim002.lean#L837) | All four assertions with their separate explicit hypotheses | One combined declaration, including initial-state dependence and nonvacuity. |
| Supplement: interior starts (Step 6.5c accepted) | [`Claim002Interior.interior_pair`](../lean/Claim002Interior.lean#L41) | Same positive parameters and positive strictly subcritical force | Both starts strictly interior and distinct from their destinations; existence and every-path limits. Does not classify basin geometry. |

## Round 1 findings and obligations

- astra:R1-04 supplies a limsup/liminf convergence argument that does not assume a trajectory already has a limit. Retain it as an independent mathematical check and proof-mapping lead.
- astra:R1-07: at the binary64 force immediately below 0.75 for (3,1,1,4,1), the computed root is 0.75 and stable=False although the exact upper root is >0.75. Sol reproduced it. A boundary-stability regression and a sign-certainty policy require separate implementation approval.
- Gemini withdrew the quasi-steady elimination of A for app constants (5,1,1,7,1), since η=1 is not large compared with α=5 and δ=7. Other parameter regimes remain a proposal, not a validated alternative or a claim reduction.

## Correspondence evidence

Not applicable. The ODE's stability is defined in its own mathematical state space.

## Competing frameworks / prior art

The paper uses established cooperative dynamical systems and comparison
theory (H. L. Smith, Monotone Dynamical Systems, 1995), plus local linear
stability analysis. Comparative novelty of these specific equations is unassessed.

Gemini identifies monotone systems (Hirsch and Smith), opinion dynamics (Friedkin–Johnsen and bounded-confidence models), and self-concept theories (Swann, Higgins, Cooley). See [Gemini's CLAIM-002 discussion](../reviews/2026-12-19-gemini-review-1.md#claim-002--stability-global-convergence-and-end-states). The fast-A reduction was withdrawn for the app constants; other regimes remain untested.
These are reviewer-supplied prior-art leads, not independently verified bibliographic comparisons or established novelty.

## Objections / conditions of correction

An admissible exact counterexample to a global convergence assertion or a
nonnegative stability eigenvalue under the stated strict hypotheses would
require examination. A transient state observed at a finite time is not
itself an asymptotic counterexample. The paper does not prove convergence
of every subcritical trajectory for general constants; it must not be
extrapolated to that assertion.

## Outstanding work

Step 6.5b supplies all four accepted assertions. The Step 6.5c supplement has been accepted after its own fresh CI and independent review. Keep persistent-Eclipse, general
subcritical convergence, critical-equality, empirical and originality
questions separate. CLAIM-006 remains formally verified within its
particular example. Claude:R26-05 (shared half-line refactor) is deferred
as a separate behavior-neutral maintenance change.

## Revision history

2026-12-19 — Initial paper-based record (PR 240, since merged).

2026-12-19 — Step 1 proposed documentation revision: provenance, review
references and exact-scope formal mapping; no change to the claim statement
or its status (PR 244, since merged).

2026-12-19 — Maintainer-approved Step 1 reconciliation addendum proposal; review references and agreed refinements. Canonical status unchanged, merge pending.

2026-12-26 — Step 6.5a: explicit first-three assertion composition, no status change. See [construction notes](../docs/STEP6_CLAIM002_RETURN.md).

2026-12-26 — Step 6.5b candidate: nonlinear upper Vanature stability and initial-state dependence; combined four-assertion declaration; formal promotion proposed, conditional on fresh CI and acceptance.

2026-12-26 — Step 6.5b accepted (PRs #297 and #296); fourth ledger claim formally verified. Step 6.5c candidate records the stronger interior-pair example (Astra:S6.5b-01) without changing the accepted theorem.

2026-12-27 — Step 6.5c acceptance evidence reconciled; no status change.
