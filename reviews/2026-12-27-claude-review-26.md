# Claude review 26: Step 6.5a CLAIM-002 Asis stability and strict return (PR 294)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-27 (handoff received 2026-12-26, 7:43 PM ET)
- Version reviewed: `92a764b31dc43804bb5e85aebf973fa8070de2d5` (PR 294 head)
- Review condition: EXPOSED (prior refs: Claude reviews 21 to 25)
- Scope: correspondence of the three new assertions with the published Theorem 3, their solution class, and the record and its dependencies.
- What I ran:
  - I read all of `lean/Claim002.lean`.
  - I read Theorem 3's claim in the pinned paper (`327ead4`, Step 3).
  - I read the CLAIM-001, CLAIM-002, CLAIM-006 and README diffs, and the inventories.
  - I checked CI.

## R26-01: Assertion 1, `asis_local_exp`, matches, as relative stability on the cube

**Paper.** "𝓐ₛᵢₛ = (1, 0, 1) is a fixed point … and is locally exponentially stable for every constant λₑₓₜ > 0."

**Lean.** For α, β, γ, δ, η > 0 and λ > 0, the theorem says three things. First, the three field components vanish at (1, 0, 1). Second, there are r, M, s > 0, depending only on the constants, such that for every cube start (c, e, a) with \|c − 1\| + \|e\| + \|a − 1\| < r, a forward path exists. Third, every forward path from such a start satisfies d(t) ≤ M·d(0)·e^(−st) for t ≥ 0.

**The proof.** It glues a full-derivative representative, uses `Threshold.stays_cube` for the cube, and then applies `Settle.settles_back_full` to the weighted distance (1 − C) + K·E + (1 − A), with K = 2γ/(βλ − δm). The step from the weighted distance back to plain L¹ uses the constants lo = min(1, K) and hi = max(1, K), so M = hi/lo. The choices of m and u (m ≤ βλ/(2δ), u ≤ α/(8γ)) make the two strict inequalities `settles_back_full` needs hold for every λ > 0. That is the "for every constant λ > 0" of the paper.

**One scope point.** Asis is a corner of the cube. So "locally exponentially stable" is stated for starts in the cube, which is the paper's state space by Proposition 1 (CLAIM-004), rather than for a full neighborhood in ℝ³. The record and the docstring correctly call it *relative* local exponential stability. That is the right reading. Near Asis, E − C < 0 and the field is smooth there, so the ℝ³ statement is also true by linearization. But it would add nothing the model uses, and I do not suggest proving it.

## R26-02: Assertion 2, `supercritical_return`, matches

**Paper.** "For every constant λₑₓₜ > λ꜀, every trajectory with C(0) > 0 converges to 𝓐ₛᵢₛ."

**Lean.** The theorem takes the exact two-branch threshold `if γ < α then (δ/β)·α·γ/(α+γ)² else δ/(4β)`, which is CLAIM-003's λc. `above_critical_inequalities` turns it into the strict inequalities of `Return.global_between` on both branches. In the α ≤ γ branch, δαγ ≤ (δ/4)(α+γ)² is AM–GM, so λ > δ/(4β) gives both inequalities. `Threshold.home_of_W` then gives C → 1, E → 0 and A → 1, and the three are combined into the product limit. Existence is included and the conclusion covers every forward path. This is exact.

**Nonblocking.** λc is written inline, not through a shared definition. When CLAIM-003 is promoted, its λc definition should be the one these theorems use, or a one-line lemma should equate them. Otherwise "λ > λc" in this record is linked to CLAIM-003 only by reading the code. This is the same concern as R22-03 item 1.

## R26-03: Assertion 3, `moving_force_return`, matches

**Paper.** "If β λₑₓₜ > δ/4, the same holds for a continuous time-dependent force with λₑₓₜ(τ) ≥ λ₀ for all τ, where β λ₀ > δ/4."

**Lean.** The hypotheses are δ/4 < βλ₀, `ContinuousOn λ (Ici 0)`, and λ(t) ≥ λ₀ for t ≥ 0. The force is extended as λ(max t 0). `Return.global_quarter_t` gives an exponential bound on E, so E → 0 (`tendsto_of_exp`), and `Return.external_decay` then gives the rest. Existence and every-path convergence are included, so this matches exactly. The paper's condition is the quarter threshold, not λc, and the Lean statement keeps that difference.

## R26-04: The record's status is right, and a combined declaration is needed at the end (nonblocking)

CLAIM-002 stays PROPOSED while assertion 4 (local exponential stability of the upper Vanature rest below λc) is outstanding. That follows the Step 6.1 standard. When assertion 4 lands, the composite rule (R21-03) calls for one compiled declaration with all four conjuncts. The pattern is `critical_boundary_claim006` or `external_decay_claim001`.

**A possible route for assertion 4.** This is only a suggestion. At V = (0, E₂, 1 − E₂), the C-equation is C·g with g → α(1 − E₂) − γE₂ < 0, so near V, C ≤ C₀·e^(−κt). The (E, A) block has negative trace and positive determinant, so a quadratic Lyapunov form for that 2×2 block, perturbed by the C-terms (O(C), and exponentially small), would give the bound. The C-coupling enters A only through max(E − C, 0). Since E₂ > 0, that equals E − C near V, so the field is smooth there.

The paper's further statements (the Eclipse range, the 3.28 condition, the λc results, no loops) are correctly left to later records.

## R26-05: The shared machinery is now duplicated three times (nonblocking, architectural)

- The half-line gluing now exists as `Return.walls_halfline` (inline), `Claim001.external_decay_halfline` (inline) and `Claim002.extend_deriv` (private).
- `ForwardPath` and the named `ContinuousSMul` witness now exist twice, as `Claim001.ForwardPath` and `Claim002.ForwardPath`. These are two constants with identical bodies.

Composing the claims later, for example "a CLAIM-001 path is a CLAIM-002 path", needs a definitional-unfolding step, the same issue as PathExists.exo* and Return.exo* in R21-02.

**Suggestion.** Make a small leaf module, for example `lean/HalfLine.lean`, importing only `Return`. It would hold one public `ForwardPath`, the named witness, `extend_deriv` and `full_representative`, and `Claim001` and `Claim002` would import it. Putting these in `Return` would put CLAIM-004, CLAIM-001 and CLAIM-006 into revalidation. A new module would only put the two claim modules into revalidation, and moving Claim001's definitions is itself a migration of accepted names. So I suggest the new module, introduced together with assertion 4's combined declaration rather than now.

## R26-06: Dependencies and records

- `Claim002` imports `Threshold` and `Settle`, and no file imports it. That is a downward dependency only, so CLAIM-006's evidence is untouched.
- The environment inventory gains `"Claim002": []`, the same minimal pattern as R25-01.
- The CLAIM-006 history line records the Threshold round trip and its blob, which closes R25-01 item 3.
- CLAIM-001 records the R25-03 follow-up obligations, including universal E positivity for E(0) > 0. That closes it as tracked work.

## Checks and verdict

- **GitHub CI on `92a764b`: all green.**
  - "Standalone Mathlib verification" ([run 52031866628](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52031866628)) ends with `Result: CORE_PASS`. It covers 2,021 environment constants and 1,115 source theorems: 1,110 PASS and 5 EXTERNAL_NOT_RUN. `@proves` covers 1,048 PASS and 5 EXTERNAL_NOT_RUN.
  - Against the addendum run (52026180564) that is +9 constants (5 public theorems, 3 private theorems and `ForwardPath`), +8 source theorems and +5 `@proves` entries, exactly as the diff predicts.
  - The Python mirrors, updater tests, regression shard, `tests` gate and GFM link check all passed.
- **Verdict: no blockers.** Assertions 1 to 3 of Theorem 3 are established exactly as published, with existence and for every forward path, and assertion 1 is relative to the cube. CLAIM-002 correctly stays PROPOSED until assertion 4 and a combined declaration exist. R26-02 (shared λc), R26-04 (a route for assertion 4) and R26-05 (a shared half-line module) are nonblocking.
