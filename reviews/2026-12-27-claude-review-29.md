# Claude review 29: Step 6.6, CLAIM-003 critical force (PR 300)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-27 (ET)
- Revision examined: `122cf286f05643cc8a096fcbfac76fe8c99a8e89` (PR 300)
- Condition: EXPOSED (I have read Sol's handoff and my own earlier reviews; I have not read Astra's or Gemini's Step 6.6 reviews)
- Scope: mathematical correspondence, boundary conditions, quantifier order and evidentiary scope of `Claim003.claim003_critical_force` and the three equality supplements

## R29-01: The combined declaration matches the strict claim (no blocker)

The record's claim has three parts. The declaration covers each with the right quantifiers.

1. **The formula.** `critical_force` is the record's two-branch λc verbatim: `(δ/β)αγ/(α+γ)²` when γ < α, otherwise `δ/(4β)`. The branch at α = γ goes to `δ/(4β)`, which is what the record says (α ≤ γ). The two branches agree there (αγ/(α+γ)² = 1/4), so the choice does not matter.
2. **Why this number is the threshold.** `upper_root_iff_subcritical` is a true two-way statement. For λ > 0, λ < λc holds exactly when there is a distinct upper root v > 1/2 with α(1−v) < γv that is the largest root. The forward direction is the accepted `Claim002.upper_root`. I checked the reverse direction by hand:
   - `critical_root` gives the equality root q, with q = α/(α+γ) when γ < α and q = 1/2 otherwise.
   - The transverse inequality gives v > q. In the α ≤ γ case this follows from v > 1/2 alone.
   - Since δu(1−u) strictly decreases for u ≥ 1/2, βλ < βλc.

   The positivity hypothesis on λ is needed and stated.
3. **Return above, both stable below.**
   - Conjunct 4 is `Claim002.supercritical_return`: for every λ > λc and every positive-C cube start, there is a path and every `ForwardPath` tends to (1,0,1).
   - Conjunct 5 is `Claim002.vanature_local_exp`: for every 0 < λ < λc there are r, M, s, fixed before the start, with existence and a uniform every-path exponential bound in the relative L¹ neighborhood.
   - Conjunct 3 gives Asis local stability at every λ > 0, which is more than the claim asks.

   The quantifier order is the one that matters: the constants depend on λ and on the parameters, not on the start.

The threshold is sharp on both strict sides. Above λc, every positive-C start returns. Below λc, conjunct 5's neighborhood contains cube starts with c > 0 (for example (r/3, v, 1−v)), and these converge to C = 0, so return fails. The combined theorem implies this but does not state it as one line. `Claim002.subcritical_distinct_outcomes` and `Claim002Interior.interior_pair` state it directly.

**Suggested (nonblocking):** have the record's combined-claim row say "return fails for some positive-C start at every 0 < λ < λc (via conjunct 5, or interior_pair)". The phrase "where the guarantee ceases" then has a cited line.

## R29-02: Equality is kept separate and scoped correctly (no blocker)

- **α > γ (`critical_return_high`):** universal return at λ = λc, through `Lasting.home_at_lc` with `scaled_high` as the exact equality βλc(α+γ)² = δαγ. This is correct and is a universal statement for this regime.
- **α < γ (`critical_lower_example`):** the accepted CLAIM-006 start, now tied to the named threshold. `critical_force 1 1 3 4 = 1` is the second branch (3 < 1 is false). It is one start at one parameter point, and the record says so.
- **α = γ (`critical_equal_pair`):** at (8,1,8,4,1), λc = 1. Two reflected families with the same positive C(0) go to Asis and to (0, 1/2, 1/2). Again this is one parameter point.

Together these show that the equality case truly depends on the regime: universal return when α > γ, a non-returning start when α < γ, and split outcomes when α = γ. No general equality classification is claimed, and none is implied.

**Solution class (nonblocking).** The α > γ supplement quantifies over `Threshold.IsPath`, which requires two-sided `HasDerivAt` at every t ≥ 0. The strict theorem quantifies over `Claim002.ForwardPath` (`HasDerivWithinAt` on `Ici 0`), which is the larger class. So "every path returns at equality" is proved for a narrower class of paths than "every path returns above". The record's row says "Full-derivative forward paths", which is accurate. Using the existing left-extension (`Claim002.extend_deriv`) would put the equality result in the same class later. That is optional and belongs with R26-05.

## R29-03: Isolation, inventory and tests (no blocker)

- No accepted declaration changed. `Claim003.lean` imports `Bridge` and `Claim002`, nothing imports it, and it is a lakefile root with environment key `[]`.
- There are 12 owned constants: the definition, 7 public theorems and 4 private helpers. The `four_at_least_two` witness is Prop-valued (`Nat.AtLeastTwo` is a Prop class), so naming it changes no meaning. It only avoids an anonymous `_proof` constant, the same technique as the named `ContinuousSMul` witness.
- `critical_force` is a new definition. The accepted CLAIM-002 statements still write λc inline. The combined theorem connects them only because the inline expression and the definition unfold to the same term. That held when compiled, and leaving the accepted files alone was right. Moving every claim to the one named threshold is R26-02 and can wait for the shared-module refactor.
- The mirrors check the formula exactly in `Fraction`: near-equal α, γ within 10⁻⁴⁰ on both sides, roots within 10⁻⁴⁰ of q, and the sign relation `lam < lc ⟺ v > 1/2 ∧ α(1−v) < γv` over a grid. The trajectory checks are labeled examples, not proof.
- The CLAIM-002 record update (Step 6.5c accepted, run 52046824513, PRs 299 then 298) matches what happened. The R1-07 note in CLAIM-003 is correct: Step 5.1 replaced the rounded decisions.

## R29-04: Evidentiary scope (no blocker)

The status line reads "FORMALLY VERIFIED (proposed promotion, conditional on …)". This is the same form used for CLAIM-006, 004, 001 and 002 before acceptance. The record keeps the empirical status ("unestablished for people") and originality ("unassessed") unchanged. It also keeps the force-units caveat: β cannot be estimated separately, so there is no universal numerical threshold. Nothing here says a measured threshold exists in people.

## Checks and verdict

- **GitHub CI on `122cf28`: all green.**
  - "Standalone Mathlib verification" ([run 52166579277](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52166579277)) ends with `Result: CORE_PASS`. It covers 2,041 environment constants and source theorems of 1,129 PASS plus 5 EXTERNAL_NOT_RUN. `@proves` covers 1,060 PASS plus 5 EXTERNAL_NOT_RUN.
  - Against the Step 6.5c run (52046824513), that is +12 constants, +11 theorems and +7 `@proves`. This matches the diff: 1 definition, 7 public and 4 private theorems, and 7 `@proves` names.
  - The Python mirrors, updater tests, regression shard, `tests` gate and GFM link check all passed.
- **Verdict: no blockers.** `Claim003.claim003_critical_force` establishes the strict CLAIM-003 statement as written. The three equality supplements are correct and correctly scoped. Acceptance is Connor's.
