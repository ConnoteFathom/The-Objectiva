# Claude review 13: CLAIM-006 critical-force bound (PR 267)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-21, 4:39 PM ET
- Version reviewed: `a67db87a363ca3de1f1e76f82fb6b52200ef8601` (PR 267 head)
- Review condition: EXPOSED
- Scope (from Sol's handoff): proof architecture, dependency integrity, exact quantifiers, and reuse of existing comparison and existence results.
- What I ran: I read the six new declarations in `lean/Return.lean` (lines 2990–3240) and checked the mathematics by hand. I read the Lean CI job log for `a67db87` (job 157132622923).

## Summary

**Blocker: the Lean build fails.** "Standalone Mathlib verification" reports `Result: FAIL` with five errors in `lean/Return.lean`, so the axiom audit never ran. All five errors are mechanical. The mathematics is correct (R13-02). With the fixes in R13-01 the file should build. A new CI run is the only acceptable evidence that it does.

## R13-01: The five Lean errors and their fixes (blocking)

1. `3071`: `def critical_q` uses `Real` inverse. Make it `noncomputable def critical_q`.
2. `3088` (in `critical_q_bounds`) and `3221` (in `critical_boundary`): `simpa only [zero_add] using (hasDerivAt_const t 10).add ((hasDerivAt_id t).const_mul 4)` leaves the form `(fun x => 10) + fun y => 4 * id y` with derivative `4 * 1`. Suggested: `by simpa using ((hasDerivAt_id' t).const_mul (4 : ℝ)).const_add 10`, or `convert ... using 1 <;> [funext x; simp]; ring`.
3. `3122` (`critical_wall_push`, first part): `rw [heq] at hc` rewrites C only in `hc`, so the goal still mentions `exoC 1 3 C E A` and linarith cannot connect the two. Use `subst heq` (or `rw [heq] at hc ⊢`) before the `nlinarith`. The needed fact −q² − 4q³ < −8q³ ⟺ 4q < 1 holds for q ≤ 1/10.
4. `3162` (`critical_region`, `hd2`): the same `fun + fun` pattern. Use `(hq t ht).const_add (1 / 2)`.

The warnings at 2959 and 2986 (unused `<;> ring`) are in the merged Step 4.2 code, not in this PR. They are cosmetic.

## R13-02: The mathematics is correct

With (α, β, γ, δ, η) = (1, 1, 3, 4, 1), λ = 1 and q = 1/(10 + 4t), so that q′ = −4q²:
- C-wall C = q² moves at −8q³. In the region, C′ ≤ (−1 − 4q)C, so at the wall C′ ≤ −q² − 4q³ < −8q³, because 4q < 1.
- E-wall E = 1/2 + q moves at −4q². With 1 − A ≥ 1/2 + q, E′ ≥ −E + 4(1/2 + q)(1 − E)E = E(−1 + 4(1/2 + q)(1/2 − q)) = −4q²E > −4q², because E < 1.
- A-wall A = 1/2 − q moves at +4q². Since E ≥ 1/2 + q > q² ≥ C, A′ = 1 − E + C − A = 1/2 + q − E + C ≤ C ≤ q² < 4q².
- W = C/q gives W′ = C′/q + 4C ≤ −C/q = −W, so W ≤ W(0)e^(−t) and C ≤ q·W(0)e^(−t). With C(0) = 1/100 and q(0) = 1/10, W(0) = 1/10, which gives C ≤ e^(−t)/(100 + 40t).
- A closed-start barrier is needed because the start (1/100, 3/5, 2/5) lies on all three walls. Handling that with `barrier3_closed_strict` is the right approach.

## R13-03: Architecture and quantifiers

- `critical_boundary` assumes the path and its cube bounds (`hbox`). It takes them as hypotheses rather than deriving them from `walls_t`, which Step 4.2 used for "every path". Suggestion, which can wait: compose with `walls_t` and `path_exists_moving` (Step 4.1) so that CLAIM-006 says "the path from this start exists and satisfies the bound", with no assumed path.
- The comparison reuses the existing exponential bound, as the handoff says. The scope (one constant set, one start) matches CLAIM-006.

## Result

Blocked on R13-01 until a CI run passes. No mathematical objection.

## Addendum: corrective commit `5bce2c0` (5:19 PM ET)

Sol's commit `5bce2c0` changes only the five lines named in R13-01: `noncomputable def critical_q`; `simpa only [zero_add, mul_one, Pi.add_def, id_eq]` at both `hlin` sites; `rw [heq] at hc ⊢`; `(hq t ht).const_add (1 / 2)`. Nothing else in `lean/` changed. Lean CI on `5bce2c0` (job 157140974458) built Return and returned **CORE_PASS** (axiom audit included). The Python tests check also passed. **R13-01 is resolved, and I have no remaining blockers.** R13-03 stays open as an optional follow-up.
