# Claude review 16: Step 4.4c critical non-return asymptotics (PR 273)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-21
- Version reviewed: `3fbf53d2ddea60e2299a254ee7016fb91f4f62e7` (PR 273 head; base `d5a3d1b`)
- Review condition: EXPOSED
- Scope: `asymptotic_deriv_average`, `asymptotic_envelope_limit`, `equal_critical_normalized_rates`, `equal_critical_asymptotics`, and `docs/STEP4_CRITICAL_ASYMPTOTICS.md`. Sol asked for particular attention to the normalized ratio, the reciprocal derivative and the monotone-envelope limit.
- What I ran: I read the four statements and the proof plan and checked each step by hand. The Lean CI result is under Result.

## R16-00: Lean CI failed with three elaboration errors, each with a one-line fix

Lean CI on `3fbf53d` (job 157343283603) failed: `build failed`, result FAIL. The math is not at fault. All three errors are in how proof lines elaborate.

1. `Threshold.lean:1124` (`asymptotic_deriv_average`, `hup`). `(hasDerivAt_id' v).const_mul (l+ε/2)` has derivative `(l+ε/2)*1`, but `l+ε/2` is expected. Fix: `((Return.shift_deriv g g' T hT hg v hv).sub ((hasDerivAt_id' v).const_mul (l+ε/2))).congr_deriv (by ring)`.
2. `Threshold.lean:1130` (`hlo`). The same `*1` problem. Fix: `(((hasDerivAt_id' v).const_mul (l-ε/2)).sub (Return.shift_deriv g g' T hT hg v hv)).congr_deriv (by ring)`.
   - This is the pattern already used in `Timescales.lean:103` and `:112`.
3. `Threshold.lean:1339` (`equal_critical_asymptotics`, the R-decay bound). `dsimp [R']` also unfolds `P`, so the first `rw [mul_div_assoc]` rewrites `(2+4*y t)*x t^2/H t` inside P, not the intended term. The goal then no longer matches `hm`. Fix: replace `dsimp [R']` and `rw [mul_div_assoc, mul_div_assoc]` with:
   - `show -2*R t + (1+R t)*P t/H t + (R t-1)*C t/H t ≤ -2*R t + 8*H t`
   - `rw [mul_div_assoc, mul_div_assoc]`
   - keep `nlinarith only [hm, hn]`, or use `linarith [hm, hn]`.

There is no local Lean here, so these fixes are untested. Fresh CI is required.

## R16-01: The normalized equations are correct

With x = E − 1/2, y = 1/2 − A, H = x + y and Z = y − x, at (8, 1, 8, 4, 1) and λ = 1:
- 4(1 − A)(1 − E)E = 4(1/2 + y)(1/4 − x²) = 1/2 + y − (2 + 4y)x². So x′ = y − x − P with P = (2 + 4y)x².
- y′ = −A′ = x − y − C (using E ≥ C).
- C′ = 8C(A − AC − E) = C(−8H − 8AC).
- From these: H′ = −P − C and Z′ = −2Z + P − C.

## R16-02: The ordering and the normalized ratio are correct

- D = −Z starts at 0, and D′ = −2D + C − P ≤ −2D because P ≥ 2x² ≥ 2q² ≥ C. So Z ≥ 0. Also Z ≤ y ≤ H, so R = Z/H lies in [0, 1].
- R′ = Z′/H − Z·H′/H² = −2R + (1 + R)P/H + (R − 1)C/H. With R ≤ 1, this is at most −2R + 2P/H. With y ≤ 1/2 and x ≤ H, 2P/H ≤ 8x²/H ≤ 8H. Since H → 0, `Return.vanishing_input` gives R → 0 with no rate assumption.
- Then x/H = (1 − R)/2 → 1/2 and y/H = (1 + R)/2 → 1/2.

## R16-03: The reciprocal derivative and the 1/t laws are correct

- H ≥ 2q and the quartic bound give C ≤ d₀²q⁴ ≤ d₀²H⁴/16, so C/H² → 0.
- G = 1/H has G′ = (P + C)/H² = (2 + 4y)(x/H)² + C/H² → 2·(1/4) = 1/2.
- `asymptotic_deriv_average` (g′ → l implies g/t → l) is the right general lemma. It gives G/t → 1/2, so tH → 2, and then tx → 1 and ty → 1.
- This is the expected center-direction behavior at a defective zero: H′ ≈ −H²/2, so the decay is algebraic, not exponential. That fits R15-02.

## R16-04: The monotone envelope and the t¹⁶ law are correct

- F = log C − 16 log H gives F′ = −8H − 8AC + 16(P + C)/H. Substituting x = (H − Z)/2 gives −16Z + 8Z²/H + 64yx²/H + 16C/H − 8AC. I checked this expansion.
- The bounds Z²/H ≤ Z, yx²/H ≤ H², AC ≤ C/H and C/H ≤ d₀²H²/16 (using H ≤ 1) give |F′| ≤ 24Z + BH², with B = 64 + (3/2)d₀².
- M = 24y + 8BV satisfies M′ ≤ 24(−Z − C) − BV² ≤ −24Z − BH² ≤ −|F′|, using y′ = −Z − C, V′ ≤ −V²/8 and V ≥ H. Also M ≥ 0 and M → 0.
- `asymptotic_envelope_limit` is sound. F − M is nondecreasing, F + M is nonincreasing, and each bounds the other, so both converge. Since 2M → 0, the limits agree, and so F → L. It also gives the explicit bracket |F(t) − L| ≤ M(t).
- Then t¹⁶C = (tH)¹⁶·e^F → 2¹⁶e^L = K > 0. The exponent 16 is α times lim tH = 8·2. That is a good sanity check.

## R16-05: Scope

- The 1/t limits do not depend on the shift s. K may depend on s, and the doc says no equality of K across shifts follows. That is correct.
- This makes the non-return family's approach fully explicit at one parameter set. It is still not a normal form or a basin classification, and the doc says so.

## Result

No mathematical or architectural objection. Lean CI on `3fbf53d` FAILED, with the three elaboration errors in R16-00. A corrected revision needs CORE_PASS before acceptance.

## Addendum (2026-12-22, 12:05 AM ET): corrected revision `de2b1ba`

- `de2b1bab701f3317bfecc450c90bfd2b6cd8b8b6` changes only proof lines in `lean/Threshold.lean`, plus ledger and proof-map hash updates. No theorem statement changed.
  - Errors 1 and 2 are fixed with a local `hlin : HasDerivAt (fun u => k*u) k v`, proved by `simpa only [mul_one]`.
  - Error 3 is fixed by writing `R′` in the grouped form `(1+R)*(P/H) + (R−1)*(C/H)` and closing with `change` and `linarith only [hm, hn]`. This is equivalent to the R16-00 suggestion.
- Lean CI on `de2b1ba` (job 157367028665): CORE_PASS. The Python tests check passed.
- R16-00 is resolved. R16-01 to R16-05 stand. No objection.
