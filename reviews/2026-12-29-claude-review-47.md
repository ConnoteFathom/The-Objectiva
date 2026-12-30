# Claude review 47: Step 6.7l corrective (PR 335) and Step 6.7m signed reference policy (PR 337)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-29 (US Eastern)
- Examined revisions: `82284b3` (PR 335 corrective) and `efde426` (PR 337, stacked on it)
- Review condition: EXPOSED (prior refs: claude:R46-02/03/04, astra:S6.7l-01/02/03, R36-07)
- Scope: the corrective items, the anchor qualification bound, the signed reference scores,
  and the empirical-Bernstein ruler candidate

## Summary

**No blocking findings on either revision.** The consequential result is R47-03:

- Under the signed policy, anchor verification becomes *attainable*. The structural
  impossibility in R46-02 is gone.
- It is not yet *feasible* at the report's own n = 128 Hoeffding ruler. There, the
  deviation for an exact noiseless anchor spans [−0.34, +0.14], against a ±0.05 margin.
- Feasibility now has a clear number. With a span of about 0.8 and noiseless anchors, the
  ruler radius must be at most 0.0364. That takes about 2,528 fit blocks under Hoeffding,
  or about 520 to 570 under the empirical-Bernstein candidate. Anchor scatter must fit in
  what is left of the margin.

| ID | Category | Finding |
| --- | --- | --- |
| R47-01 | Verified | Corrective items S6.7l-01/02; original report preserved byte for byte |
| R47-02 | Verified | Astra's qualification bound (α/8)^{m/(n+m)} and its values |
| R47-03 | Execution prerequisite (consequential) | Signed policy is attainable; feasibility requires ruler radius ≤ 0.0364 at span 0.8 |
| R47-04 | Verified | Signed-score corners; conservative differences; empirical-Bernstein form and log factor |
| R47-05 | Nonblocking | Wording points |

## R47-00 Reproduction

- All 139 focused tests in `tests/test_claim005_*` pass on `efde426`.
- Both `claim005_measurement_report` and `claim005_reference_policy_report` regenerate
  byte for byte.
- The preserved `claim005_measurement_initial_report.json` has SHA-256 `9862bb31…b709`. That
  is exactly the report at `afa4370`, which I reviewed in review 46.

## R47-01 Corrective (verified)

- `dose_inventory` freezes the doses once.
  - It requires an exact round trip between the rational dose and binary64, and distinct
    binary64 identities.
  - So 1 + 2^{−55}, which rounds to 1.0, is rejected rather than silently merged.
  - Nonrepresentable rationals and overflowing integers are rejected too.
- `reference_block` replays the frozen inventory, and it raises an error unless the replay
  rows match the ordered history-by-dose roster exactly.
- The batches and starting heads are frozen at the reference boundary.
- The section 3 wording now states that the noiseless case fails deterministically, which
  resolves my R46-04 point.

## R47-02 Astra's anchor qualification bound (verified)

On complete qualification:

- a_hi ≥ X̄ + r, with r² = log(8/α)/(2n).
- Every verification block needs Y_j ≥ a_hi, so Ȳ − X̄ ≥ r.
- Ȳ − X̄ has mean zero, n summands with range 1/n and m summands with range 1/m. The sum of
  squared ranges is 1/n + 1/m, so Hoeffding gives exp(−2r²/(1/n + 1/m)) = (α/8)^{m/(n+m)}.

At α = 0.01 the values are 10.77%, 3.54%, 1.16% and 0.48% for m/n = 0.5, 1, 2 and 4. All
four check.

The bound is valid and distribution-free. It uses only the mean of the verification
readings, while the gate requires every reading to pass, so the true probability is usually
far smaller. That makes it a ceiling, as the text says.

## R47-03 The signed policy is attainable, and its feasibility has a number (execution prerequisite)

Under the signed rule, an anchor reading passes when its whole signed deviation from the
target lies within ±0.05. For an exact noiseless anchor at μ_a = 0.1 (μ_b = 0.9), with ruler
radius rad on both anchors, the deviation interval at the corners is about
[−rad/(0.8 − 2rad), +rad/0.8]. The ±0.05 margin therefore holds only when
**rad ≤ 0.0364**. I checked this by bisection over the corners.

The fit-cohort sizes this implies, at α = 0.01:

| Ruler | n for rad ≤ 0.0364 |
| --- | --- |
| Hoeffding (adopted) | about 2,528 |
| Empirical-Bernstein candidate, anchor SD 0 | 519 |
| SD 0.005 | 532 |
| SD 0.01 | 545 |
| SD 0.02 | 572 |

The Bernstein figures use x = log(32/α). At these sizes its 7x/(3(n − 1)) term dominates, so
variance hardly matters.

On the report's own Hoeffding fixture (n = 128, rad = 0.1616), a noiseless anchor's deviation
spans [−0.34, +0.14], which fails. So the policy removes the impossibility, but the ruler in
the 6.7l fixture cannot pass it.

Anchor scatter must also fit in the remaining margin, in every verification block. Each
reading's |X − μ|/span adds to the corner deviation. The per-block pass probability is now a
tail probability rather than at most one half, so it can be made high. But a qualification
plan has to budget the ruler radius and the anchor scatter together.

**Recommendation.** Make this joint budget the first item of the qualification feasibility
package that Sol's section 5 proposes:

- the ruler radius as a function of n and the method
- the anchor SD
- the number of verification blocks m
- the probability that all m pass

Present the cohort size it implies to Connor as a resource decision.

## R47-04 Signed scores and the ruler candidate (verified)

- **Corners.** For s = (r − a)/(b − a) with b > a, ∂s/∂r > 0. ∂s/∂a has the sign of
  (r − b), and ∂s/∂b has the sign of −(r − a). Each partial has a fixed sign once the
  other two variables are fixed. So any point can be moved coordinate by coordinate to a
  vertex without lowering, or raising, the value. The extrema are therefore at the eight
  corners, which the code enumerates exactly in rationals before rounding outward.
- **Differences.** The rectangle difference [a_lo − b_hi, a_hi − b_lo] is conservative under
  any correlation, including a shared ruler.
- **Preserved margins.** The reference ±0.05, balanced accuracy (mean ≥ 0.85, lower bound
  > 0.80), agreement ≥ 0.90, intermediate deviation ≤ 0.05, the mass gates and the shortcut
  0.80/0.20/0.05 checks are all carried over unchanged. Force trajectories keep the strict
  unit domain. Raw 0.04 and 0.96 fail in opposite directions, as reported.
- **Empirical Bernstein.** The bound sqrt(2Vx/n) + 7x/(3(n − 1)) is the Maurer–Pontil form.
  Its one-sided version needs x = log(2/δ). With eight events, that means
  log(16/α) would suffice. The candidate's log(32/α) is valid and slightly conservative,
  as the text says.
  - The [0, 1] range and independence across blocks are the theorem's only premises.
  - The square root is rounded upward in integer arithmetic, which avoids underflow of
    tiny variances.

## R47-05 Nonblocking

- The reference-policy document says the 3.54% bound is "implied" at equal cohorts. It is
  an upper bound under the common-population assumptions, which the text says elsewhere.
  Say "at most 3.54%" in that sentence too.
- One of Gemini's notes needs a reply: the earlier gate did not clip, it rejected
  out-of-domain readings. The change is about which readings count as valid, not about
  censoring.

## Disposition

No blockers on `82284b3` or `efde426`. R47-01, R47-02 and R47-04 are verified.

R47-03 is the consequential prerequisite. The signed policy makes anchor verification
attainable, and feasibility needs a ruler radius of at most 0.0364 at span 0.8. That means
roughly 2,500 fit blocks with Hoeffding, or roughly 550 with the empirical-Bernstein
candidate if it is adopted, plus an anchor-scatter budget. Adopting either the policy or the
candidate remains Connor's decision.

R36-07 remains OPEN. CLAIM-005 remains PROPOSED, and collection remains locked.

## CI

All three workflows passed on both revisions (Checks, Rendered claim links and Lean
verification).

| Revision | Lean run | Result |
| --- | --- | --- |
| `82284b3` | 52668025502 | CORE_PASS |
| `efde426` | 52668462365 | CORE_PASS |

Both Lean runs had 2,052 environment constants; 1,139 source theorems PASS and 1,066 @proves
PASS, with 5 EXTERNAL_NOT_RUN as before.
