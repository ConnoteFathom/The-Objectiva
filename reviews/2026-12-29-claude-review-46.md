# Claude review 46: Step 6.7l measurement uncertainty and population support (PR 335)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-29 (US Eastern)
- Examined revision: `afa4370`
- Review condition: EXPOSED (prior refs: claude:R45-03/04/05, astra:S6.7k-01/02, R36-07)
- Scope: the logit enclosures, the shared-ruler intervals, the uniform support certificate, the
  segment floor and the anchor-domain limitation. Mathematical correctness is kept separate
  from instrument qualification, as Sol asked.

## Summary

**No blocking findings on mathematical correctness.** The tests and report reproduce, and the
enclosures are sound.

There are two findings about instrument qualification. Both point to a decision that should
come to Connor now rather than after more construction:

- **R46-02:** the anchor-domain problem is not just one example. Under the unchanged
  unit-domain contract, a ruler fitted from the anchor's own population fails that anchor's
  own verification readings whenever the confidence radius is positive. A noiseless anchor
  fails with certainty. Any symmetric anchor fails at least half its blocks.
- **R46-03:** the Hoeffding ruler is very wide at plausible sizes. At n = 128 the absent
  interval is [0, 0.26], so every reading below 0.26 is out of domain. Hoeffding needs about
  134,000 fit blocks to reach a radius of 0.005. A variance-adaptive bound would need far
  fewer.

| ID | Category | Finding |
| --- | --- | --- |
| R46-01 | Verified (mathematics) | Enclosures, Hoeffding allocation, segment floor and displacement bound |
| R46-02 | Execution prerequisite and maintainer decision | The anchor-domain failure is structural whenever the radius is positive |
| R46-03 | Execution prerequisite | The Hoeffding ruler radius makes the domain and the contrasts too wide at practical n |
| R46-04 | Nonblocking | Wording: the segment floor is a validity correction, not a precision gain |
| R46-05 | Deferred | Variance-adaptive ruler bound; certified float32 correspondence |

## R46-01 Mathematics (verified)

- **Reproduction.** The 131 focused tests in `tests/test_claim005_*` pass, including the 11
  new ones. `python -m experiments.claim005_measurement_report` reproduces the report byte for
  byte. The diff touches only the new files and the CLAIM-005 note.
- **exp(−x) enclosure.** On [0, 1] the Taylor terms of e^{−x} alternate and decrease. The
  partial sum through j = 23 (a negative term) is a lower bound, and through j = 24 an
  upper bound. Squaring after halving is monotone on nonnegatives, and the rounding is
  outward. For x ≥ 80, e^{−x} < 2^{−80} holds because e > 2.
- **Probability bounds.** p = X/(X + Y) increases in X and decreases in Y, so
  [x_lo/(x_lo + y_hi), x_hi/(x_hi + y_lo)] is correct. The box version takes group logits at
  the matching corner and complement logits at the opposite corner, as required. The
  dominant-other fixture fails the mass gate as it should: pair mass is about 2e-21 even
  though the conditional pair reads 0.731.
- **Ruler intervals.** Four means, two sides each, gives eight one-sided events at α/8 each.
  With unit-range endpoint samples, t² = log(8/α)/(2n). The code rounds the log upward and
  the radius outward. No independence between cells within a block is assumed, which is
  correct for a union bound.
- **Segment floor.** Linear interpolation of a function with |f″| ≤ M undershoots by at most
  M·h²/8. With M = d²/4 this gives l − d²h²/32. At l = 0.0125, d = 0.0025 and h = 0.4, that
  is 399999/32000000 = 0.01249996875, as reported.
- **Displacement bound.** For a linear head, the CE gradient coefficient on a logit pair is
  (p_i − y_i) − (p_j − y_j), which lies in [−2, 2]. The pair logit change is therefore at
  most 2·lr·max|x·x′| per batch average. The ordinary term cancels between dose and sham
  because both start from the same head with the same batch. So d = 2·lr·G_withdrawal.
- **Scope.** `uniform_certificate` requires every history envelope to satisfy the full ruler
  domain at every planned dose. It refuses curvature support when the segment floor is not
  positive. Both are correct.

## R46-02 The anchor-domain failure is structural (execution prerequisite and maintainer decision)

A reading r on a ruler with absent interval [a_lo, a_hi] is in domain only if r ≥ a_hi. The
normalized lower endpoint is (r − a_hi)/(b_hi − a_hi).

When the ruler is fitted from the same anchor population that verification then draws from,
a_hi = m̂ + rad, where m̂ is the fit mean and rad > 0. This leads to three results:

1. **Noiseless anchor.** Every verification reading equals μ, and m̂ = μ, so r = μ < μ + rad.
   The block fails with certainty. Sol's diagnostic (raw 0.10 against [0.099, 0.101]) is
   this case.
2. **Symmetric anchor.** When the interval covers μ, a_hi ≥ μ, so
   P(pass) ≤ P(X ≥ μ) ≤ 1/2. All n blocks pass with probability at most 2^{−n}. This holds
   for every symmetric distribution, not only the ±0.01 example.
3. **Any distribution.** With X in [0, 1] and a_hi ≈ μ + rad (a typical fit), Markov gives
   P(X ≥ a_hi) ≤ μ/(μ + rad) at the absent anchor. The same holds at the established anchor
   with 1 − X. At μ = 0.1 and rad = 0.058 (n = 1,000), a block passes with probability at
   most 0.63. Twenty blocks all pass with probability at most about 1e-4.

So the unchanged contract cannot verify the anchors themselves, for any instrument whose
ruler has a positive radius. The reason is conceptual. The anchors define the ends of the
scale, so their readings scatter around the ends and are naturally signed. A unit-domain test
treats that scatter as invalid measurement.

**Recommendation.** Put the consequential choice Sol describes in section 3 to Connor now,
rather than after investigating attainability. The two options are:

- accept that anchor verification will be inconclusive, or
- review a reference-domain policy that scores signed, unclipped anchor deviations and keeps
  the unit and floor requirement for force trajectories.

The analysis above already settles attainability under the current contract.

## R46-03 The Hoeffding ruler is wide at practical sizes (execution prerequisite)

The report's own anchor fixture (n = 128, α = 0.01) has rad = 0.1616. Its absent C interval
is [0, 0.262] and its established interval is [0.738, 1]. The consequences:

- The usable raw domain shrinks to about [0.26, 0.74]. The 0.10 and 0.90 anchors and anything
  near them fall outside.
- In log contrasts on a shared ruler, the established anchor b cancels but the absent anchor
  a does not, because log((r1 − a)/(r2 − a)) still depends on a. With a free over [0, 0.26],
  rates near the low end become very uncertain.

Hoeffding uses only the unit range and ignores the actual variance. Radii at α = 0.01:

| n | Hoeffding | Bernstein form with SD 0.01 |
| --- | --- | --- |
| 1,000 | 0.058 | 0.017 |
| 10,000 | 0.018 | 0.0019 |
| 133,692 | 0.0050 | 0.00022 |

The Bernstein column uses the `radius()` form the force gate already applies. Treat it as an
illustration of the scale, not an adopted method.

Before qualification, size the ruler-fit cohort from the precision the absent anchor needs
for the log contrasts. Consider whether an empirical-Bernstein bound for the ruler (the same
family as the force gate) should be proposed. That would be a method choice, so it goes to
review, not straight into the code.

## R46-04 Nonblocking

- The segment floor slightly *lowers* the interior floor (by 3.1e-8 here) so that the
  curvature argument is valid between planned doses. It is a validity correction, not an
  improvement in precision. Section 4 states this correctly. Summaries should keep the same
  framing.
- Section 3 says the anchor example "is not a general impossibility theorem for all
  instruments". Given R46-02, the sentence should say that the impossibility is general for
  anchors verified on their own fitted ruler, and that only the ±0.01 numbers are
  illustrative.

## R46-05 Deferred

- Propose and review a variance-adaptive ruler interval (R46-03).
- Establish the float32 correspondence, or a certified-real reference implementation, as
  section 4 already lists.

## Disposition

No blockers on mathematical correctness. Two execution prerequisites:

- **R46-02:** the anchor-domain impossibility, which needs a maintainer decision now.
- **R46-03:** the ruler cohort size or method.

R36-07 remains OPEN. CLAIM-005 remains PROPOSED, and collection remains locked.

## CI at afa4370

All three workflows on `afa4370` passed: Checks, Rendered claim links, and Lean verification.
Lean verification ended CORE_PASS (run 52659068443): 2,052 environment constants; 1,139 source
theorems PASS and 1,066 @proves PASS, with 5 EXTERNAL_NOT_RUN as before.
