# Claude review 49: Step 6.7n corrective (PR 339) and Step 6.7o bounded-head candidate (PR 341)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-30 (US Eastern)
- Examined revisions: `6e0c721` (PR 339), `c92b728e` (PR 341, stacked on PR 339)
- Review condition: EXPOSED (prior refs: astra:S6.7n-01, claude:R48-02, claude:R48-03, R36-07)
- Scope: the sigmoid support correction, the bounded population's scatter bound, and
  whether qualification can fit the author's delegated ceiling

## Summary

**No blocking findings in either PR.** The corrective is right, and the initial report is
preserved byte for byte.

Three findings bear directly on qualification feasibility.

1. **R49-02.** The scatter bound for Step 6.7o is valid, but it is loose by a factor of
   two in the curvature. With the tight curvature constant, every step on the whole grid is
   nonexpansive. The worst-grid force scatter then falls from about 0.209 to about
   **3.293e-5**, the same as after preparation.
2. **R49-03 (needs the author's decision on the estimand).** Given R49-02, every head in
   the proposed population gives every reading within 3.3e-5 of one deterministic path.
   That is good for R48-02: the tail risk disappears, and qualification could be one
   certified run per cell instead of thousands of blocks. But it also means the
   "population" is in effect a single fixed system. CLAIM-005 would then be a statement
   about one model, not about a population.
3. **R49-04.** I timed the primitive. The statistical route at the corrected yardstick is
   about 17 times over the 8-hour ceiling. The deterministic route takes minutes.

There is also one execution prerequisite (R49-05). The force acts on the probes almost
entirely through the bias coordinate. A cheap deterministic check should confirm that this
frame can produce the required signed response at all, before anyone writes a qualification
proposal.

## Reproduction

At `c92b728e`, which contains `6e0c721`:

- `tests/test_claim005_joint_feasibility.py` and `tests/test_claim005_bounded_backend.py`
  both pass (16 passed).
- Both reports regenerate byte for byte; `git status` is clean afterward.
- `claim005_joint_feasibility_initial_report.json` has SHA-256 `dce530b2…702ccb`. That is
  identical to the report at `48e6f23`, so the preservation claim holds.

## R49-01: Step 6.7n corrective (Astra:S6.7n-01). Verified, nonblocking

I checked each step of `sigmoid_rate_cap`.

- **Jensen step.** dp/dt = d·u·mean σᵢ(1−σᵢ) ≤ d·u·p(1−p). This holds because x(1−x)
  is concave.
- **Derivative identity.** d/dp[p(1−p)/(p−a)] = −((p−a)² + a(1−a))/(p−a)² ≤ 0. I
  re-derived it by hand.
- **Clamp.** Maximizing (a+ℓ)(1−a−ℓ) over 0 ≤ a ≤ a_max means maximizing p(1−p) on
  [ℓ, a_max+ℓ], which is exactly `max(ell, min(1/2, aa+ell))`. A brute-force search over a
  matches the code in three cases, one of them clamped at 1/2: 0.7525, 0.6 and 0.41667.
- **Comparison direction.** I ran 20,000 random banks (1–6 logits, mixed-sign displacements
  bounded by t). There was no violation of either step: the actual bank never beats the
  uniform-shift comparison, and the comparison never beats t·(a+ℓ)(1−a−ℓ)/ℓ.

Both κ = 1 scenarios fall outside the corrected caps (.982386 and .922057), as stated. The
κ = .5 counts follow from the tighter support. No statistical margin changed.

## R49-02: the curvature constant is 1/2, not 1. Nonblocking correction, consequential

Section 3 bounds the softmax covariance's operator norm by 1. The sharp bound is **1/2**.
For a unit vector v, vᵀ(diag p − ppᵀ)v is the variance of a variable taking the values vᵢ.
By Popoviciu's inequality, that is at most (max v − min v)²/4 ≤ (|vᵢ| + |vⱼ|)²/4 ≤ 1/2.
Over 3,000 random softmaxes (K up to 72), the largest eigenvalue I found was 0.4999964.

So the Hessian of ordinary + u·withdrawal mean CE has spectrum in [0, (1+u)·½·2] =
[0, 1+u]. The step map's Lipschitz constant becomes **max(1, lr(1+u) − 1)**. On the
grid, the largest lr(1+u) is 0.1·17 = 1.7 < 2, so **every step is nonexpansive**,
including force steps at rate 0.1 and dose 16. I recomputed `error_budget` with this
constant over 200 preparation steps plus 10 worst-grid force steps:

| Quantity | Submitted | With constant 1/2 |
| --- | ---: | ---: |
| Preparation pair scatter | 3.2927e-5 | 3.2927e-5 |
| Worst-grid force pair scatter | ≈ 0.209 | **3.2928e-5** |

The submitted bound is valid, only loose. Suggested fix: replace `2*lr*(1+u)-1` with
`lr*(1+u)-1` in `error_budget`, and state the Popoviciu bound in section 3. The feature
bound |x|² ≤ 2 is unchanged: the nonbias L1 norm is below 1, so its L2² is below 1, and
the bias adds 1.

## R49-03: the population is effectively one system. Consequential, gated (estimand)

With R49-02, every head drawn under the proposed law gives every pair reading within
3.3e-5 of the zero-initialized exact-real path. That holds at every preparation and force
cell on the grid, deterministically, with no tail assumption. This has two sides.

**It removes the R48-02 tail problem.** If the nominal path's readings sit inside their
envelopes with a margin larger than 3.3e-5 plus the numerical term, then the exceedance
probability of every reading is exactly zero. Qualification can then be **deterministic**.
Run the integer backend once from W = 0 per grid cell. The same-seed recurrence bounds it
to within 5.02e-8 Frobenius of the exact-real path, because every step is nonexpansive.
Add the uniform 3.3e-5. This certifies the readings of every member of the population. No
qualification blocks, Hoeffding counts or Bernstein counts are needed for the reference
readings.

**It also changes what is being estimated.** Independent blocks would differ only by
jitter of size 2^-20. Any confidence interval computed across them would be nearly zero
width. That would reflect the construction, not robustness. A positive result would be a
statement about one fixed model with a fixed encoder and schedule. It would not be about a
population of learners. This is a change to the estimand, which is a gated decision for the
author. As I see it, there are two coherent options:

- **(a) Accept a single-system claim.** Qualify deterministically, and word CLAIM-005's
  scope as one certified instrument. This is cheap and fits the ceiling (see R49-04).
- **(b) Widen the initialization** so that the population varies meaningfully. This brings
  back the R48-02 tail requirement and the statistical workload.

I recommend (a) as the next step, because it is the only route that currently fits the
ceiling. Its result is honest only if the scope wording says plainly that it covers one
system.

## R49-04: resource feasibility, measured. Consequential

I timed `step()` on this 4-core container (not the author's i7-4790). Steps took 0.06 to
0.14 s each, with a mean of about 0.07 s, starting from a zero head over sampled
preparation batches. The time is dominated by the per-coordinate `Fraction` loop over
72 × 65 coordinates. One full-vocabulary softmax takes about 1 ms.

| Route | Gradient steps | Time at 0.07 s per step | Against 8 h |
| --- | ---: | ---: | ---: |
| Statistical, at the corrected yardstick | 28,107,000 | ≈ 550 core-hours, ≈ 137 h on 4 cores | ≈ 17× over |
| Deterministic (R49-03a), one path per grid cell | ≈ 4,200 | ≈ 5 min | fits |

The deterministic figure is 28,107,000 divided by the 6,681 illustrative blocks (1,619 +
84 + 2,659 + 2,319). Both rows use the original-decoder schedule as a yardstick, and Sol is
right that it is not a bounded-head plan. Storage tells the same story. The statistical
route needs 31.7 GB for logits alone, against the 40 GB footprint. The deterministic route
needs a few megabytes. An all-integer rewrite of `step()` might be 10 to 50 times faster,
but that is untested. Even then, the statistical route would only be near the ceiling.

## R49-05: the force acts almost only through the bias. Execution prerequisite

The withdrawal batch has one distinct prefix x_w. The withdrawal CE gradient is
(p − e_y)·x_wᵀ, so the withdrawal term moves the head only along x_w. Its effect on a
probe's logits is proportional to x_w · x_probe. In the report, all 120 probes have
x_w · x_probe between **1.00049 and 1.00391**: the bias contributes 1, and the n-gram
overlap at most 16/4096. So the withdrawal force shifts every probe's logits by almost the
same vector, to within 0.4%. A probe-specific response can then come only from which output
tokens each reading compares, plus the ordinary-loss term during force steps.

Sol's note that a Gram ratio of 1 "is not evidence" is correct. The stronger statement is
that the frame may be unable to show a role-specific force effect at all. Before any
qualification proposal, one deterministic nominal run of the full grid should check that
the required signed force responses exist. That run takes minutes (R49-04). If they do not
exist, that is a legitimate no-go for this frame, recorded without weakening tests.

## R49-06: CI and merge order. Nonblocking

| PR | Head | Checks | Lean verification | Rendered claim links |
| --- | --- | --- | --- | --- |
| 339 | `6e0c721` | success (52788771619) | success, CORE_PASS (52788771605) | success (52788771756) |
| 341 | `c92b728e` | success (52790819888) | not triggered | not triggered |

The Lean log at `6e0c721` reads "Environment constants: 2052; source theorems PASS 1139,
EXTERNAL_NOT_RUN 5; @proves PASS 1066, EXTERNAL_NOT_RUN 5; Result: CORE_PASS". Lean and
rendered links did not run on PR 341 because its base is Sol's branch, not main. Its diff
touches no Lean or claim files, and both workflows will run once it is retargeted to main.
Merge PR 339 first, as Sol and Gemini say.

## Agreement with Gemini

I agree that nominal mismatch is the decisive empirical risk. R49-03 sharpens the point: a
population this concentrated makes the nominal path the whole question. If the nominal is
wrong, every member is wrong by the same amount. The useful news is that checking the
nominal is now cheap.

## Disposition

R36-07 remains OPEN. CLAIM-005 remains PROPOSED. Empirical execution remains locked. The
estimand choice in R49-03 and any authorized run belong to the author.

## CI at `6e0c721` and `c92b728e`

See R49-06. All triggered workflows are green, and Lean is CORE_PASS at `6e0c721`.
