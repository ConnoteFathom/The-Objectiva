# Step 6.7x — Final synthetic screen result

**Decision: INADEQUATE_DISCRIMINATION_FOR_THIS_SCREEN.**
Recommendation: conclude the planned Step 6.7 synthetic investigation
without an empirical instrument or variance pilot. Independent examination
and the author's acceptance remain required. R36-07 OPEN; CLAIM-005
PROPOSED; attempt 003 LOCKED. Both previous NO_GO records and original
criteria stand. No governing equations, claim statuses, empirical scores,
thresholds, populations, samples or experimental authorization change.

Prospective plan commit: `1cbf3e1331fc949386e44c5949ed3a71664cdaa4`.
The [frozen plan](STEP6_CLAIM005_FINAL_SCREEN_PLAN.md) and
[configuration](../experiments/claim005_final_screen_plan.json) were
committed before the first new trajectory computation. Configuration
SHA-256:
`2c132621daf60747ebbf939f0ea62013336138674a5ce92f4c019c1d83ed49a1`.

## 1. Design search

All 96 predeclared attempts retained, including nonconvergence, active
test failure, numerical and control refusals. No design or decision
criterion was relaxed and no additional candidate was added. No release
contrast was used for design choice: the preparation-only match and
release interior membership gate were applied at the two specified grids.

| Source | Design mode | Search refusal | Gate refusal | Admissible |
| --- | --- | ---: | ---: | ---: |
| Sharp | Matched | 2 | 14 | 0 |
| Sharp | External null | 7 | 9 | 0 |
| Sharp | Hinge null | 11 | 5 | 0 |
| External | Matched | 0 | 10 | 6 |
| External | External null | 11 | 3 | 2 |
| External | Hinge null | 12 | 4 | 0 |
| Total | | 43 | 45 | 8 |

All 28 converged sharp-world schedules fail the declared active-discrepancy
gate (some also fail the release interior or reciprocal control properties).
This does not mean the two laws have zero individual or paired input
difference. For example, among the matched sharp schedules the largest
minimum-across-audit-grids absolute weighted-min contrast is about
1.23e-3, exceeding the 1e-4 floor; the additional prescribed hinge
activation or both-hinge-on route is not satisfied. The active gate is a
sufficient screen for this design, not a necessary mathematical condition
for every feasible trajectory. No inference about nonexistence outside
the finite search is warranted.

The external source has eight admissible schedules but only four meet the
frozen assignment rules: two calibration slots in the first initial-state
partition, one matched holdout in the second and one external-null control.
The second matched slot and hinge-null control are absent. The sharp source
has no assigned slots. No retrospective pooling or reassignment is allowed.

| External assigned slot | Initial index (zero-based) | Duration | Relative first pulse | Refined endpoint mismatch | Refined weighted-min contrast |
| --- | ---: | ---: | ---: | ---: | ---: |
| cal0 | 0 | .25 | .15 | 6.67e-10 | -1.66e-4 |
| cal1 | 0 | .25 | .30 | 2.68e-9 | -3.26e-4 |
| matched0 | 2 | .15 | .30 | 2.42e-10 | +1.00e-4 |
| external_null | 1 | .25 | .15 | 3.27e-10 | -2.41e-4 |

These are genuine autonomous preparation point matches, not certified
reachability or continuous enclosures. The matched0 branch pair activates
the crossing route (hinge-on fractions .372 and .515); the remaining three
assigned pairs exercise the weighted-C route with both hinges on. The
external-null control is rematched under its own generator. The resulting
source world stays in the interior at all recorded preparation and release
grid points; no boundary-exit result is credited as a discriminating
design. The source-only sum-of-amplitudes construction and computed
cumulative forces are retained for inspection.

## 2. Partial external-world comparison; no aggregate winner

The sharp source cannot be calibrated under the frozen rule; its dense
and sparse comparisons are explicitly not evaluable. The external
source has both calibration rows, so all 14 candidate families are fit
on the declared inputs only. The two existing external held-out rows
remain separately visible. Missing matched and reciprocal slots mean
no complete matched-only, reciprocal-only or full-roster score is emitted
in either cadence. The table below is **per-row RMSE (six coordinates)**,
not a complete-roster superiority claim.

| Forecast | Dense matched0 | Dense external_null | Sparse matched0 | Sparse external_null |
| --- | ---: | ---: | ---: | ---: |
| Sharp history | 1.23e-5 | 3.50e-5 | 1.83e-5 | 1.99e-5 |
| External history | 8.86e-6 | 7.31e-6 | 1.07e-5 | 7.58e-6 |
| Nested dual | 9.60e-6 | 4.98e-6 | 1.07e-5 | 7.58e-6 |
| Zero | 1.08e-5 | 1.70e-5 | 1.08e-5 | 1.70e-5 |
| Strict terminal/external | 4.56e-6 | 5.58e-6 | 5.17e-3 | 2.58e-3 |
| Interval terminal/external | 1.18e-6 | 1.76e-6 | 1.08e-5 | 1.70e-5 |
| Interval/simple relaxation | 1.62e-6 | 4.18e-6 | 1.08e-5 | 1.70e-5 |

In the dense partial external comparison, the interval-terminal external
variant predicts both existing held-out rows more closely than the
corresponding history law. Simple interval relaxation also predicts them
more closely. At the sparse cadence the uncertainty-aware terminal
interval is the entire [0,1] range on both branches of both existing
rows; strict terminal reconstructions remain available to every family
but are inaccurate as release predictors on these two rows. The
external history model's row errors improve over simple relaxation on the
sparse inputs, but matched0 is almost indistinguishable from zero. The
selected nested dual endpoint ties the sparse external history model on
both rows. This is not evidence of unique governing-law identification,
nor an empirical training or variance result. Sparse data do not confer
an exclusive information advantage on any family.

Integral replay uses trapezoids on each family's common observable grid in
this implementation (including the five-pulse sparse control with an odd
number of intervals); source diagnostic integration uses the inherited
Simpson procedure on its even solver grid. This transparent implementation
choice was made before new trajectory computation. It is not an
independently certified integration enclosure.

## 3. Quantitative closure and uncertainty

The two available sparse external held-out rows have the following
prospective fixed-forecast sensitivity values. The smallest separation
from any eligible rival at each coordinate is computed before taking
the maximum over the six coordinates, rather than selecting an easy rival.

| Row | Max smallest-rival gap | Combined diagnostic envelope | Gap minus 3 times envelope | Pair budget |
| --- | ---: | ---: | ---: | --- |
| matched0 | 1.08e-7 | .14104 | -.42313 | Not resolved |
| external_null | 1.83e-5 | .03211 | -.09631 | Not resolved |

Both residuals are nonpositive, so no finite positive pair estimate is
reported at any of the named hypothetical spreads. The absent rows are
explicit failures, not zero-valued scores. The existing sparse intervals
pass the width floor individually, but the roster-wide width gate cannot
be satisfied for absent designs. The large envelopes include observed
forecast instability under strict-versus-interval inference, finite
optimizer-start differences, coarse/fine drift and seeded readout stress;
they are not an estimate of empirical between-block spread.

The missing slots alone prevent the prospective positive decision. The
sparse partial-row separation also does not clear the prospective
diagnostic error budget. Do not interpret the missing full score as either
an Objectiva victory or a defeat relative to all possible alternatives.
In particular no actual population variance, registered pair count, or
power for fitted-model selection has been estimated.

The strict terminal predictor is kept distinct from the interval predictor.
The interval is conditional on the known artificial coupling, cube
dynamics, force cap, finite derivative bounds and stated observation
interval. It is deliberately conservative. No physical observation is
clipped; the logit stress shares each perturbed observation across all
competitors. Conditional completeness and max-shift diagnostics are
retained for each selected row/family/level. No uncertainty bound is
claimed for unrestricted Gaussian noise, and no finite pattern search
certificate is asserted.

## 4. Disposition and reproducibility

The frozen binary closure chooses inadequate discrimination in this
screen. Both source worlds would need the complete admissible comparison
with a positive resolvable margin, not merely favorable row-level loss
in one world. The interior-constrained alternative search improves over
the prior near-zero design on some external rows but does not supply the
required matched and reciprocal roster across both worlds. Further
unplanned searches risk outcome-informed tuning and are not recommended.
The earlier evidence, adverse results, and mathematical claims survive
within their own scope; actual learner correspondence and population
power remain unestablished.

The implementation and report retain all attempt reasons, signed weighted
integrals and activation diagnostics, fixed schedules, assignments,
release grid extents, strict and interval terminal results, calibration
trials, selected parameters, nested endpoint checks, source and forecast
refinement, model forecasts, conditional logit stress and closure reasons.
No score is calculated for absent designs. Reproduce:

```sh
python -m experiments.claim005_final_screen
python -m unittest tests.test_claim005_final_screen
```

Report SHA-256: `cf1319a6ad0f8d044c9b74b5115b80d2d4527b3221d04ffc13a736ae18016e33`.

After the first report, a reporting/closure-accounting correction added
the explicitly computed cumulative force values and ensured that any
strict terminal predictor valid on an individual row or complete subgroup
remains a comparator there even if another assignment is missing. No
plan number, design search or fit changed; the same frozen screen was
rerun. This correction does not change the binary decision. The final
report, rather than the initial diagnostic, is the submitted artifact.
