# Step 6.7w — Comparative safeguards and synthetic decision boundary

**Construction only.** Accepted PRs #363 and #362 are merged at
`96fcec72a4d404291062d456a1c49b28fd987d99`. This package responds to
Claude review 60 (R60-02 to R60-04), Gemini review 60, and Astra's
independent Step 6.7v review as relayed by the author. It does not adopt
a learner, a score, an estimand, a sample, a resolution requirement, an
experimental threshold, or an execution authorization. Both NO_GO records
and all earlier acceptance criteria remain intact. **R36-07 OPEN;
CLAIM-005 PROPOSED; attempt 003 LOCKED.**

## 1. What changed

Replay the same seven public history fixtures and the same two calibration
and five held-out names as Step 6.7v. The target is the six-coordinate
paired release-increment contrast (C and E at .1, .5, and 1 mathematical
time units). The synthetic sources are deliberately off the prior
rate/gain grids: sharp (.83, .89) and external (1.27, .84). Neither is the
canonical fixed-parameter Objectiva; these are reduced-family sensitivity
worlds. Compare each in two settings:

- **Conditional:** canonical sharp preparation, alternative source latent
  inferred from the full preparation at release. This is an artificial
  onset substitution, not an autonomous source world.
- **Autonomous:** the source generates its own preparation and release
  using the same latent state at the transition. In each of four named
  matched fixtures, fix branch I, fix the first pulse of branch II, and
  solve for its two intermediate amplitudes to match C/E to branch I
  at the preparation endpoint, with the last amplitude enforcing zero
  cumulative amplitude. Positive force is required. The design procedure
  is set before any release outcome, converges to 1e-11 at the coarse
  preparation resolution or records a refusal, and is not repeated at
  the refined resolution. The three control schedules are unchanged,
  **not** asserted to retain their original reciprocal/weighted matching
  properties under another source. All onset mismatch is retained.

The preparation steps per pulse are 128 and 256; the release steps per
unit are 100 and 200. Both forecasters receive **32 observable C/E readings
per pulse** (plus the initial reading) at the same cadence on both grids.
Artificial A0, the initial E reference, and the mathematical coupling
coefficients remain known to every family that uses them. Source-only
latent states and generator parameters do not enter fitting. In the
conditional worlds source truth replays the memory integral at the finer
integration cadence; in autonomous worlds it retains the integrated latent
state. Numerical refinement reuses the same schedule and selected
parameters, not a new fit. This is point arithmetic, not an enclosure.

## 2. Competing families and selection

Use the same bounded continuous-coordinate pattern search for all fitted
families: two generic normalized-box starting points (.33 and .67), initial
step .25, twelve rounds of coordinate proposals with step halving on
failure to improve, fixed lexicographic tie order within the sampled
points. Shared rate and gain bounds are [.25,4] and [.1,1]. Bounds for
unlike parameters differ by meaning but the optimizer works in the same
unit box. Trial counts and per-calibration-row refusal counts are retained;
the search is not a global optimum certificate, equal-compute benchmark,
or blind test. The public fixture roster and artificial source labels are
known by design. No held-out input or truth enters selection.

| Family | Free parameters | Interpretation |
| --- | ---: | --- |
| Zero | 0 | Zero paired contrast |
| Sharp | 2 | Positive-discrepancy leaky memory |
| External | 2 | External-only leaky memory |
| Affine | 2 | Affine discrepancy input |
| Dual | 5 | Weighted sharp and external memories with independent rates/gains |
| Bounded accumulator | 1 | Signed centered exposure integral with a bounded latent output |
| Terminal sharp / external | 2 each | Infer the onset latent from only four terminal C/E readings, then use the respective release law |
| Terminal drift | 0 | Extrapolate terminal paired C/E slopes |
| Observable history | 3 | Shared-coefficient regression on paired terminal slopes, onset differences, and preparation-mean differences |

The dual family has exact nested endpoints. In addition to the independent
search, evaluate both nested standalone calibration fits in the dual family
before held-out evaluation. Choose the lowest complete calibration loss,
retaining the search and both endpoint records. This guards against
mistaking optimization failure for a parsimony win. It is additional
structured search, not equal compute. Nominal five-parameter counting does
not imply five identifiable parameters at an endpoint.

For the bounded accumulator let z' = -K(E - E_initial), z(0)=0 and use
h = A0 + (1-A0)tanh(z) when z >= 0 and h = A0 + A0 tanh(z) otherwise.
This continuous bounded saturation admits both boundary A0 values and
avoids the earlier unbounded accumulator's cube defect. It is one declared
bounded alternative, not every realization of cumulative exposure.

Astra's terminal estimator uses the same four sampled readings as the
other observable models, with backward derivative

`C'_n = (11 C_n - 18 C_(n-1) + 9 C_(n-2) - 2 C_(n-3))/(6 dt)`

and reconstructs `A = (C' + gamma E C)/(alpha C(1-C))` at interior C.
A nonfinite/out-of-cube estimate is a refusal, never silently clipped.
The terminal and history regressions do not use the Objectiva coupling;
the two terminal-latent variants do. The history regression predicts
`b0*t*delta_slope + (1-exp(-t))*(b1*delta_onset + b2*delta_mean)`
coordinate-wise with shared coefficients in [-4,4]. This is a small
generic noncoupled observable-history baseline, not an exhaustive flexible
latent or AR comparison. Actual-learner conditional mechanics remains an
uncomputed ceiling. Exact boundary sharpness remains deferred.

Use the earlier illustrative unweighted mean squared contrast loss for
selection. Record a separate, **illustrative only** complexity score
`calibration MSE + 2*k*(3e-4)^2/12` (nominal parameter count k), and
both calibration rankings. The numerical scale and penalty are specified
for this synthetic diagnostic, not adopted as an empirical rule or a
statistical likelihood. Do not use held-out ranking to choose a family,
penalty, or parameters. Report full held-out loss only when every forecast
and source target in its roster exists; separately report the three named
control rows and their complete loss, including all numerical refusals.
The per-row point results remain visible even when an aggregate is absent.

## 3. What the controls show

All eight autonomous matching searches converged. Their maximum refined
C/E endpoint mismatch is 6.24e-7 (sharp) and 4.24e-11 (external); that is
numerical matching at a point, not a measurement certificate. The maximum
refined- versus coarse-source contrast drift is 1.90e-7 among the four
worlds. In the conditional external world, the largest C' jump is .616;
in the conditional sharp sensitivity world it is .0407. Both autonomous
worlds have exactly zero C' jump by construction (force does not directly
enter C'). This removes the particular conditional discontinuity
advantage identified by Astra, not every possible construction advantage.

Refined held-out MSE (five names, all six coordinates), no reselection:

| Selected family | Conditional sharp | Conditional external | Autonomous sharp | Autonomous external |
| --- | ---: | ---: | ---: | ---: |
| Sharp | 1.47e-9 | 1.47e-7 | 5.03e-11 | 7.33e-9 |
| External | 1.09e-6 | 3.92e-12 | 2.23e-6 | 5.20e-15 |
| Dual | 8.76e-9 | 3.92e-12 | 5.03e-11 | 5.20e-15 |
| Bounded accumulator | 8.39e-8 | 5.01e-8 | 1.71e-6 | 8.01e-9 |
| Terminal sharp | REFUSAL | REFUSAL | REFUSAL | 2.23e-9 |
| Terminal external | REFUSAL | REFUSAL | REFUSAL | 4.30e-12 |
| Observable history | 3.61e-7 | 2.41e-7 | 1.18e-6 | 6.63e-8 |
| Terminal drift | 1.05e-7 | 2.21e-6 | 2.38e-7 | 8.79e-8 |
| Zero | 1.16e-6 | 5.01e-8 | 1.10e-6 | 1.65e-8 |

All bounded-accumulator forecasts are complete in these four worlds.
The corresponding reduced sharp/external family wins their pairwise
comparison in all four. The dual is exactly tied to the matching
standalone in three worlds after the nested endpoint safeguard. Its
independent search calibrates better in conditional sharp but generalizes
worse than selected sharp. These are not unique-law results. For example,
nominal-parameter penalization favors the bounded accumulator on
autonomous-external calibration even though external memory predicts
the held-out release much more closely. This is a warning against
adopting a convenient penalty without a prospective justification.
The post-selection oracle-parameter observation-replay error ranges
from 3.21e-22 to 4.83e-12 across worlds, so the selected point fits include
optimizer error as well as observation cadence and dynamics error.

The aggregate also conceals substantial variation across the three fixed
control schedules. Compare their refined MSE separately:

| Family | Conditional sharp | Conditional external | Autonomous sharp | Autonomous external |
| --- | ---: | ---: | ---: | ---: |
| Sharp | 1.52e-9 | 8.39e-9 | 2.15e-11 | 1.22e-8 |
| External | 6.19e-9 | 1.94e-13 | 8.57e-7 | 8.63e-15 |
| Bounded accumulator | 6.19e-9 | 8.38e-9 | 2.66e-11 | 1.33e-8 |
| Observable history | 1.70e-9 | 2.79e-7 | 1.66e-6 | 4.19e-8 |

In autonomous sharp the bounded accumulator nearly matches the sharp
control-only loss despite much worse aggregate loss. In conditional
sharp the observable-history control-only loss is also close. Neither
observation shows precise reciprocal discrimination. The autonomous
control schedules are not matched to their original reciprocal
constraints and must not be credited as such.

The terminal-sharp and terminal-external versions both refuse the
nonpositive-discrepancy fixture in three worlds, because one unrounded
finite-difference onset estimate lies outside the cube. The refusal
is retained in the complete score. On the four valid autonomous-sharp
held-out rows the terminal-sharp maximum coordinate errors are 4.62e-6,
1.35e-6, 2.80e-7 and 1.42e-8 (equal-weighted, matched .35, matched .40,
reciprocal A), so the preparation integral's predictive necessity is not
shown by beating an incomplete rival. The terminal-sharp calibration loss
in this world is 7.81e-12, better than the selected sharp history model's
2.54e-9. In the autonomous external world terminal-external is complete
with 4.30e-12 aggregate MSE. These source-conditioned release variants
retain the shared coupling; they do not establish a complete independent
replacement. Cadence is important: for branch I of autonomous-external
matched .40 the terminal latent error is 2.40e-3 at 32 readings per pulse
and 3.77e-6 at 256. The source-only high-cadence diagnostic is not used
as a privileged forecast.

## 4. Resolution and variance sensitivity, not experimental power

At fixed selected sharp and external predictions, report the largest
absolute between-forecast coordinate difference for each held-out name.
Report separate source contrast size and the largest error of each model.
For a fixed nonzero gap d, known between-independent-pair coordinate SD s,
Gaussian errors and two-sided Bonferroni alpha .05 across 30 coordinates,
illustrate the sufficient normal z-sum sample size for 80% power:

`ceil(((Phi^-1(1-.05/(2*30)) + Phi^-1(.8))*s/d)^2)`.

Values use s=.001, .003, .01, with no power claimed for zero or refused
gaps. The largest coordinate is a synthetic design diagnostic, not an
independently registered primary outcome. This intentionally optimistic
calculation treats forecasts as fixed, ignores fitting uncertainty,
heterogeneity, correlation, imperfect matching, effective force and
measurement error beyond the assumed SD, and is not power for model
selection, a composite test or the actual population. No inference is made
from treating solver ticks as independent observations.

Separately apply independent additive Gaussian noise to the last four
observable C/E readings of both branches, 32 seeded draws per level
(0, 1e-8, 1e-6, 1e-4), using identical perturbed observations for each frozen
family with **no refit**. Any out-of-cube observed coordinate refuses that
fixture for every family; additional latent refusals are family-specific.
No clipping or favorable omission. Report complete and refused roster
counts, per-row refusals, and means explicitly conditional on a complete
roster (also for the control subset). This is localized readout stress,
not a model of the actual measurement process, calibrated selection noise,
or population variance. A/A variance cannot be inferred from these results.

The frozen sharp/external forecast separation changes by orders of
magnitude under consistent alternative preparation:

| Held-out fixture | Conditional external max gap | Autonomous external max gap | Illustrative pairs for autonomous external, s=.003 |
| --- | ---: | ---: | ---: |
| Matched .35 | 9.72e-4 | 2.19e-6 | 29,918,391 |
| Matched .40 | 7.93e-4 | 5.31e-7 | 506,771,689 |
| Nonpositive | 1.16e-4 | 3.25e-4 | 1,357 |
| Equal weighted | 8.10e-6 | 6.94e-6 | 2,972,290 |
| Reciprocal A schedule | 2.36e-4 | 5.84e-6 | 4,198,209 |

In the autonomous sharp world the largest matched .35 gap is 3.94e-3
(10 illustrative pairs at the same spread), whereas the external-world
matched positive gaps mostly disappear. This asymmetry is important:
a feasible favorable-world contrast alone is not a feasible two-sided
experiment. These pair counts use the stated hypothetical fixed-mean
Gaussian calculation, not estimated real resources. None constitutes a
registered threshold.

The autonomous external preparation drives terminal Candature in several
held-out rows near zero (matched .40 has a last-four-reading minimum
about 7.69e-9). With the declared additive noise, at 1e-8 only 14/32
draws have complete histories for sharp, external and observable-history;
neither terminal variant completes a draw. At 1e-6 and 1e-4 all 32
complete-roster attempts refuse for every tested family. This is an
observation-domain stress outcome, not proof that a bounded measurement
instrument would necessarily fail. In the autonomous sharp world, at
1e-6 the sharp history predictor completes 32/32 draws with conditional
MSE 5.23e-11, while the terminal-sharp predictor completes only 9/32
(conditional MSE 1.51e-8). At 1e-4 the corresponding counts are 32/32
and 2/32. The terminal refusal at zero noise does not become a success
just because perturbations occasionally move the estimate into domain.
The conditional means are not comparable as unconditional risks.
The synthetic evidence therefore identifies onset-domain and
discrimination obstacles in addition to Claude's unresolved between-block
variance.

## 5. Decision and obligations

This package narrows but does not discharge the discrimination obligation.
A favorable complete loss does not establish unique mechanism
identification, and a competitor's refusal is not evidence that it was
beaten. Alternative-generated preparation changes the separation itself.
The original reciprocal intent must be independently established in any
future autonomous matching design; fixed control schedules are not a
substitute. The synthetic comparison uses known coupling, known A0,
artificial force and a small public roster. More expressive independent
observable-history and generic latent comparisons, actual learner clock
and measurement correspondence, parameter/noise uncertainty, and
population-level power remain open.

Recommendation: no attempt 003 execution or new empirical instrument.
Before a variance pilot, determine whether an independently realizable
candidate learner can preserve the necessary discrimination and control
matching, and whether measurements can remain well-defined at its onset
coordinates. An A/A pilot is a separate decision requiring the author's
explicit authorization and a prospective variance rule; it estimates
same-history variance, which cannot automatically stand in for A/B
contrast variance or a heteroscedastic population. Claude's suggested
.003 spread / .0003 coordinate precision are not adopted here. Retain
the execution lock and the two NO_GO records.

Reproduce with `python -m experiments.claim005_comparative_controls`.
The machine-readable report contains source hashes, all four worlds,
source-only discontinuity and cadence diagnostics, all calibration and
held-out rosters, selected parameters, nested endpoint checks, model
losses, numerical refinement and the noise/power sensitivities. Run
`python -m unittest tests.test_claim005_comparative_controls` for the
focused checks.
