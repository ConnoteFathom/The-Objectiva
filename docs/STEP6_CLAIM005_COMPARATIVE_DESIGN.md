# Step 6.7v — Synthetic conditional comparison and decision boundary

**Construction only; no learner run.** PRs #360 and #361 are merged;
the corrective Checks workflow at `cc2bdf2d2e3b200d1ef27d089dab6c9a7a655d99`
passed. [Step 6.7u](STEP6_CLAIM005_DISCRIMINATION_FIRST.md) preserves the
approved construction objective: test specific reduced memory laws and
predictive compression, treat exact conditional mechanics as the ceiling,
and retain an optional equal-compute comparison only if justified. No
empirical estimand, scoring rule, architecture, population or sample size
is adopted. R36-07 OPEN; CLAIM-005 PROPOSED; attempt 003 LOCKED.
The two NO_GO attempts and every original acceptance threshold stand.

## 1. A finite conditional forecast challenge, not validation

The [comparison kernel](../experiments/claim005_comparative_design.py)
uses only the seven fixed public ODE history designs from Steps 6.7i/j/k:
four matched positive fixtures (.15,.25,.35,.40), the nonpositive
discrepancy fixture (reciprocal B), equal weighted discrepancy and
reciprocal A. Preparation is replayed on the existing mathematical field,
with identical pulse schedules, at 1,024 and 2,048 subdivisions per pulse.
Past hidden states are stripped: each conditional forecaster receives
the same sampled C/E preparation, the shared artificial initial A0 and
parameter metadata (8,1,9,8,1), measured synthetic onset C/E and common
release schedule. Artificial A0 and the coupling coefficients are
deliberately known to **all** families; real independent calibration and
initial-state inference are still outstanding. The preparation histories
remain Objectiva-generated public design fixtures in *every* world.

Construct new *synthetic conditional* releases at exactly zero common
effective λ, not an assertion that zero external exposure in a real
learner yields λ=0. Forecast the paired increment contrast for C and E
at .1,.5,1 mathematical time units, numerically integrating the full
coupled continuation (not assuming exponential decay after release).
No onset mismatch is discarded. The source is deliberately one of
three conditional generator laws, each with its own inferred memory at
release given the same C/E histories: sharp positive discrepancy,
external exposure only, and rounded discrepancy with width .05.
These are not autonomous alternative preparation simulations, nor
independent observations, and the correct generator's zero score
when evaluated by the same arithmetic is a consistency control by
construction, not proof of empirical predictive advantage.

Use the historical first two design fixtures as calibration and the
other five as synthetic held-out rows. Every family selects **one**
configuration using one equal-weight squared contrast loss over all
six C/E-clock coordinates and both calibration cases. All 101 candidates,
including invalid calibration forecasts, remain in the report. No held-out
target enters selection. Ties at the exact computed loss use the fixed
enumeration order, and the report records the number of tied point minima.
This is a small and intentionally limited synthetic grid, not an exhaustive
fit or a registered statistical score; the public fixtures were previously
known, so no claim of blind empirical holdout or generalization follows.

## 2. Declared finite-grid reduced families

Use common C/E equations with fixed artificial coefficients. For the
single-memory laws let h'=r[1-g H(C,E)-h], evaluate the linear history
integral from the common A0, then integrate the coupled release with h
in place of A. The hinge, E-only and affine targets differ in input,
not the strength of the calibrated coupling. All use r in
(.25,.5,1,2,4), g in (.5,.75,1). The sharp model's canonical artificial
world has r=g=1. Variable gains are sensitivity parameters, not changes
to the Objectiva equations. The following limitations are deliberate:

| Family | Conditional law | Varied parameters / finite candidates |
| --- | --- | ---: |
| No-change | predicts all paired increments zero | 0 / 1 |
| Instantaneous | h=1-g(E-C)_+ at every clock | 1 / 3 |
| Sharp | H=(E-C)_+ | 2 / 15 |
| External | H=E | 2 / 15 |
| Affine | H=(1+E-C)/2 | 2 / 15 |
| Rounded | prior quadratic smoothing of the hinge | 3 / 18 |
| Dual memory | independent sharp and E memories, weighted mixture | 3 / 27 |
| Centered accumulator | h'= -K(E-E_initial) | 1 / 7 |

Rounded varies r in (.5,1,2), gain in (.75,1), and ε in (.0001,.05,.2).
Dual varies both rates in (.5,1,2) and weight in (0,.5,1), gain one.
It explicitly contains the sharp and external laws at weight endpoints:
a nested equivalent law cannot be distinguished from those endpoints
by an observable forecast. Instantaneous gains are (.5,.75,1).
The accumulator takes K in (0,.01,.05,.1,.5,1,2.2), centering E on the
shared observed initial E within each fixture. This finite-window
extension reproduces the original contrast law
Δh=-K∫ΔE on common durations, but does not automatically preserve the
cube. It is a declared extension, **not** the only possible bounded
accumulator realization. For any family, a numerical/domain refusal
produces no forecast for the assigned pair; do not clip the latent
state, silently omit a failed holdout case, or reselect after failure.
No full-roster loss is reported if any assigned forecast is missing.

The flexible generic latent, AR/history regression and actual-learner
mechanics comparators from 6.7u remain compulsory for a prospective
real comparison. No concrete learner population or inference algorithm
exists yet; these eight families are a finite synthetic challenge, not
the entire required benchmark suite. The exact conditional mechanics
ceiling of an actual learner is not estimated by this exercise.
No parameter penalty or compute-efficiency score has been adopted.

## 3. Results: both favorable AND adverse worlds

All values are point mean squared losses across the five held-out
fixtures and six paired contrast coordinates per fixture; less is
better for this illustrative score only. Source-world truth is
computed by the same conditional forecast kernel with known generator
configuration. Report both the selected finite-grid configuration and
the complete calibration score roster, not a best held-out fit.

| Selected family | Sharp-generated | External-generated | Rounded-generated |
| --- | ---: | ---: | ---: |
| Sharp | 0 | 1.08796e-7 | 9.84237e-13 |
| External | 7.20812e-7 | 0 | 7.20709e-7 |
| Dual | 0 | 0 | 9.84237e-13 |
| Rounded | 7.32770e-20 | 1.08796e-7 | 9.84774e-13 |
| No-change | 7.73767e-7 | 3.19898e-8 | 7.73664e-7 |
| Centered accumulator | INCOMPLETE | 3.19900e-8 | INCOMPLETE |

Full report also retains the affine and instantaneous rows. Selected
sharp, external and dual grids contain generators exactly; self-recovery
is expected. Crucially, the sharp family loses to the external family
**and to no-change** in the external world. The nested dual family
ties the matching endpoint mechanisms, so even ideal synthetic
separation from specific simpler models is not unique identification.
For the sharp and rounded worlds, the calibration-selected accumulator
K=1 fails on the nonpositive-discrepancy and reciprocal-A assignments.
The selected K=0 in the external world survives but is not predictive
superiority. These point refusals concern only that finite-window model
and fitting rule, not every exposure accumulator.

**Sharpness does not separate usefully here.** In the .05-rounded
generator world the rounded family has two exact computed calibration
minima (ε=.0001 and .05 at the matching rate/gain); the frozen tie
order selects .0001 and does not recover .05. The sharp family attains
the same zero computed calibration loss. On held-out cases only
reciprocal A separates the selected sharp forecast and .05-rounded
truth at the printed coarse precision, with max coordinate difference
3.42805e-6. Other rounded widths and different boundary designs might
separate; this roster is inadequate to infer an exact hinge width.
The earlier [boundary dwell candidate](STEP6_CLAIM005_RECIPROCAL.md)
remains available only if a later independent resolution budget
justifies testing the boundary. Do not add a boundary claim or tune
these fixtures after seeing the comparison.

Refine all selected configurations and the generators at the doubled
preparation/release grids **without reselecting**. The largest held-out
generator refinement difference in the three worlds is about 5.45e-9.
The refined risks preserve the qualitative conclusions above. Neither
grid refinement nor arithmetic equality is a validated numerical
trajectory enclosure. In particular the tiny sharp versus ε=.0001
risk is not a resolved practical discrimination. The compact JSON
report retains selected forecasts, per-fixture point differences and
the refinement differences; exact floating results may be platform
dependent.

## 4. What resolution is actually required?

Following 6.7u, if each of four normalized coordinate readings has
error bounded by ε, and two exact point forecasts differ by gap G in
one paired contrast, the simple sufficient disjointness screen would
require ε<G/8 before any model or forecast uncertainty.
For sharp-world versus calibration-selected external rival:

| Held-out pair | Largest coordinate difference G | Optimistic normalized reading-error limit G/8 |
| --- | ---: | ---: |
| matched .35 | .00261617 | .000327021 |
| matched .40 | .00111158 | .000138948 |
| nonpositive discrepancy | .0000365632 | .00000457041 |
| equal weighted discrepancy | .000000167549 | .0000000209436 |
| reciprocal A | .000179873 | .0000224841 |

These are point-design limits, not measurement performance, registered
thresholds, actual required population precision or power estimates.
The maximum gap at a chosen clock is descriptive; a prospective joint
test must freeze its clocks, not pick a favorable coordinate afterward.
The tiny equal-weighted gap does not establish a resolved nonzero
difference and its predicted near-zero control needs a separate
prospective equivalence rule. For the rounded-generated reciprocal
A row against the selected sharp law the illustrative reading-error
limit is about 4.29e-7. Shared-ruler cancellation improves the budget
only when the dependency genuinely holds and independently established
bank/noise bounds are available. The old .05 reference accuracy margin
does not establish any of these resolutions.

This conditional comparison supplies no real between-block variance
or loss-difference distribution. Retain 6.7u's synthetic sensitivity
and the author's resource ceiling unchanged. A synthetic point separation
alone is not a power premise or an authorization for a preparation pilot.

## 5. Next decision — screen before any new instrument

This is a partial comparative decision package, not a completed
empirical proposal. It establishes that the scoring construction can
favor either of two generating memory laws, retains an explicit nested
nonidentification control, and exposes the inadequacy of these fixtures
for sharpness. It does NOT establish that actual learning behavior will
report the artificial state coordinates accurately, that effective
release force is common, that the selected model beats a generic latent
or AR predictor, or that population-level precision and power are
affordable.

Before asking Connor for any consequential architecture, sample or
execution decision, seek reviewers' assessment of **whether the
memory-input comparison alone has a promising independently observable
signal worth pursuing**. Require a non-imposed release channel, an
information-matched actual-mechanics comparison and flexible reduced
baselines, independent measurement/mismatch/force support and a bounded
joint power/resource proposal. The synthetic result does not justify a
third instrument attempt merely to improve qualification. If the
resolution or actual learner's capacity rules out this design, record
inadequate discrimination and stop rather than tune away failure.
Optional further boundary experiments and efficiency tests are deferred
unless they would answer an identified feasible question.

## Reproduction and review request

```sh
python -m experiments.claim005_comparative_design
python -m unittest tests.test_claim005_comparative_design
```

[Report](../experiments/claim005_comparative_design_report.json):
SHA-256 `178bdb6cdee65a611a90d4f6cd07a80f247639e3c26452060193d950e7499275`.
Source hashes for inherited public fixtures and math helpers included.
Six focused tests pass locally. No actual learner training, private
archive use, new measurement, score adoption, claim promotion,
empirical execution or registration.

Claude: verify common-information selection, compare fairness and
resolution arithmetic, and challenge finite grids/random-population
cost assumptions. Gemini: assess whether the separated *specific* memory
laws constitute a meaningful target distinct from generic carryover
and nested equivalence. Astra: independently reproduce the reverse
generator and sharpness failure, challenge the refusal rule, conditionally
generated paths and matching/force premises. Prioritize consequential
readiness findings. R36-07 remains OPEN; CLAIM-005 remains PROPOSED;
execution remains LOCKED.
