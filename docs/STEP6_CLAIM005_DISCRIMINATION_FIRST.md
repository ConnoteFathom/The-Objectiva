# Step 6.7u — Discrimination-first decision design (proposal only)

Connor agreed on January 1, 2027 to preserve the engineered actuator and
redirect the investigation toward predictions that can distinguish the
Objectiva from competing mechanisms. This is a construction proposal for
independent examination; it does NOT adopt a new estimand, register a
sample, authorize a third attempt or change a canonical claim. PRs #358
and #359 are merged; the corrective Checks workflow at
`a60f894e01502fff388173ac8527ebbe96c66ad0` completed successfully.
Preserve the original and corrective review records separately; do not
infer unstated independent approval of the corrective revision from CI
or merger.

R36-07 OPEN; CLAIM-005 PROPOSED; attempt 003 LOCKED. No training, new
measurements, private archive access, or empirical execution in this work.

## 1. Stop rule for the existing apparatus

[Step 6.7t](CLAIM005_ACTUATOR_READINESS.md) conditionally establishes
readiness of some candidate configurations, not qualification. Attempt
001's anchor NO_GO and attempt 002's force NO_GO remain unchanged.
A third run could establish a useful qualification result, but would not,
by itself, test a theory-specific prediction: E attenuation is imposed
by the actuator, the direct C pair is invariant by construction, and
the exact-state mechanics null computes the entire deterministic
trajectory. A favorable result has no independent evidentiary weight for
the imposed response. Retain the candidate, all controls and original
gates. Do not spend the author's resources on a merely redundant
qualification run without a concrete downstream need.

## 2. First discriminating target: matched-history release, not a new
force-conversion gate

Retain the previously reviewed
[Ambiture](STEP6_CLAIM005_AMBITURE.md),
[boundary](STEP6_CLAIM005_BOUNDARY.md) and
[reciprocal](STEP6_CLAIM005_RECIPROCAL.md) constructions. These give a
specific candidate with a signed prediction, not just a phenomenon that
generic learning also exhibits.

At an exactly matched interior state (C,E), clone-derived histories with
a common initial A and equal preparation duration T satisfy

    ΔA = -η ∫_0^T exp[-η(T-s)] Δ[(E-C)_+](s) ds
    ΔC' = α C(1-C) ΔA.

The C equation does not contain instantaneous λ. Thus the C derivative
contrast at the matched onset does not require a common numerical λ
conversion, unlike the previous first-update E force gate.
If release λ is equal, there is also the linked

    ΔE' = -δ E(1-E) ΔA.

If λ is not equal the second identity has an additional
-β E Δλ term. For imperfect C/E matching the exact mean-value bounds
from 6.7i still apply, with the appropriate force mismatch term for E.
Neither the direction identity alone nor a nonzero C effect establishes
Ambiture; an external-memory or generic latent learner can do both.

Propose a common *no-external-intervention* release window following
different histories. Zero external event input is observable, but
identifying it with λ=0 is a separate operational premise; do not simply
assume that the ordinary learning stream realizes zero effective force.
The onset C identity survives even uncertain λ, but finite-time C
predictions depend on evolving E, so the full release input law must
still be established for coupled finite-window predictions. Recompute
the designs for the chosen release schedule before registration; the
earlier positive-force model trajectories are not zero-force forecasts.

The target is a complementary examination of the memory/coupling law.
It cannot replace the original five simultaneous feature tests or close
the population force-conversion obligation R36-07. In particular, it is
not a new way to declare CLAIM-005 passed. No new feature gate is added.

## 3. Candidate system and intervention contract

Propose investigating a small neutral-descriptor learning task **with a
trainable shared representation**, not the fixed linear head alone.
This is a candidate for review, not architecture adoption. Keep the
independent prompt families and full-vocabulary checks developed for the
old instrument where applicable. Represent C and E independently by
held-out response queries; certify their interpretation, target-level
accuracy, cross-channel interference, and denominator validity on the
candidate rather than transfer the old anchor PASS.

Use externally specified schedules of ordinary neutral evidence and
contrary descriptor/rating evidence (counts, labels and presentation
order specified independently of the learner's responses). Give clone
pairs the same initial state, length, clock, total exposure assignment,
ordinary training rule and release rule. Vary the order and dose of
exposure within preparation. At release stop contrary exposures and use
the same frozen ordinary learning rule in both branches. No direct
probability clamp, Objectiva-derived target, A proxy computed from
E-C in the learner, parameter selected from release results,
history-conditioned learning rate, or response-dependent feedback that
embeds the forecast. Any hidden-state readout used to test the theory
must be independently operationalized.

Pre-outcome analytical capacity screen: the candidate must permit
different post-release C behavior from different histories at the same
measured C/E, and not enforce the Objectiva sign or magnitude. Show
that through its unconstrained reachable hidden-state directions or
counterexamples on artificial states, **not through a training run
on the proposed frame**. Check ordinary mechanics can generate both
signs or null behavior in admissible artificial examples where possible;
an invariant or directly imposed C response is a NO-GO for this target.
A model that permits a response need not actually learn it. Neither a
specific nonlinear architecture nor its optimizer is approved here.
If the old representation offers sufficient non-imposed capacity, it
may be reconsidered; do not start another series of scaffold tuning
without a prediction that can survive the checks below.

## 4. Reciprocal design and strict information equality

Preserve positive discrepancy, nonpositive discrepancy, varied timing,
and the reciprocal paired assignments:
- A: equal integrated E but different exponentially weighted positive
  discrepancy, predicting nonzero ΔA against the simple accumulator.
- B: equal retained weighted discrepancy but different integrated E,
  predicting zero ΔA against the simple accumulator's nonzero contrast.

Equal total assigned external exposure is different from equal
integrated E; require each separately where the fixture calls for it.
The existing model fixtures are evidence of mathematical possibility
only. Achieving approximate matching in the actual learner is not
established. Matching and assignment must be blind to release results;
use a prespecified tolerance supported by measurement uncertainty,
and keep all unmatched, censored, missing and failed pairs. Never use
an outcome to choose the matched histories. Parameter and uncertainty
draws for α, δ, η and other rates are fixed from separate calibration;
share them across all histories rather than refit them on release.

Proposed forecasting contract (NOT a registration):
- Both Objectiva and every rival receive the same declared calibration
  blocks, feature/architecture and training-rule descriptions, assigned
  schedules, observed preparation histories and onset observations.
  Predict the held-out release without seeing any of its outcomes.
  This is conditional continuation, not an autonomous prediction of
  preparation or retrospective fitting to a measured release.
- Calibration, design selection and held-out evaluation use disjoint
  independent clone-pair blocks; randomize the hidden initialization or
  nuisance variation by a prospectively specified population rule.
  Preserve independent full-state custody for replay but deny *all*
  predictive models internal test weights, seeds, exact updates and
  latent state beyond the shared observable calibration contract.
  Merely hiding weights is insufficient if those weights are reconstructible
  from the public seed and complete deterministic preparation. Verify
  that the state is not exactly reconstructible from disclosed information,
  or acknowledge the exact mechanics forecast as the equality ceiling.
- The actual-mechanics comparator knows the true transition and
  population-generation rule and may propagate any hidden-state ensemble
  inferred using the same calibration observations and public schedules.
  Do not handicap it by withholding the transition, insisting on a wrong
  latent distribution or forcing it to be a memoryless model.
  The full-state replay (where available) is an implementation oracle,
  never an independent competing forecast under unequal information.
- Retain instantaneous closure, exposure accumulator/fading E memory,
  generic 1D and higher-dimensional latent dynamics, a flexible observed
  history/AR baseline, ordinary optimizer/learning mechanics and relevant
  feedback rivals. Each declares parameterization, bounds, free
  parameters/priors, fitting rule and resource budget on shared calibration
  blocks. A rival reproducing the same observable conditional law is
  indistinguishable under this contract; do not relabel it as defeated.
  The finite-history accumulator contrast is not by itself a complete
  autonomous latent model; supply a coherent conditional finite-window
  forecast or explicitly limit its scope to the onset contrast.

## 5. Resolution before apparatus construction

Avoid making an instantaneous noisy derivative the primary statistic.
For a held-out common release horizon h, a candidate paired observable is

    Y_C(h) = [C_II(h)-C_II(0)] - [C_I(h)-C_I(0)],

with the analogous Y_E(h); forecast the entire vector at a small set of
clocks fixed before the held-out release. Use full coupled evolutions,
not an exponential decay assumption for ΔA. The onset direction and
magnitude remain linked mechanistic diagnostics. A future comparison
could use joint fixed-weight squared prediction loss on those bounded
coordinates (conditional-mean forecasts), one independent clone-pair
block as the unit. Weights and failure handling must be frozen from
calibration, with paired loss contrasts and simultaneous uncertainty.
No score, horizon, margin or sample size is selected by this proposal.
If the goal changes from mean prediction to predictive distributions,
register the corresponding scoring rule and estimand separately.

A simple sufficient *screen*, not a test or a necessary power condition:
if each of the four C readings has absolute simultaneous error ≤ ε,
then the observed Y_C differs from the exact Y_C by ≤ 4ε. If competing
predictions have centers μ_O, μ_R and certified half-widths r_O,r_R
(including onset, history integration, fitted parameter, matching and
numerical uncertainty), their possible measured-contrast intervals
are disjoint when

    |μ_O-μ_R| > r_O + r_R + 8ε.

This follows by triangle inequality and expansion of each forecast
interval by 4ε. Shared-ruler covariance may give a tighter bound, but
cannot be presumed. Overlapping intervals do not establish equality
of distributions or rule out a sufficiently powered population test.
This conservative resolution screen targets designs that could yield
a useful decision without expensive collection.

Illustrations from the **public, existing synthetic** reports only
(not attempt-001/002 measurements). In the 6.7i C=.25 fixture the
Objectiva's point C difference at release +.1 is .001214139 and at
+1 is .014886447; onset mismatch is below 8e-12. Against an ideal
exactly matched instantaneous-closure zero contrast, ignoring all
forecast uncertainty, corresponding upper reading-error limits for this sufficient screen are roughly .000152 and .001861 respectively.
The 6.7k reciprocal A fixture has much smaller C separation at +1
(approximately 8e-5), giving a budget of order 1e-5 against an
exact zero-contrast comparator. Its actual finite-window accumulator
forecast must be constructed and could differ from zero after onset;
the zero comparator is only illustrative, not a prediction assigned
to that rival. These point numbers are not numerical certificates or
power estimates, and the old positive-force release schedules are
not predictions for the proposed no-intervention release. They
illustrate why .05 anchor accuracy alone cannot certify resolution.
Do not reduce a margin based on these illustrations; estimate honestly
whether a prospectively fixed design is resolvable before running it.

## 6. One decision package, not indefinite instrument tuning

Before further substantial construction or expenditure, return a single
comparative design package to the author:
1. Explicit common observation/transition information contract, candidate
   no-intervention mapping, and the full conditional forecast families.
2. A synthetic **mechanism-discrimination screen** with the frozen
   public comparison fixtures, including reciprocal positive and negative
   cases; challenge rival parameter matching across the linked predictions.
   An admissible rival matching the joint conditional pattern remains
   unseparated; favorable isolated features cannot exclude that rival.
   Distinguish exact equivalence, insufficient
   measurement resolution, and a genuine prospectively separable forecast.
3. Candidate architecture capacity and interference screen, independent
   measurement/matching support, forecast and observation uncertainty,
   and a resource/power plan using the author's existing 8 h, 6 GB,
   40 GB, 60 GB free, zero-additional-expenditure ceilings. No claimed n
   or power absent actual premises; resource failure is a result.
4. Only if a real discriminating test remains feasible: ask the author
   explicitly to approve the new prospective estimand, registration and
   subsequently the single bounded execution. No empirical data or
   exploratory training is authorized in this design.

If the candidate cannot support separable predictions with the
available measurement resolution or budget, record INCONCLUSIVE /
inadequate discrimination and preserve the instrument for a future
independently justified qualification purpose. Do not repeat attempt 003
or successively relax a threshold to obtain a passing result.
A superior restricted-information forecast, if ultimately observed,
would establish predictive usefulness within the tested population
and contract, not unique identification of Ambiture or clinical/human
validity. The original CLAIM-005 feature record is unaffected.

## Review request

Claude: challenge the equal-information contract, the learner's capacity
to show non-imposed C response, and the practicality of the resolution
screen. Astra: challenge the force-free onset argument, finite-window
contrast/error bound, the matched-history selection procedure and
stronger rival counterexamples. Gemini: challenge construct validity,
competing-model fairness and what a positive finding could mean.
Prioritize objections that change whether a discriminating test can be
built; defer optional generalizations. No empirical execution requested.
