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


## 7. Review 59 reconciliation — January 1, 2027

Claude/Gemini [review 59](https://github.com/ConnoteFathom/The-Objectiva/pull/361)
and Astra's independent examination of `9ffe7bd` approve the design
within scope. Connor approved the recommended construction direction:
reduced-model memory-law discrimination and predictive compression as
the principal scientific question; exact conditional mechanics as the
ceiling; equal-compute efficiency an optional secondary diagnostic only
if practical. He delegated the variance approach and approved using
synthetic sensitivity first, with no pilot. This is approval to develop
and independently examine the proposal, not an adopted estimand,
registered test or authority for a learner execution. The clarifications
below supersede any earlier ambiguity about an achievable superiority
over exact mechanics or requiring exact observational matching.

### 7.1 R59-01 and Astra:S6.7u-05 — The ceiling, not a rival to defeat

For common permitted information I, let m(I)=E[Y|I] under the true
generative and observation law, including the frozen matching or
selection procedure. For any I-measurable square-integrable forecast f
and fixed positive semidefinite scoring matrix W,

    R(f) = E[(Y-f)^T W (Y-f)]
         = R(m) + E[(m-f)^T W (m-f)].

Expansion and the conditional mean-zero cross term prove the identity.
Even withholding exact states cannot give f a strictly lower population
expected squared risk. Providing a true transition and population rule
does not guarantee that a finite-compute implementation can compute
m exactly; distinguish the theoretical ceiling from its approximation.
A practical victory over an approximate inference algorithm is not
superiority over the true conditional mechanics.

The approved *construction objective* is to test whether the Objectiva
is a compact model of history dependence that competing declared reduced
memory laws miss, with equal information, independent calibration and
held-out scoring. Count free parameters, declare allowed fitting
budgets and compare predictive complexity fairly; an observationally
equivalent rival is not defeated. For intuition, if baseline risk R_B
is strictly above the exact ceiling risk R_* = R(m), the fraction of
available skill captured by R_O is (R_B-R_O)/(R_B-R_*). It can be
negative; at population level it cannot exceed one. It is undefined if
the baseline leaves no positive improvement room. A finite estimate
can be unstable or exceed one; an approximate mechanics risk must not
be relabeled as R_*. Only report this as a benchmark description if
the risks are actually estimable, with uncertainty. Equal-compute
comparison is optional and separate (declare time/memory/operations
budget, hardware and calibration information for every model). Do not
require computing an intractable exact ceiling or open an extra
experimental branch solely to estimate it. No risk score, penalty,
skill threshold or superiority condition is registered here.

### 7.2 Astra:S6.7u-01/02 — Finite-time order and a force-mismatch safeguard

Reconcile the proposed stronger result. With positive shared parameters,
C,E interior initially, initial A in [0,1], and common nonnegative
locally bounded effective λ(t), the cube is invariant; C,E stay
interior for finite positive time. In (C,-E,A), the field is cooperative:
the C equation is nonincreasing in E and nondecreasing in A, the E
equation is nonincreasing in A, and the Ambiture target
1-(E-C)_+ is nondecreasing in C and nonincreasing in E. These sign
conditions hold even at the hinge (use monotonicity rather than a
derivative there). Local Lipschitz dependence and the standard
comparison argument give order preservation. Start at equal C,E and
A_II>A_I. Then H_II≤H_I, so

    ΔA' ≥ -η ΔA,
    ΔA(t) ≥ exp(-η t) ΔA(0)>0.

Write q_I=C_I(1-C_I). Subtract the C equations, holding branch I's
logistic factor for the ΔA term:

    ΔC' = α q_I ΔA
           + [α A_II(1-C_II-C_I)-γ E_II] ΔC
           + γ C_I(E_I-E_II)
         ≥ α q_I ΔA - (α+γ) ΔC.

For interior C_I, log(q_I)'=(1-2C_I)[α A_I-γ E_I/(1-C_I)].
When C_I≤1/2 this is ≥-γ, using
(1-2C_I)/(1-C_I)≤1. When C_I≥1/2 it is ≥-α (the E term is
nonnegative). Thus q_I ≥ q_I(0) exp[-max(α,γ)t].
Integrating the scalar difference inequality establishes

    ΔC(t) ≥ α C_0(1-C_0) ΔA(0) exp[-(α+γ)t]
              ∫_0^t exp[(min(α,γ)-η)s] ds >0  for t>0.

The corresponding E difference (E_I-E_II) has a strictly positive
source δ E_I(1-E_I) ΔA and a bounded scalar coefficient on each
finite interval, giving E_II<E_I by integration. This derives
Astra's order under its precise assumptions; no Lean formalization
or measured-system claim is made. The magnitude of the common force
need not be known for the sign result. The full magnitude/path
forecast still requires the appropriate input law.

Critically, identical assigned exposure events do NOT establish common
effective λ. Astra's fixed synthetic counterexample is reproduced
with the repository's existing RK4 helper at 32, 128, 512 and 2,048
steps on h=.1. Parameters (8,1,9,8,1), branches (.25,.5,.75)
and (.25,.5,.75048):

| Effective (λ_I,λ_II) | ΔC(.1), point |
| --- | ---: |
| (0,0) | +.000072484 |
| (.02,0) | -.000038158 |
| (1,0) | -.005348394 |

The onset ΔC'=+.00072 in each case. At equal observable onset, the
force-mismatch term in ΔC'' is γβCE Δλ, obtained by differentiating
the C equation through E'. The point integration is not an enclosure.
A valid finite-time test must establish common effective forcing or
bound discrepancies; the weaker instantaneous C relation alone is
force-free. No bypass of the force gate for the original CLAIM-005.

A conservative sufficient planning margin for *approximate* matching
and bounded force discrepancy follows from the existing 6.7i field
Lipschitz estimate L=max(1.25α+2γ, βΛ+1.25δ,3η), with Λ an upper cap
on both forces. Compare branch II to a hypothetical II' starting at
branch I's C,E with II's A and using branch I's force. The cube
Lipschitz estimate and the forcing difference bound β|Δλ| (E≤1) give

    ||II(t)-II'(t)||_∞ ≤ ε0 exp(Lt)
                + β ∫_0^t exp[L(t-s)] |Δλ(s)| ds,

where ε0=max(|ΔC(0)|,|ΔE(0)|). Subtract this bound from the common-force
C lower bound above for a sufficient positive endpoint difference.
For the paired increment contrast Y_C also charge |ΔC(0)|.
Parameter, history-kernel, ruler and numerical uncertainties need
additional accounting. This may be extremely conservative; failure
of this screen is not a direction-reversal proof. It makes the
dependency explicit without adopting a force cap or tolerance.

### 7.3 R59-03/05/06 and Astra:S6.7u-04 — Conditional forecasts without
manufactured matching; division-free joint coupling

Use the shared observed history and measured onset intervals directly
for the quantitative conditional continuation comparison. Do not
require exact C/E matching for every held-out pair; use matching only
as a design-efficiency device or for the special order/direction
diagnostics. Clone A0 and equal duration cancel initial A in the
difference of the kernel, although absolute autonomous/conditional
release trajectories still require baseline latent and parameter
inference. Do not erase residual mismatches. In particular the exact
onset decomposition at unequal states is

    ΔC' = α C_I(1-C_I) ΔA
         + [α A_II(1-C_II-C_I)-γ E_II] ΔC - γ C_I ΔE
    ΔE' = -δ E_I(1-E_I) ΔA
         + [δ(1-A_II)(1-E_II-E_I)-β λ_II] ΔE - β E_I Δλ.

Thus at exactly matched C/E and common effective λ,

    α C(1-C) ΔE' + δ E(1-E) ΔC' = 0.

Retain this division-free cross-context coupling as a central
mechanistic diagnostic with α,δ calibrated on separate blocks. It does
not require η, A0 or zero common λ. At unequal onset or unequal force
the displayed mismatch terms must be accounted for with uncertainty;
a finite secant is not the instantaneous derivative. A zero-compatible
parallel effect, boundary degeneracy or unresolved mismatch does not
provide a directional success. The identity is not unique to Ambiture:
the external-memory and other latent rivals with that same coupling
satisfy it as well. Require independent kernel/magnitude and temporal
predictions across the reciprocal cases to distinguish the memory laws.
No single identity or sign replaces the full joint forecast.

Astra's selection counterexample is now an exact-rational synthetic
regression: two fixed true C values .4 and .6, no dynamics, onset
matching measurement error independently ±.1. Apparent exact matching
occurs with probability 1/4; reusing the matching measurements for the
scored onset makes the conditional mean of the subsequent paired
increment contrast +.2 although the true contrast is zero. An
independent onset and release scoring bank with the same independent,
centered error distribution yields conditional mean zero in this
example, but positive apparent individual effects still occur (5/16).
It only removes this particular bias; it is not a guarantee against
real bank correlations, nuisance confounding or selection bias.
Preserve nonrandom unmatched/rejected assignments, require independent
matching and scoring measurements (or a reviewed joint selection
model), bound the uncertainty-enclosed onset mismatches and apply the
same selection/conditioning to all forecasts. Keep nuisance covariates
and flexible latent competitors. Report failures and unknown matches.

The representation capacity screen is merely a sanity check. Even
an old linear head can carry unobserved prefix probabilities, so a
non-imposed possible C response is not evidence of meaningful
forecast discrimination and need not require new architecture adoption.

### 7.4 R59-04 and Astra:S6.7u-03 — Shared-ruler measurement budget

For one genuinely shared affine ruler C=(p-a)/(b-a), the absent
subtraction cancels exactly:

    Y_C = [p_II(h)-p_II(0)-p_I(h)+p_I(0)] / (b-a).

For four interval readings in that order, form N by signed sums
of their endpoints, and D=[b_lo-a_hi,b_hi-a_lo]. Establish
D_lo>0 before quotienting: min/max of the four N/D corners enclose
the contrast even when N crosses zero. A sign-definite N then has
the same sign as Y_C regardless of the uncertain shared offset.
The same construction applies to E with its own genuinely shared
ruler. If four raw errors are ≤ ε_raw and an estimate D_hat>0 has
|D_hat-D|≤ε_D, the deterministic error identity yields

    |Y_hat-Y| ≤ (4 ε_raw + |Y| ε_D)/D_hat.

This preserves the relative span term rather than charging four
separate offset uncertainties. Numerical enclosure is not empirical
measurement accuracy, and an independently drifting ruler, probe
disagreement or model error cannot be canceled by pretending the
rulers are shared. Retain the original 8ε separation screen when
only independent normalized-coordinate error bounds are justified.
No registered accuracy, support or scoring policy changes.

### 7.5 R59-02 — Variance sensitivity before any pilot

Between-block variation returns when hidden initial states vary.
Numerical containment does not bound actual predictive risk contrasts.
For a single hypothetical mean paired contrast with standardized
gap d=|mean|/SD, the illustrative normal planning calculation
ceil((2.8/d)^2) gives the following. This deliberately rounded z-sum
is an arithmetic sensitivity premise, not an adopted alpha, power,
test, or final sample-size calculation:

| Assumed standardized gap | Illustrative held-out blocks |
| ---: | ---: |
| .05 | 3136 |
| .10 | 784 |
| .20 | 196 |
| .50 | 32 |
| 1.00 | 8 |

For comparing predictive loss this must be the SD of the **paired
loss difference**, not merely the SD of Y_C; the latter can motivate
resolution but does not determine comparative power. The actual
block distribution, paired correlation, selection, error allocation,
multiplicity, calibration uncertainty and score remain unestablished.
Population parameter fitting/selection and independent verification
costs must be charged, not inferred from point arithmetic.

Using Claude's illustrative 100–640 seconds per clone pair, the old
15% planning reserve leaves 24,480 seconds, permitting at most
38–244 pairs before other costs; an equal-third allocation illustration
would leave 12–81 evaluation pairs. Neither throughput nor allocation
is adopted, and ensemble inference, storage, preparation, actual
hardware and all failure costs still matter. A synthetic proxy cannot
establish real variance. A preparation-only pilot could measure onset
spread, but not release-response or paired-loss variance without a
separately justified transport model. Accordingly no pilot is
authorized or sought now. If synthetic separation/resource premises
cannot support a credible proposal, return a no-go/inconclusive
recommendation rather than tune the instrument repeatedly.

### 7.6 Reproduction and disposition

The [synthetic controls](../experiments/claim005_discrimination_controls.py)
and [report](../experiments/claim005_discrimination_controls_report.json)
use only artificial input and public ODE mechanics. Reproduce from the
repository root:

```sh
python -m experiments.claim005_discrimination_controls
python -m unittest tests.test_claim005_discrimination_controls
```

Six focused regressions pass locally, including the common-force
order/lower-bound point checks, unequal-force reversals at every
specified grid, exact shared-ruler corners and zero crossing, noisy
matching null and conditional variance sensitivity. No preparation or
release of an actual learner, private archive access, empirical result,
new architecture, registration, score, threshold or claim promotion.
R36-07 OPEN; CLAIM-005 PROPOSED; attempt 003 LOCKED. Independent
examination of the corrective package is requested.
