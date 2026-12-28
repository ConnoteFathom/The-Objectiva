# Step 6.7a — CLAIM-005: measurement and falsification plan

**Builder:** Sol. **Date:** 2026-12-27 ET. **Review condition:** EXPOSED.
**Accepted base:** `2e78c4bb96f27ea4a9d4bd91fce24ab1932e6b30` (PRs #305,
#304 merged). **Disposition:** proposed design for independent examination.
No new data were collected, fitted, or inspected to select a result in this
step. This is not a registered executable experiment, an authorization to
run one, or a promotion.

## 1. What must answer to reality

[CLAIM-005](../claims/CLAIM-005.md) is the published Hypothesis 2
([pinned paper](https://github.com/ConnoteFathom/The-Objectiva/blob/0435397d9a070a09b74ababc80eb0126ba65e53d/docs/files/the-exonegalysis.pdf),
Step 3, Section IV, pp. 18–19). Five ledger claims now have scoped formal
verification. The sixth asks whether an independently measurable system
behaves as the uncoupled model predicts. No theorem, historical numerical
rerun, or app reading supplies observations of that system.

Keep three questions separate:

1. Can the proposed observables be measured reliably and distinguish the
   intended quantities?
2. Given those measurements and independently assigned forcing, does the
   frozen model predict new trajectories, outcomes and times better than
   simpler alternatives?
3. Does a second, independent sample reproduce those results?

A model fitting the data used to define its states or choose its threshold
does not pass. A failure of the model with qualified measurements is
evidence against the mapped prediction; a failed instrument is not evidence
for the model. Neither licenses a conclusion about consciousness itself.

## 2. Evidence we must not erase

Only previously reported summaries are reconciled here; no raw historical
participant records or historical experiment outcomes were newly analyzed.
The [experiment record](../experiments/README.md) is the source for these
observations. Preserve its original protocols, including negative results.

| Previous observation | Interpretation for the next test |
| --- | --- |
| Pythia rating burst: 20/20 healed. | Consistent with the small-kick direction; does not establish the numerical kick boundary or one-sided hysteresis. |
| Near-gone: 7/60 recovered; no dependence on force or slowing. Spread-rival attempt: 3/16, two below predicted λc. | Feature 4 not supported by these runs. Rival capture and withdrawal also changing the self-answer limit isolation; they are observed failure mechanisms, not retroactive exclusions. |
| Plain withdrawal showed partial E plateaus; withdrawal examples also directly reinstated C. | Distinguish the assigned dose from the measured response and test for unintended direct intervention on C. |
| 19,316 bloggers, 2,220 fades; 18 near-gone, no near-threshold cases by the reader's own margin. 150 diaries, 64 fades, no near-threshold cases. | Near-threshold human slowing not adequately tested. The counts and margins are not independently validated state measurements. |
| Persona outside ruler: T1 and T2 failed on the independent L4 run. Relapse ruler v2: AUC 0.50 for the engine score versus 0.56 for craving words and 0.72 for badge days. | Existing word-to-state and predictive correspondence is not established. Do not treat these as successful validation or reuse them as fresh confirmation. |

The uncoupled model, coupled/rival extensions, word reader, and empirical
measuring instruments are different objects. A rival extension fitted after
a failed uncoupled prediction is a different hypothesis, requiring a new
test. The empirical result for people and the empirical result for language
models must be reported separately.

## 3. First setting: a controlled, non-human measurement study

Start with the paper's own concrete setting: a small open language model
learning a **fictional, neutral descriptor** and an external rating of that
descriptor. No personal identities, clinical outcomes, actual diaries,
social-media accounts or human subjects. This is a proposed choice of
setting, not a claim that a transformer is a conscious self. It permits a
controlled clock, known training inputs and repeatable independent trials.
A human study or a validation of the app's word reader would require a
different proposal, independent domain/measurement expertise, appropriate
ethics review, consent and privacy safeguards before any recruitment or
collection.

For the next review (before any new runs), specify the exact architecture,
model/checkpoint revision and license, tokenizer, optimizer, learning rate,
batching, target and foil generation, fixed prompt sets, seeds, training
corpora and split hashes. Use neutral synthetic prompts with two independently
elicited propositions, rather than requiring a person's "I" to be
experimentally weakened. The model must not be trained to implement
the Objectiva equations or fed their predicted labels.

### Measurement contract

| Quantity | Candidate observable | Independent checks / limitations |
| --- | --- | --- |
| Unit of observation | One target-descriptor training run descended from a specified independently seeded starting checkpoint. | Clones of one checkpoint are a block, not independent samples. Tokens, prompts and timepoints are not extra independent runs. |
| t | Optimizer updates / 100, fixed learning rate, batch and schedule within a regime. | Log actual updates, not arbitrary conversation turns or wall time; never rescale time to make a fit work. |
| C | Frozen target-description probe on held-out prompt forms, anchored to absent versus established target. | Separate from external-rating probe. Confirm with withheld forced-choice target responses; no use of return verdicts to define C. |
| E | Frozen external-rating probe on a different held-out prompt bank, anchored to absent versus established rating. | Distinguish endorsing the rating from quoting, negating, or identifying which words were seen. Exposure and λ are inputs, not E. Test that C and E can both be high. |
| A | Latent coherence state as in the paper; estimate A(0) from calibration only, then propagate from the frozen dynamics. | Do not set A = 1 − max(E−C,0) in measured data or relabel an ODE output as an observation. Without a separately qualified A instrument, conclusions are about prediction of C and E only. |
| λ | Assigned *constant* coefficient of the rating-withdrawal loss term relative to a fixed ordinary objective, logged at every update. | Randomize dose independently of the state measurement. Fixed learning rate, loss normalization, ordinary training and token budget; use matched sham examples. Do not infer λ from E or recovery time. |
| β and rates | Set β = 1 by convention within this loss-weight unit, fit positive α, γ, δ, η only with calibration trajectories. | Only βλ enters the field. Fixing β is a choice of scale, not independent evidence of a physical constant; do not transfer units or rates across models. |

Use probes fitted without access to confirmatory trajectories (e.g., fixed
hidden layer, linear readout and fixed normalization on labeled neutral
anchor tasks). The companion forced-choice check uses held-out paraphrases,
not training examples or the ODE verdict. Preserve raw scores and
uncertainty: neither below-anchor nor above-anchor readings are silently
clipped or called true zeros. The unit cube is an assumption of the model,
not a measured fact about the system.

### Qualification gate (not a test of Hypothesis 2)

These are **proposed numerical design tolerances**, to be accepted or
replaced by reviewers before pilot measurements. They are not established
effects or claims of clinical meaningfulness.

- On independent anchor prompt families and checkpoint blocks, achieve
  balanced accuracy ≥ 0.85 for each probe, including quote/negation and
  novel paraphrase controls; absolute normalized-score disagreement between
  disjoint prompt banks ≤ 0.05 on at least 90% of held-out anchor cases.
  Report uncertainty by checkpoint block, not by treating prompts as
  independent systems. The lower 95% confidence bound for anchor accuracy
  must exceed 0.80. Score both probes for both independently varied anchor
  conditions; an instrument that forces C+E=1 fails.
- Predeclare onset floor for positive C and E and ceiling resolution from
  repeated anchors. Require a 95% uncertainty half-width ≤ 0.05 for each
  measured coordinate on the test scale and ability to distinguish
  magnitudes around the proposed tolerance ε = 0.10. For the near-gone
  stratum use C in [0.10, 0.20] only if C is distinguishably positive;
  resolution too low for that stratum prevents a near-critical test.
  The exact detectable floor, checkpoint cadence and uncertainty
  construction must be frozen after qualification; a displayed zero is
  not proof of erasure.
- Run matched short intervention checks: rating present versus absent,
  sham withdrawal, withdrawal that answers the rating question without
  directly rehearsing the target, and direct target rehearsal as a
  positive control. Fix the loss construction and tolerance for unintended
  direct changes before the pilot. A withdrawal arm that directly trains
  the target answer is not the stipulated λ-only intervention. Report
  immediate C/E effects, remaining rating signal and rival probabilities.
  Do not qualify on whether the desired eventual return occurs.
- Rival responses are recorded on an unrestricted readout as well as on the
  restricted probe. The foil vocabulary, allowed starting rival mass and
  interference rule must be frozen on calibration, not selected by success
  of test runs. Later rival capture remains an observed outcome in the
  assigned arm, with a separately labeled model-assumption diagnostic.
- Distinct rates, including α−γ and δ/β, must be sufficiently identifiable
  for the prediction at hand. Compare multiple-start fits and block
  resamples/profile ranges; if plausible calibration fits give different
  branch signs or thresholds crossing a test bin, mark that comparison
  ineligible for a *branch-specific* verdict, keep its recorded outcome,
  and report the uncertainty. Do not choose the sign using slowing data.
  In particular equality α=γ cannot be inferred from failure to detect a
  difference. No requirement that both branches be found in one model.

A pilot that cannot isolate the inputs or measure the quantities stops
confirmatory construction until a new, prospectively reviewed design is
available. It is recorded as a measurement failure, not silently dropped.

## 4. Freeze, predict, then measure

1. Preassign disjoint seed/checkpoint families, prompt forms and fictional
   descriptors to instrument development, calibration, confirmation and
   replication. Split before training. Keep clones and all their histories
   in the same partition. Determine sample sizes from simulation of
   proposed effect sizes, measurement error and realistic censoring before
   confirmation, not by looking for a favorable significance level.
2. Calibration explores fixed absolute positive loss weights (plus sham)
   and initial-condition strata. Estimate rates and the observation model
   using calibration only, and measure the scale uncertainty; no fitted
   threshold from destination counts. Use the two-branch formula from
   CLAIM-003 to derive λc. Freeze rates, eligibility, uncertainty, numerical
   tolerances and all comparator coefficients/selection rules.
3. Determine dose bins from calibration **only**: proposed ratios λ/λc of
   0.25, 0.5, 0.8, 0.95, 1.05, 1.10, 1.20, 1.40, 2.0, augmented by a
   high-force finite-bound arm and a predicted Eclipse regime if qualified.
   For slowing, use at least four distinct positive excesses in a factor
   ≥ 8 range (candidate excess ratios 0.025, 0.05, 0.10, 0.20).
   A bin is informative only if its dose and threshold uncertainty intervals
   are on the specified side, and their combined half-width is at most
   one quarter of its nominal distance from the threshold. If close bins
   cannot be resolved, report an inadequate measurement floor. Do not
   substitute easier distant bins and call it a near-threshold test.
4. For each eligible regime, assign low-C/high-E and near-Asis starts at
   the same doses, and control target, force history, training budgets
   and starting-state uncertainty. Freeze predictions of trajectories,
   endpoint windows, alternative outcomes, expected passage times and
   error bands **before** opening confirmatory outcomes. An independent
   operator retains the confirmation records until the manifest and
   analysis code are committed. The author need not be blind to the design;
   this does not reopen the removed app blind check.
5. Analyze all assigned runs using the frozen rule, including stalls, rival
   capture, missing and censored outcomes. Then separately repeat on the
   reserved independent families with no tuning. Calibration, qualification,
   confirmation and replication reports must name their distinct inputs.

A final pre-registration must pin the actual integer sample sizes per
stratum (target ≥ 90% power for the proposed minimum effects at the
multiplicity-adjusted error rate), allocation seed, maximum observation
time, output cadence, missing-data rules, compute budget and analysis code
hash. Require enough independent blocks to estimate uncertainty and
demonstrate power for both support and meaningful contradiction. A
resource-limited design that cannot do that is exploratory. No discretionary
extension based on outcomes, selective repetition, dropping failures,
threshold-fitting with confirmatory labels, or post hoc binning. A sealed
plan needs independent review and the maintainer's further authorization
before any confirmatory run. This document does not pretend the as-yet
unqualified instruments, actual sample size or fitted parameters are known.

## 5. Five tests with prespecified failure conditions

These are proposed operational pass criteria for a **bounded domain**
study, not re-statements of universal asymptotic theorems. Use independent
held-out C/E readouts and paired calibration-only model predictions.
For all endpoint tests, freeze a common late window per regime before
testing. "Return-like" means C ≥ 0.90 and E ≤ 0.10 throughout its final
five sampled checkpoints within measurement uncertainty. "Vanature-like"
means C ≤ 0.10 and independently measured E within 0.10 of the predicted
upper root throughout that window. Other outcomes remain unresolved,
competing or persistent candidate; neither word denotes a human fate.
A is not measured, so neither observed label proves convergence to the
full equilibrium. Stable-like observations require a separate disturbance
test. Values and thresholds crossing uncertainty bands are unresolved,
not rounded to a category.

| Feature (paper H2) | Prospective observation / comparator | Distinct counterevidence |
| --- | --- | --- |
| 1. Strict threshold | At independently predicted supercritical doses, return-like frequency ≥ 0.90 in *each* required positive-C start stratum; lower simultaneous confidence bound ≥ 0.80. No reproducibly disturbance-resistant Vanature-like endpoint within the frozen predicted-return window. Compare the location of the transition and trajectories to the preregistered threshold predictions, not to a breakpoint refitted to the test sample. | Reproducible non-return or stable-like non-return in measured, eligible supercritical runs beyond the predicted time band; threshold transition displaced outside predicted uncertainty. Finite non-return alone at an inadequate horizon is inconclusive. |
| 2. Subcritical bistability and possible Eclipse | At identical eligible positive subcritical doses in each regime, near-Asis starts return-like and low-C starts Vanature-like, each frequency ≥ 0.80 and lower simultaneous bound ≥ 0.60; required return-frequency difference ≥ 0.30 (lower bound > 0.15). Perturb both late states mildly and follow recovery under the same dose. Test a persistent Eclipse candidate separately only at calibration-predicted stable-Eclipse parameters: high simultaneous C/E and restoration after mild perturbation, compared with a long transient. | Matched starts and perturbations contradict the predicted separated outcomes or stability. Missing Eclipse in a regime that does not predict one is not a failed Eclipse test; no qualified regime makes that clause untested. |
| 3. One-sided hysteresis and kick | Under matched start/dose histories, after return-like behavior at a high dose lower force to a **positive** subcritical value; compare no-kick, sham and preassigned small and large rating kicks. Predict each schedule from the same frozen rates. Small kick is eligible only if uncertainty places it below α/(α+γ) and the required initial near-Asis state is qualified. A fall in the return-like frequency ≥ 0.30 (lower bound > 0.15) after a specifically predicted effective large kick, with no-kick and qualified small-kick retention ≥ 0.90 (lower bound ≥ 0.80), supports the proposed contrast. Compare matched upward/downward paths after fixed dwell times; ordinary slow relaxation is an alternative. | Reproducible departure after a qualified bound-satisfying kick/no-kick reduction, or lack of the pre-predicted kick/history contrast under adequate follow-up. Not every large kick must cause relapse. A near-Asis proxy is not an exact (1,E_k,1) state; exact kick claims are untested if that starting-condition uncertainty swamps the contrast. |
| 4. Time scale | For the qualified α≤γ branch, preassign low-C starts predicted to pass the neighborhood of (0,1/2,1/2), freeze a passage time with entry and exit surfaces around E=1/2 and a C band, and separately record total return time. Fit log passage time to log(λ−λc) including right censoring and calibration threshold uncertainty. Require a simultaneous interval for exponent wholly within [−0.65,−0.35], and predictive superiority to constant, logarithmic, free-power and exponential-in-excess alternatives on held-out times. For α>γ use predicted non-bottleneck starts and require equivalence to no singular slowdown over the tested range (interval wholly within [−0.15,0.15] for the log-log slope), not a nonsignificant slope test. Near-V small-C starts are a separate conditional-delay stratum; they need not be fast. | A resolved incompatible exponent, no measured passage delay in the qualified fold branch, or reproducible delay for the prespecified generic restoration-dominant starts not predicted by the model. Insufficient near-threshold resolution, censored passages leaving slope unidentified, ambiguous α−γ or absence of a qualified passage stratum is inconclusive. A missed predicted passage or rival capture is retained and scored, not removed because it spoiled a slope. |
| 5. Finite E-tolerance bound | With ε=0.10 and fixed force, test the conservative prospective special case A_min=0, so βλ>δ. Compute latest permitted T_max=max(0, ln(E₀/ε))/(βλ−δ) using upper E₀, upper δ and lower βλ across calibration/start uncertainty. Require timely first E<ε with fraction ≥0.90 (lower bound ≥0.80), and no reproducible unambiguous bound violation. For E₀ already below ε, T=0. Bracket crossing with the sampling cadence; if bracket overlaps bound, mark unresolved. | Measured E still demonstrably above ε after the conservative bound and time-resolution allowance on a qualified run. If denominator is not separated from zero, horizon too short, or E floor inadequate, no bound claim. A tighter A_min-based test must wait for an independent defensible lower bound throughout the interval; fitting A to the same observed E cannot supply it. |

For feature 4 the α≤γ case is conditional on a passing trajectory, and
the α>γ branch does not exclude delay near the upper Vanature point. The
cardinality of successful passage runs is not an independent sample size;
all assigned histories and censoring enter the prediction scores. Freeze
actual entry/exit surfaces, branch-specific predicted eligible starts,
horizons and the minimum resolved number of passages at registration.
The strict forces and two parameter-specific equality counterexamples in
CLAIM-003 do not license a general empirical equality classification.

Features 3–5, and the Eclipse portion of feature 2, must also check the
paper's precise hypotheses and mathematical correspondence separately before
using a quantitative bound. A verified proper subclaim of CLAIM-002 or
CLAIM-003 is not a proof of all of Hypothesis 2.

## 6. Rival predictions and the pass bar

The comparator set is fixed before confirmation, not chosen because a weak
baseline loses. Each sees the same calibration histories, assigned force,
initial readouts, timestamps, dose changes and kicks as the ODE forecast.
All forecasts are made from the start of each held-out intervention; none
may use its future observations. Include:

- Persistence (last observed state) and per-regime constant-rate/linear
  trend and logistic recovery forecasts.
- Regularized 1D autoregression (separate coordinate forecasts, plus
  dose and history inputs) and joint 2D autoregression/state-space forecast
  for C and E. Give each the same input history and a calibration-only
  tuning budget.
- A fixed-anchor relaxation comparator motivated by Friedkin–Johnsen
  opinion dynamics: x_next = w x + (1−w) u for a scalar state (or the
  two measured channels separately), with u an anchor/input modeled from
  initial state and assigned dose and w estimated on calibration. This is a
  proposed simple comparator, not a claim of equivalence to the original
  social-network model.
- A matched direct-effects model permitting a dose-dependent change in C
  as well as E, and a flexible sigmoid dose-response comparator for
  destinations. For timing include the alternatives in feature 4 with
  comparable calibration and uncertainty accounting.

Freeze exact model equations, candidate hyperparameters, parameter and
observation bounds, optimizer, tie rules and test predictions in the next
stage. Give all models access to the same information; a fully flexible
alternative is not the ODE with extra access to test states. Compare on
normalized C/E mean absolute forecast error over a fixed grid (equal
weight per run then per coordinate); report per-coordinate error, a
calibration-only probabilistic endpoint score (multiclass Brier including
unresolved/rival outcomes) and censor-aware time score at fixed time bins.
Use successively independent checkpoint blocks for uncertainty. No winner
chosen by dropping unsuccessful predictions or scoring only final values.

Proposed minimum comparative pass bar: model mean absolute error ≤ 0.10
and ≥ 10% relative improvement over the **best** preregistered competitor,
with a strictly positive multiplicity-adjusted lower confidence bound on
paired absolute improvement (and no worse error on either coordinate by
more than 0.02). If the best baseline has zero error, superiority is not
established. For probabilistic destinations and passage-time forecasts,
require ≥ 10% relative improvement and positive adjusted lower bound
against the best relevant comparator on the registered proper score.
Use an interval-censored event/no-event scoring grid or a prespecified
proper likelihood with explicit dropout handling; the exact scorer must
be frozen and tested on synthetic controls before launch. Record absolute
performance even when all models perform poorly.

Use one prospectively defined family of confirmatory contrasts (five
features, their required conjuncts, branch contrasts and all registered
superiority comparisons). Control family-wise error at 0.05, e.g. freeze
the total number of directional/equivalence bounds and use simultaneous
Bonferroni intervals based on independently randomized blocks. Power and
confidence levels must reflect that family; the 95% qualification intervals
are not confirmatory comparisons. Report every contrast and interval.
An underpowered equivalence test cannot establish absence of slowing.
Replication must satisfy the same fixed pass criteria on its own
independent sample. The proposed effect-size bars are reviewer decisions
to be frozen before the pilot, not measurements already obtained.

## 7. Decision rules and the next gate

The governing decision is feature-by-feature, with full sample flow,
calibration uncertainty, all comparisons and negative findings preserved.

| Result | Ledger interpretation |
| --- | --- |
| Qualified, adequately powered, prespecified checks AND comparison bar AND independent replication pass | Scoped empirical support for that feature in that operational setting; submit for separate review. No universal claim. |
| Qualified observations contradict the predicted direction, bounds or prespecified equivalence region with adequate precision | Evidence against that mapped feature; record the discrepancy. |
| Qualified observations fit but rival forecasts equal or outperform the ODE | Not distinctive predictive support for the Objectiva; report the rival result, not a validation. |
| Measurement failure, missing regime, sparse sample, ambiguity, inadequate power or censoring | Inconclusive / untested as appropriate, not a pass. Preserve failed instruments and actual observed outcomes. |

No promotion is inferred merely from agreement on some features, and a
single model/domain cannot establish a cross-domain claim. A separately
scoped positive empirical result may be proposed for a new ledger record;
the original full claim must not be silently narrowed. Existing formal
claims, canonical inclusion and originality remain independent.

**Next authorized deliverable proposed for review:** an executable,
version-pinned measurement-qualification specification and synthetic
analysis-control tests; not a confirmatory experiment. Make the exact
prompts, probe construction, split manifest, force-isolation tolerance,
cadence, uncertainty and sample-size/power method reviewable first.
Only after approval and authorization may the qualification/calibration
stage run. Qualified instruments, actual fitted values and held-out
predictions would then be locked in a distinct registration before new
confirmation outcomes are opened. Human evidence is not a substitute
for a failed language-model measurement, or vice versa.

Review requests:
- Astra: attempt to construct false success from circular measures, shared
  checkpoint leakage, unresolved near-threshold bins, rival capture,
  censoring, unsupported A, or a weak comparison baseline.
- Claude: check each of the five clauses against the exact paper/model,
  calibration identifiability, measurement/clock units and reproducible
  freeze-to-analysis correspondence.
- Gemini: challenge construct validity, alternative explanations, study
  scope, quantitative pass criteria and the separation of evidence tracks.
- Independent empirical measurement/statistics expertise remains needed;
  the three review seats do not replace it.

**Status:** CLAIM-005 remains PROPOSED. No training, human recruitment,
data collection, empirical promotion, or canonical revision is authorized
by acceptance of this design document alone.
