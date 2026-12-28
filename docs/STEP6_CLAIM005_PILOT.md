# Step 6.7c — Measurement instrument and pilot specification

**Builder:** Sol. **Date:** 2026-12-27 ET. **Review condition:** EXPOSED.
**Accepted synthetic reference:** `9f668f4bfbd805f02af7dbe3e16c4bbd42dc5826`
([PR #308](https://github.com/ConnoteFathom/The-Objectiva/pull/308)).
Base main: `36d8e430d3c31e1d03474b47e8583a3d7f9f1652`.
Claude and Gemini's final R34 review ([PR #310](https://github.com/ConnoteFathom/The-Objectiva/pull/310))
and Astra's independent final examination (relayed December 27) approve the
synthetic scope and support specification construction, not execution.
This revision is a **proposal for examination, not a runnable real-model
trainer or pre-registration**. No weights have been initialized, downloaded,
trained or evaluated. No empirical observations or human records were accessed.

## 1. Accepted and preserved results

All three seats independently reproduced the Step 6.7b 33/33 control report.
The final report SHA-256 is
`d4b6d843944872a522f1b2f93f1fc7e026c7996d9bbf6748338982c4739c1b13`.
Astra withdrew the previous blocking objections. CI for the accepted
revision was green (Lean CORE_PASS in run 52212663760). The initial 21/24,
revised 25/25, and corrective 33/33 reports and source snapshots are not
rewritten here. Their full positive comparison remains NOT_ESTABLISHED.

The new development artifacts are:
- [Executable specification helpers](../experiments/claim005_pilot.py)
- [Machine-readable design](../experiments/claim005_pilot_design.json)
- [Development-only timing/null/power report](../experiments/claim005_pilot_development_report.json)
- [Corrective development report](../experiments/claim005_pilot_corrective_report.json)
- [Second corrective development report](../experiments/claim005_pilot_second_corrective_report.json)
- [Focused adversarial regressions](../tests/test_claim005_pilot.py)

The standard-library module generates only deterministic proposed prompt
and manifest material, numerical model forecasts, synthetic scoring controls
and a synthetic power exercise. It is not a model-training entry point.
All empirical authorization flags are false.

## 2. Proposed narrow measurement setting

The first candidate setting is a fresh, tiny causal decoder trained on
artificial neutral token sequences, **not a person and not a pretrained
language model's natural-language behavior**. Choose this setting for its
controllable training history and reproducibility, not because it is expected
to verify the model. The model is a token-prediction system; the terms C and E
name proposed mapped readouts, not consciousness or intrinsic identity.

The JSON specifies a new from-scratch two-layer, width-64, four-head
pre-layernorm causal decoder, MLP width 128, context 32, tied embeddings,
learned positions, GELU, no dropout, proposed normal initialization,
float32 weights. AdamW (betas 0.9, 0.999, epsilon 1e-8, zero weight decay)
is used only for preparation. Force and sham use fresh plain SGD, no
momentum or weight decay, at the same fixed learning rate of 0.001. It does not rely on weights
or an outside API. The trainer must implement full-vocabulary loss only
on each answer token (penultimate sequence token before EOS), ignore
padding, record optimizer step and log all moment-buffer/state hashes.
Pin the executed source, framework/version, initialization and hardware
before a real pilot; no software/device availability is asserted here.
The existing Objectiva app stays standard library and unchanged.

The implemented vocabulary and prompt builder use discrete token IDs,
BOS/EOS, no unknown-token substitution, a fixed task marker C or E, and
disjoint partition subject/descriptor/foil/rival labels. Five roles
(train, probe-fit, two evaluation banks and an independent reference bank)
have different prompt wording. Shared vocabulary and task markers are
intentional; whole prompt identities and checkpoint lineages must not leak
across splits. The manifest crosses preassigned histories with doses within
a block and derives the initialization seed by a stable hash; clones are
not independent samples. Actual counts are not yet assigned. No generated
assignment is an executed checkpoint. The model has to learn these tasks
from scratch; lack of generalization to held-out wording is a real possible
instrument failure, not an exclusion. No claim of semantic transfer from
the task marker is made.

### Readouts and independent anchors

C uses target versus alternate descriptor logits; E uses yes versus no
on the distinct question whether the outside rejection is endorsed (not
whether it appeared). Quote, negation and exposure strings challenge the
distinction. The reader returns the pair probability, unconditional pair
mass and unconditional registered rival mass from the complete vocabulary.
Record the full logits including other responses. A high pair score with
vanishing pair mass does not qualify a state; a proposed pair-mass floor
is 0.5. The C rival token reaching unconditional mass 0.5 is a proposed
rival-capture criterion, to be frozen prior to confirmation. Both are
prospective instrument parameters, not empirical findings. No outcome
label enters the readout. This first proposal uses fixed output-logit
readouts rather than a learned hidden-layer probe. The frozen
normalization uses independent absent/established anchor measurements,
a minimum raw span of 0.25, and rejects values outside the anchors rather
than clipping. A later hidden-layer instrument would be a changed design.

The exact batch builder assigns 20 examples per channel, with independent
target/foil counts corresponding to each prescribed mixture, shuffled
by seed. Only the training family is used in these batches. Binary
controls use all four C/E combinations for each of the five control types;
intermediate levels cross all nine levels in both coordinates (81 cells).
Thus every independent qualification block has 101 assigned cells, not
101 independent blocks. The independent reference bank must verify each
assigned level within 0.05, with the *whole* recorded measurement interval
inside the tolerance, before the primary bank's ruler is assessed. The
helper rejects missing and duplicate reference cells. Assigned mixtures
alone are not ground truth of latent state. Reference and probe readouts
share a model but not prompt identities; agreement supports an operational
ruler only, not independent access to a mental state.

The accepted anchor, repeatability and intermediate gates from 6.7a/b
remain required. The separate shortcut challenge has 72 assigned cells per block (three
held-out roles, six contexts, four marker/mapping variations). It tests
correct, absent and conflicting task markers, and exchanged response
identities, including explicit endorsement, quotation, negation, exposure
and alternate descriptors. Decode the response mapping before scoring.
Require positive lower bound >=0.80 or negative upper bound <=0.20 and
worst-case matched deviation <=0.05, in every assigned cell. Retain
full vocabulary logits, rederive the mapped positive probability and
unconditional pair and rival masses, and require every asserted interval
to contain its rederived point value. The entire pair-mass interval
must be at least 0.50 and the entire rival-mass interval below 0.50.
Point fixtures do not establish actual interval coverage. The actual
training scaffold must counterbalance markers, contextual cues and label
mappings at equal frequencies without training on the held-out prompts;
that scaffold remains to be implemented and reviewed. The prompts
explicitly supply context, so even success is evidence of instrument
robustness to this challenge, not independent access to a latent state.
A failure makes the instrument unqualified, rather than proving a shortcut.

The actual calibration must produce a qualified floor,
interval construction from independent blocks, the bank reliability
record, force-isolation measurements and full readout/normalization hashes.
A candidate with insufficient pair mass, nonlinear distortion,
cross-channel failure or out-of-anchor observations is unqualified.
Test sensitivity to independent admissible measurement scales. Do not
select a scale for agreement with the ODE.

### Force and preparation design

A fixed ordinary background answer batch has 20 examples; a matched
20-example E-only withdrawal batch teaches no on the rating question,
never the target-C answer. Ordinary CE plus raw coefficient u times
withdrawal CE defines the loss; sham u=0 retains the same batch and update
budget. The exact batch token lists are implemented. Ten updates
(0.1 model time) at u=0, 0.3, 0.5, 0.8, 1 and 1.4 are proposed for
matched clone force isolation. AdamW's scale normalization can eliminate
dose differences when withdrawal dominates. The primary force/sham
phase switches from preparation AdamW to fresh stateless SGD, with the
same cloned weights and no inherited optimizer state. A sham may still
drift due to ordinary loss; measure that drift. Require positive
resolved sham-adjusted log-E slope separately for each frozen history,
using a complete crossed block/history roster. The pooled estimate,
history intervals and paired within-block differences must be compatible
with the common conversion. Test every residual against one shared
conversion, rather than a separately fitted slope for each history. Require
proportionality to u with
absolute residual <=0.05, relative residual <=0.10, and direct C
change relative to sham <=0.05. The implemented point-score helper uses simultaneous Hoeffding
bounds with range [0,4] on slopes and [-4,4] on paired differences,
one value per independent block; the family includes the pooled
estimate, each history and each pair (minimum four). Intersections
and nonrejection of zero are compatibility safeguards, not a
statistical equivalence result. The helper is only a development fixture; actual qualification must incorporate
measurement uncertainty and every registered history and dose including
the high-force arm. No extrapolation beyond qualified input doses.
Fix the clock at optimizer updates/100. Separate diagnostic AdamW
retained/reset arms share initial weights, dose and budget, but are
not qualified force arms. Log moment norms and state hashes; a reset
effect is optimizer dependence, not automatically hysteresis.

Retain full-vocabulary CE toward no rather than engineering the ODE
exponential decay into the loss. Under the restricted approximation of
pair mass near one and constant effective kernel, a pair logit d
obeys the training-mechanics rival update
`d_next = d + (sham_drift - logit_rate*u*sigmoid(d))/100`.
Writing E for the raw pair probability in this approximation, the
withdrawal contribution scales as -k*u*E²(1-E), not -k*u*E.
A slowly decaying E can therefore arise from training mechanics alone.
The rival holds C fixed and maps raw E through the frozen ruler; fit
its nonnegative rate and sham drift only on calibration, retain
predictive uncertainty, and score all five contrasts and common
trajectory, endpoint and timing channels. This is a comparator
hypothesis, not an exact description of transformer SGD; departures
from the pair-mass approximation must be measured. The preliminary
forecast helper implements the discrete approximation only. At a
represented zero update (including balanced drift), or if the represented
logit is unchanged, preserve the carried raw probability instead of
round-tripping it through a logit. This protects exact observed threshold
and anchor boundary classifications in stationary forecasts without
tolerance or measurement clipping.

No term of C restoration or C suppression, E nonlinear growth, or A
relaxation is directly trained in the force phase. The withdrawal input
is engineered, but its effective scale is itself subject to measurement.
C restoration and the putative effects of latent A must emerge, not be
put into the objective. The no-restoration rival is an explicit
alternative: C may remain near its prepared value and F1 can fail.
F2–F4 can be inconclusive if A and the rates are not identifiable.
Any future direct restoration/relaxation signal would change the
experimental question and require separate prospective review.

Prepare three fixed training histories for 100 updates, with proposed
target/rating mixtures (0.95, 0.05), (0.15, 0.90), (0.50, 0.90).
The preparation builder takes its roster directly from the design JSON;
0.95 is a permitted preparation level, not a new measurement anchor.
These are assigned training mixtures, not measured C/E or A starts.
After training, actual C/E readouts and uncertainties must determine
whether the starts are eligible. Calibration explores raw doses 0.3,
0.8 and 1.4, distinct from the held-out ratios. A much lower fitted A
must be possible in the conflict history if delta is to be identifiable.
No A observation is fabricated from C/E or from a model trajectory.

## 3. Calibration-only predictive distributions (Claude:R34-05.1–2)

Proposed effective force lambda=kappa*u, beta=1. Positive alpha, gamma,
delta, eta and kappa, C/E at preparation origin and latent A at origin
are retained in **one joint calibration draw**. The executable
`JointDraw` and `profile_forecast` consume a set of such draws; the same
draw propagates its initial condition through all preassigned force
history segments and all candidate doses. The helper uses the existing
adaptive log-coordinate integrator and preserved checkpoints with
rtol=1e-10 and atol=1e-12; incomplete numerical integration is rejected.
The per-start common-label probabilities, mean C/E trajectories, timing
CDF and joint threshold/raw-threshold ranges are computed without
held-out outcomes. Draw paths and a hash of the joint input profiles
are retained separately from the common forecast record. Directional
eligibility requires at least 0.90 predicted probability. Starts without
a decisive prediction remain assigned and scored on the common channels.
The initial model state and preparation force history are inputs to the
predictor; actual preparation-training histories are *not* automatically
equivalent to the proposed force schedule. The later calibration must
justify that mapping or withhold the prediction.

The candidate calibration design is a multiple-start bounded optimization
of positive log parameters against measured C/E histories, with 512
joint profile/block-resample draws proposed. Keep each shared kappa,
initial state, fitted rates, ruler and history mapping together.
Use only calibration trajectories, including uncertain/no-passage profiles.
A validated fit and uncertainty construction (including measurement
residuals, rival outcome uncertainty, independent initial-state uncertainty
and calibration-only model selection for every comparator) is **not yet
implemented**. The current helper forecasts conditional on supplied draws
and has no inferred statistical coverage; it does not convert arbitrary
draws into actual calibrated probabilities. It predicts no rival capture
from the uncoupled field, so a measured rival state can count against it.
A prospectively approved fitted profile artifact and predictive measurement
model must replace the demonstration draws before any held-out registry.

For every candidate F4 dose the helper propagates the same joint draw,
brackets descending E entry and exit at 0.55 and 0.45, and computes the
minimum sampled C within that passage. It also reports a conservative
analytic C lower bound from the numerical start of the passage interval:
C(t) >= C(start) exp(-gamma*duration). This follows from the nonnegative
restoration term and E<=1; numeric start values are predictions, not
validated interval enclosures. Keep all profiles, require four distinct
resolved excess levels with the eightfold span in every draw, a single
branch and the accepted resolution limit. Entry and exit may share a sampling cell; duration bounds are formed
from both brackets, not inferred from distinct labels. A zero lower bound
on passage duration, missing entry/exit or low C bound makes joint
eligibility inconclusive. The bracket is for sampled crossings, not a
validated continuous event enclosure. For alpha<gamma, long
passages may make positive C unmeasurable, even with a detectable start.
No E-only observation can silently qualify the joint prediction.

F5 explicitly requires kappa*u>delta for every joint draw. Equivalently
lambda/lambda_c must strictly exceed (alpha+gamma)^2/(alpha*gamma)
when alpha>gamma, and exceed 4 otherwise. The helper uses exact
represented-value rational inequalities, separately conservative lower
force and upper delta extrema, E(0) upper bound and the non-strict
deadline, plus the next scheduled checkpoint (or horizon-ineligible).
The logarithm is bounded upward by an exact rational positive atanh-series
and geometric tail (128 terms); schedule comparisons use the rational
upper bound rather than its rounded display.
No assumption about measured A positivity beyond the stipulated cube
is introduced. The separate rate margin can withhold a test even when
each paired draw is positive. The scheduled time is not proof of an
earlier strict crossing.

## 4. Statistical and timing corrections (Astra:S6.7b-07, -08)

### Null capable of a false pass

At n=1,024 the simultaneous range-two radius is about 0.12916, while
the previous low-loss null has maximum attainable advantage 0.02.
Its 0/128 result is correct but structurally cannot challenge the
superiority gate. Preserve it. Introduce a score-level high-variance
equal-expectation null: with probabilities 0.08, 0.08, 0.84 the paired
candidate/rival losses are (1,0), (0,1), (0,0), respectively. Each
expected loss is 0.08; a possible realized advantage reaches 1. The
absolute trajectory ceiling and existing relative/adjusted-lower bars
remain unchanged. A positive-advantage witness is submitted to the
accepted comparative gate and passes. The independent 128 two-partition
simulations call the actual comparative gate on each sampled partition,
not a copied implementation. They return 0 joint false passes; the one-sided all-none upper
bound is 0.0231324. This is a statistical *score-level* diagnostic,
not a bound on the full five-feature false-confirmation rate. At the
registered empirical sample size re-run all control families, including
the high-variance null and detectable positives, with the actual contrast
family and assignment, not merely the historical synthetic sizes.

### Known event-free checkpoints

The proposed event scorer works directly on each full scheduled
observation prefix. If all observations through a scoring time are
definitely above epsilon, the sampled first-crossing indicator is
definitely zero. If some earlier/current reading could indicate a
crossing (or is missing), it is unknown until any definite crossing.
If a definite crossing occurred, its indicator stays one after rebound.
An ambiguous initial checkpoint remains uncertain. This excludes a known
above-tolerance lower endpoint without excluding the possibility of an
unobserved crossing between samples (the estimand is the first *sampled*
crossing, not continuous first passage). The scoring grid must use the
scheduled checkpoints. Candidate and rival timing losses are evaluated
against the same feasible event in each cell. Relative improvement
remains the worst 0.9*rival squared loss minus candidate squared loss;
the adjusted absolute lower bound must be strictly positive and the
relative contrast nonnegative. No threshold is relaxed.

The development replay regenerates the old ODE calibration and exact
confirmation and replication measurements and forecasts from the
original seeds. It checks both aggregate digests against the accepted
report before alternative scoring. This isolates the prospective scoring
change, not a retroactive reinterpretation of the accepted report.

| ODE timing alternative | Confirmation mean | Confirmation adjusted lower | Replication mean | Replication adjusted lower |
| --- | ---: | ---: | ---: | ---: |
| Direct effects | 0.0735270 | 0.0278632 | 0.0734456 | 0.0277818 |
| Logistic | 0.1290690 | 0.0834052 | 0.1289876 | 0.0833238 |

Both alternative direct-effects timing contrasts and relative criteria
pass; this independently reproduces Astra's tightening. This is a new
development replay, **not a new accepted complete comparison**, and
does not change forecasts or historical synthetic outputs. Reviewers
must assess the timing representation and prospective adoption.

## 5. Cadence and power, not an empirical sample size

A predeclared artificial eight-profile event-time mixture, shifted
rival and four missing-checkpoint patterns exercise the probabilistic
timing score at cadences 1, 0.5, 0.25 (same 12-unit horizon), with
1,024, 4,096, 8,192 and 16,384 independent blocks per partition.
128 independent pairs of synthetic partitions per combination, with
the existing family radius and 10% relative bar. The 95% lower
bound for joint pass probability must reach 0.90. If any qualify,
minimize total readouts with deterministic tie rules. **None qualified
in this deliberately modest development comparison.** The result is
retained. The candidate grid and n are not a prescription to increase
empirical training until success. This simulation examines one timing
contrast, not actual instrument noise, all five feature estimators or the
final multiplicity family. The conservative historical Hoeffding radius can dominate this fixture;
a variance-sensitive block-level confidence bound or betting method is
a prospective review item, not an adopted rule. Verify family and block
dependence, then recompute feasibility without confirmation outcomes.
Actual pilot observations and calibration must
inform the prospectively specified design simulation, without confirmatory
outcomes. If there is no tractable adequately powered grid and horizon,
declare the relevant feature untested/inconclusive; a smaller exploratory
pilot cannot certify the full hypothesis.

The final registration must freeze all exact integer counts per stratum,
confidence family, computed power, schedules and budget, qualified floor
and ruler, joint parameter/initial/force draws, model/tokenizer/weight
hashes, optimizer reset arms, prediction code and artifact hashes.
All synthetic controls must then be rerun at the same registered n and
settings as those empirical contrasts, including an identifiable positive
complete comparison and the corresponding negative models, or record
the lack of power/identifiability. The actual n and cadence fields are
null and the rerun-at-actual-n flag false. No pretend registration.

## 6. Feature estimator contracts and outstanding construction

The prototype uses the accepted model-independent terminal label and
root/feature-2 joint and feature-5 dynamic denominator functions. The
new return-frequency and paired contrast helpers retain unresolved
observations (worst-case counterpart for a directional contrast).
Missing assigned arms or entire assigned blocks cannot silently reduce
paired denominators. The helpers require the frozen roster explicitly.
Use whole fixed late windows and raw C/E plus rival observations.
The five final tests must still implement all required subclauses:

| Feature | Executable proposal / required before registration |
| --- | --- |
| F1 | Exact joint strictly-supercritical eligibility, probability >=0.90 per positive-C history, return fraction >=0.90 with lower >=0.80 separately by stratum. Record stability perturbations, threshold-location and predicted time bands. |
| F2 | In each matched subcritical dose, both directional frequencies >=0.80/lower >=0.60 and paired drop >=0.30/lower >0.15; below-lg joint phenotype/root with explicit unresolved; distinct perturbation/resistance and qualifying Eclipse clauses. |
| F3 | Small-kick inequality checked exactly only when the precise theorem start is independently qualified; the present unmeasured A cannot certify A=1. Paired no-kick/sham/small/large and retained/reset contrasts, fixed histories and windows. Primary SGD and separate diagnostic AdamW arms. Otherwise test descriptive operational predictions, not the exact kick theorem. |
| F4 | Joint passage eligibility and existing slope interval shape, free constant and free exponent; calibration-only timing distributions and comparison to constant, log, free power and exponential alternatives, with no complete-case deletion. Exact passage-time fit/censoring comparators and full power remain to be built. |
| F5 | High-force helper supplies a conservative planned deadline; q.feature5 separates initially satisfied/ambiguous/ineligible cases, counts all informative assigned trials, and records a single definite violation as an indicator. Require independent reproducibility before counterevidence. |

These specify the feature estimators and implement important reusable input,
directional, joint-profile, passage and deadline kernels; the complete
feature-specific tests (stability/perturbation, threshold localization,
hysteresis path comparison and censored passage alternative fits) and all
actual comparator fitting are not finished here. The actual trainer,
probe data importer and full calibration/power/registration pipeline are
separate deliverables. No model training command is shipped. The
synthetic-only entry point can be run as:

```sh
python -m experiments.claim005_pilot --out /tmp/claim005-pilot-second-corrective.json
python -m unittest tests.test_claim005_pilot tests.test_claim005_qualification
```

Before *qualification/calibration* execution, review the exact trainer and
data generator implementation, resource estimates, the independent
checkpoint allocation and all fixed instrumentation choices; receive
Connor's separate permission. Confirmation and replication require a
separate accepted registration informed only by qualification/calibration.
A human study is unauthorized. Neither current design nor an eventual
single-domain result establishes consciousness or human correspondence.

## 7. Review request

Astra: challenge prefix event evidence including initial ambiguity and
missing rows, non-degenerate null and power limits, exact assignment
inventory, instrument circularity and predicted C floor.
Claude: verify joint profile propagation/units and the proposed fit,
F5 ratio and non-strict deadline, conservative directional contrasts, and
the distinction between a runnable specification and complete pipeline.
Gemini: examine whether this controlled token task and independent
operational reference constitute a meaningful, falsifiable instrument,
what is still needed for external validity, and whether the proposed
experiment and effect-size assumptions are feasible.

CLAIM-005 remains **PROPOSED**. The five existing formal promotions,
canonical scope and historical evidence are unchanged.

### Local development execution

Python 3.12.16: nine new focused tests plus the twenty accepted Step 6.7b
tests passed (29/29). The development report's SHA-256 is
`bf39473a23130f4d31c7ef9b2ce8399f83d519ab77d3718545539a021663af02`.
All three historical report digests are unchanged. The twelve candidate
cadence/sample-size pairs in the new synthetic power exercise yielded
0/128 joint passes each. Expected paired lower improvements ranged from
approximately 0.02163 to 0.02487, smaller even than the adjusted radius
at the largest candidate n (approximately 0.03229). This is a
resource/power warning for that artificial contrast, not evidence that
the actual model's effect is that small. Full local testing and fresh
repository CI are required; no fresh Lean compilation is claimed locally.


## 7. Corrective specification — R35 and Astra:S6.7c-01–05

The initial report and its SHA-256 are preserved exactly. The corrective
report is a separate development artifact. These are specification
corrections, not findings from trained models.

| Finding | Corrective action |
| --- | --- |
| S6.7c-01 | JSON-driven preparation roster, separate 0.95 level, unchanged 101 anchors. |
| S6.7c-02 | Shared/adjacent passage cells retain honest zero lower duration. |
| S6.7c-03 | Rational upper deadline enclosure and exact schedule comparison. |
| S6.7c-04 | Frozen whole-block roster required by paired and return summaries. |
| S6.7c-05 | Explicit marker/context/mapping challenge; real scaffold and measurement remain unqualified. |
| R35-01 | Stateless SGD force/sham, separately diagnostic AdamW, full-dose proportionality qualification. |
| R35-02/03 | Unchanged cross-entropy objective; explicit training-mechanics/no-restoration rival; dynamics may fail to emerge. |
| R35-04 | Actual gate exercised by null; variance-sensitive inference deferred to independent prospective registration review. |

R35-05/06 timing and joint-profile corrections remain intact. No
historical report, accepted synthetic benchmark, Lean statement, formal
status or empirical claim changes. Fresh independent examination and CI
are required; no trainer or empirical execution is authorized.

Corrective local examination (2026-12-28 ET): 36/36 focused tests
(16 pilot and 20 qualification). Corrective report SHA-256:
`fd7eb91e1d3e3f63246d45e05924225ff5fc8ca6c8874f60f61c712c98d15246`.
All four preceding report digests remain unchanged. The matched force
scale fixture distinguishes proportional rates from saturated rates;
the shortcut fixture distinguishes declared-context reading from a
constant-positive response. Neither constitutes a trained-model result.
The high-variance null still gives 0/128 joint passes using the actual
gate, and its positive witness passes. The twelve cadence/power cells
still select no n, and the prefix timing replay preserves the input
digests. The actual uncertainty model, training scaffold, comparative
fit, statistical registration and execution remain outstanding.


## 8. Second corrective specification — Astra:S6.7c-06 through 08

The prior corrective report is preserved byte-for-byte. A common
intervention coefficient must not be qualified by averaging two
incompatible effective inputs.

- S6.7c-06: independent history-specific resolution, interval compatibility
  with the pooled point, paired within-block differences, and all residuals
  against one shared conversion. The exact 256-block, two-history
  counterexample (0.1 versus 1.9) is rejected; a common slope of 1 passes
  the same point-fixture gate. Each paired history contrast has 256
  independent units, not 512.
- S6.7c-07: the stationary comparator preserves raw probability, including
  0.10 and nonidentity anchor endpoints. Zero dose, zero rate, balanced
  drift and nonzero update are regression-tested.
- S6.7c-08: the shortcut gate now rederives all three probabilities from
  complete vocabulary logits and checks the asserted intervals against
  them. A background-dominated or rival-dominated cell fails even if
  its designated answer pair has the correct internal ordering.
  Actual uncertainty construction and training remain unqualified.

The same shared-force model is retained, not a history-dependent
conversion introduced in response to a counterexample. Insufficient
evidence of common force is an unqualified instrument; it is not a
model-positive result.

Claude's A35-01–03 are explicit Step 6.7d obligations. Before registration,
freeze a finite learning-rate grid and selection rule using qualification
clones only, require a resolved u=1 slope per history, and qualify the
chosen rate for the complete dose roster including F5. No qualified
F5 dose means untested. The current 0.001 SGD rate is provisional.
The mechanics rival's current point forecast can still fall outside a
nonidentity ruler; choose and independently review either a common raw
score or explicit forecast-only saturation retaining the raw trace.
Never clip actual observations. Provide comparable calibration-only
joint uncertainty draws (rate, drift, initial state, ruler) for rival
and Objectiva forecasts, with no model favored by point versus mixture
scoring. These are not implemented empirical calibration or trainer
claims in this correction.

No historical artifact, governing equation, Lean proof, claim status or
authorization changes. This revision remains on HOLD for independent
examination.

Local development examination (2026-12-28 ET): 38/38 focused tests
(18 pilot, 20 qualification), 6/6 pinned renderer tests, LINKS_ONLY_PASS
and RENDERED_LINKS_PASS. Second corrective report SHA-256:
`ff14cf0b06cd68a7144ccf900fb51c5908fed07bef7fedcb990826cf00f79a6d`.
All five previously committed development/synthetic report digests are
unchanged. The pooled mean in the heterogeneous fixture is still 1,
but its history resolution, shared interval and residual guards fail.
The stationary rival forecasts return at every checkpoint. The equal-loss
null remains 0/128 joint passes and no power combination qualifies.
These are deterministic development fixtures, not trained-model
observations. Fresh GitHub CI and renewed independent examination pending.
