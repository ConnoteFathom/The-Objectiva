# Step 6.7d — Trainer and measurement construction

**EXPOSED — construction only, HOLD for independent examination.**
Accepted base: `34516348e09deefd08855597b97457e8949585da` (PR #311,
second correction `234e36a`; review records #314). All three CI workflows
passed there; Astra withdrew all eight objections within specification scope.
Connor approved construction. No empirical execution is authorized.

This revision builds the actual forward/backward decoder, training and
readout collector, and prospective qualification/forecasting contracts.
It is not an empirical registration or result. No proposed experimental
model weights were initialized, trained, downloaded or evaluated. Only
tiny numerical arithmetic fixtures and synthetic score/manifest controls
were run. No claims, Lean declarations or historical reports changed.

## 1. Construction and separation

**Corrective revision:** The original construction was examined at
`728ab511f0f03a04c9d457a9446f334149876743` (Claude review 36, PR #316,
and Astra's independent examination). Historical statements below
describe that revision; the corrective contract in section 7 supersedes
the earlier checkpoint, qualification and archive-status details.

| Artifact | Role |
| --- | --- |
| [Decoder](../experiments/claim005_decoder.py) | NumPy-only optional experiment backend: pre-LN causal decoder with tied token embedding/output, learned positions, multihead attention, two-layer width-64 architecture, MLP 128, tanh approximation to GELU, final layernorm, float32 independent normal initialization, analytic reverse derivatives. |
| [Trainer and collector](../experiments/claim005_trainer.py) | Exact training sequences and answer-token CE, frozen independent cohort and seed inventory, cloned checkpoints, plain SGD and separate AdamW diagnostics, raw full-vocabulary readouts, archive verification, point ruler fitting and point-only measurement/force diagnostics pending a registered interval method. |
| [Block inference and fair rival forecasting](../experiments/claim005_force_design.py) | A35-01–05 prospective inference and qualification, paired model draws, forecast-only saturation. |
| [Construction plan fixture](../experiments/claim005_trainer_plan_fixture.json) | One declared independent block per cohort, inventory and code hashes only. This is NOT an actual empirical allocation. |
| [Contract checks](../tests/test_claim005_trainer_contract.py) and [arithmetic checks](../experiments/claim005_trainer_checks.py) | Synthetic and microfixture examination, not training the proposed experiment. |

The app and ordinary Python test discovery remain standard-library only.
An isolated CI job installs NumPy 2.3.5 on Python 3.13 and checks the backend.
It is an additional required prerequisite of the existing aggregate
`tests` job: failure, cancellation or skipping does not pass the aggregate.
No Lean or pre-existing Python test job is removed or weakened.
The local backend is NumPy 2.3.5 on Python 3.12.16; cross-machine bitwise
training reproducibility is not assumed.

The public collect command and block collector fail before model
initialization, data access, or file output because the authorization gate
is closed. No command-line switch can turn it on. A separate reviewed
release and Connor's explicit execution authorization are needed. This is
an operational safeguard, not a security sandbox against someone modifying
the source or invoking backend arithmetic manually.

## 2. Trainer and measurement

- The initial architecture is unchanged except specifying the standard
  tanh approximation to GELU and the CPU NumPy implementation. The
  model is independently randomly initialized using a fixed block seed.
  Right-padded inputs contain only prefixes; neither the answer nor EOS
  enters the loss input. The complete vocabulary is scored at the last
  unpadded prefix position. Causal masking excludes future tokens.
- Fixed contextual scaffold: 72 rows, 36 per channel. Each channel
  crosses correct/absent/conflicting markers with normal/exchanged
  response mappings independently, with equal positive/negative labels.
  For E there are three endorsement and three nonendorsement contexts;
  C repeats its two contexts three times. Only train-role questions
  are in these rows. The 72 held-out context questions and all independent
  banks have different prompt identities. The model may fail to generalize.
- Proposed 100 scaffold AdamW updates, then common checkpoint clone for
  each preparation history or each distinct anchor mixture. The three
  100-update histories remain exactly those from the accepted design.
  Each primary forced/sham clone starts from the same prepared weights,
  fresh stateless SGD, zero momentum/weight decay and the same ordinary
  and E-only withdrawal batches. Full-vocabulary answer-token CE remains
  the loss, not an imposed Objectiva dynamic. Separate retained/reset
  AdamW arms use the fixed .001 preparation rate; they are diagnostic and
  never used for force qualification.
- Four independent qualification cohorts: ruler_fit, instrument_verify,
  force_select, force_verify. The latter is conditionally assigned one
  selected learning rate. Seed, model/optimizer hashes, source identities,
  full logits and complete record rosters are retained; future authorized
  collections also record runtime metadata. Hashes establish consistency,
  not authenticity or a claim of statistical independence.
- Fit a point affine ruler only from the independent ordinary binary
  anchor probe_fit readings, using all frozen fit blocks. The separate
  instrument verification cohorts must supply intervals for every cell,
  bank and coordinate. The complete 101-anchor inventory, 72 shortcut
  cells, independent reference deviation, worst balanced binary accuracy,
  bank agreement and intermediate deviation checks cannot silently lose
  a block or row. Full vocabulary logits are rederived; the declared
  interval must contain each point, and mass safeguards apply across
  the entire interval. Observations outside the ruler are unqualified,
  never clipped. A bank interval must contain both bank/reference point
  readings before it can accompany the force archive.
- **The actual readout uncertainty estimator and joint coverage are still
  outstanding.** Conditional interval gates do not estimate uncertainty
  from one logit vector or manufacture precision from overlapping banks.
  A point-only result is not a qualified observation.

The real training archive collector is implemented but locked. The
arithmetic checks use small, unrelated arrays and seeds: finite
differences across every parameter family (including tied embeddings),
causal/readout padding invariance, exact full-vocabulary cross entropy,
stateless SGD scaling, AdamW retained/reset distinction and same-process
float32 initialization/update reproducibility.

## 3. A35-01, A35-04, A35-05 — Force identification

Prospective grid for force SGD rate: .001, .003, .01, .03, .1.
Prospective qualification dose grid: 0, .3, .5, .8, 1, 1.4, 2, 4, 8, 16.
These are proposed finite grids for review, **not empirically qualified
values**, and they may prove infeasible. The high-force F5 planner only
considers a dose from the independently verified qualifying grid. If no
dose meets the exact joint F5 and horizon requirements, F5 is untested.
The deterministic selection rule is the smallest LR satisfying the entire
selection-cohort gate; a disjoint verification cohort must qualify it
again at the same rate. No outcomes or training results were used to
choose these grids. No optional stopping or retry-until-pass.

For every history and dose, use a complete crossed roster. At fixed dt
and matched initial E, the sham-adjusted log rate is
`D = (log(E_sham_final) - log(E_dose_final))/dt`. Each independent
block contributes one value to the history-specific rate at u=1, its
pooled mean K, each within-block paired history difference, and each
residual D-u*K. This preserves the dependence from cloned starts and
the estimated shared scale. All histories must have positive lower
bounds; the paired history-difference interval must lie wholly within
±0.10 times the positive lower bound on pooled K. Residual intervals
must fit inside both ±0.05 and ±0.10*u times that same lower bound;
the mean absolute direct C change upper bound must be <=0.05. No
non-rejection-of-zero rule. No per-row residual cap. No history-dependent
kappa introduced. A mean effect is not proof that every individual
realization obeys the ODE.

The proposed simultaneous bound uses the fixed-range empirical Bernstein
inequality from [Maurer and Pontil (2009), Theorem 11](https://www.learningtheory.org/colt2009/papers/012.pdf):
for a bounded block variable, sample variance V, range R, sample size n
and family of F two-sided intervals, radius
`sqrt(2*V*log(4*F/alpha)/n) + 7*R*log(4*F/alpha)/(3*(n-1))`.
Both endpoint bounds of an uncertain input interval count separately.
All prespecified learning-rate candidates, histories, paired differences,
residuals and direct-C tests are included in the selection family.
For E above the independently qualified fixed floor L, sham-adjusted
rate range is ±(-log(L)/dt), with related fixed ranges for paired
differences/residuals. A reading below the floor makes the gate
inconclusive; no clipping, trimming or data-dependent range. The use
of measurement intervals is conditional on their joint coverage; the
combined alpha allocation (measurement, force selection and independent
verification) still requires prospective registration. These are
fixed-n bounds, not confidence sequences or permission for adaptive
sample-size selection. The actual counts/floor/budget and power are
not registered.

Development fixtures deliberately show a common-force noisy block
design can pass the equivalence gate with enough blocks, while the
same 256-block fixture cannot resolve equivalence and 40% history
difference fails. The artificial 8,192-block case is a deterministic
score check, not a power estimate or recommended empirical n.
All twelve Step 6.7c unsuccessful power configurations stay preserved.

## 4. A35-02 and A35-03 — rival forecasts

For training-mechanics forecasts only, propagate the raw pair probability
through the accepted discrete recurrence under the identity ruler.
Archive the raw trajectory, map it through each frozen calibration
draw's affine ruler, and saturate **forecast values only** outside the
ruler to the same [0,1] common outcome scale. A genuinely out-of-ruler
measured observation remains unqualified. The stationary correction
from 6.7c is unchanged.

The mechanics comparator takes joint draws of rate, drift, raw E0,
C0 and ruler, aggregates mean paths, endpoint probabilities and
sampled-crossing CDFs exactly as the Objectiva candidate. The paired
profile helper requires unique draw IDs, common calibration block
resample identities and the identical normalized starting C/E between
models; no confirmation or replication block IDs. Draws are at the
prepared force onset; a proposed preparation history must be accounted
for in the later calibration procedure. The helper consumes supplied
draws: no fitted calibration parameters or uncertainty coverage is
claimed. The other accepted comparator families still require real
calibration fitting and matching uncertainty before registration.

## 5. What remains before any pilot

- Independently examine this exact trainer and measurement contract,
  including the NumPy implementation, initialization/clone identity,
  prompt leakage and all A35-01–05 choices.
- Complete and review actual measurement interval construction,
  metrological floor and combined uncertainty allocation. Define exact
  qualification and calibration budgets, complete executable collectors
  for calibration trajectory schedules, calibration-only fitting and
  joint resampling (including latent A, rates, rulers and all rivals).
- Prepare a separately authorized qualification/calibration release.
  The current collection gate is closed. Neither this PR nor CI trains
  the experimental model. Qualification can fail; confirmation remains
  a subsequent separate decision.
- Full five-feature estimators, empirical power and registered sample
  design remain outstanding; re-run all controls at actual settings and
  freeze predictions before confirmation/replication. No human study
  authorized.

The scope remains a controlled neutral-token learning system, not
human cognition, consciousness, ordinary language competence or proof
of empirical hysteresis. CLAIM-005 remains **PROPOSED** and the five
formal statuses remain unchanged.

## 6. Reproduction without empirical execution

```sh
python -m experiments.claim005_trainer plan --blocks-per-cohort 1 --out /tmp/claim005-plan.json
python -m unittest tests.test_claim005_trainer_contract tests.test_claim005_pilot tests.test_claim005_qualification
# Optional experiment backend only; app does not require NumPy:
python -m experiments.claim005_trainer_checks
```

The committed plan fixture contains no learned parameters, calibration
profiles, observed measurements or empirical n. All previous reports
remain byte-for-byte unchanged. No empirical execution is authorized.

Local construction checks: 54/54 focused tests (38 accepted synthetic and
pilot tests, 10 new standard-library contract tests, 6 isolated backend
arithmetic tests), six pinned-renderer tests, LINKS_ONLY_PASS and
RENDERED_LINKS_PASS. The normal suite inventory is 925, plus the six
isolated arithmetic tests. Full local testing and fresh GitHub CI
must be reconciled; no local Lean rebuild is claimed. Plan fixture file
SHA-256 `bed65ddd52dae512f53b46405352cc87c5a788ed8432b0348ea19d2bdc15ca78`;
canonical plan digest `8ed435973b50438484a93072813ef78a815a17824f78782e60a16e7a103b0b95`.


## 7. Corrective construction — review 36 and Astra:S6.7d-01–03

**HOLD — construction only.** The original CI YAML contained an unquoted
`--only-binary=:all:` scalar and GitHub reported a zero-job failure
(run 52388531472). Quote the installer command; all five job mappings
parse locally. The original Lean run 52388589751 lost its hosted runner,
not a demonstrated Lean proof failure. Fresh CI on the corrected head
is required; no Lean source changed. Pin OMP and OpenBLAS threads to 1
in backend CI and in the proposed clean-process collector, record the
environment and backend configuration, and do not infer cross-platform
bitwise reproducibility from these pins. The arithmetic fixture now
perturbs every parameter tensor and checks with a relative tolerance
(2e-4, absolute 2e-8 for near-zero gradients). No registered model is run.

- **R36-02:** freeze an explicit *unregistered* uncertainty specification
  in the hashed plan (method, source hash, parameters and coverage are
  null). No interval method or empirical uncertainty estimate is invented.
  Archive-facing instrument results, force rows and force-stage results
  are POINT_ONLY (or failure); point and supplied nonzero intervals can
  only exercise diagnostic fixtures. Neither can establish qualification.
  The actual interval estimator, its identity/parameters, nonzero interval
  validation, synthetic coverage replay and joint error allocation must
  be independently reviewed and bound to a future plan before collection
  can be enabled. Existing low-level synthetic arithmetic PASS results
  have no authority to authorize a dose, sample or empirical run.
- **R36-03:** archive all ticks 0 through 10, each with full logits, model
  identity and optimizer state, and use only ticks 0 and 1 (dt = .01)
  for the force measurement. The first update is a finite difference,
  not an exact derivative; nonlinear readouts may still fail. The
  ten-update endpoint is not a proportionality test. Fix nested prefixes
  at cutoffs 1.4, 4, and the full maximum (deduplicate identical prefixes);
  all assigned dose records are retained. A dose below the E floor
  disqualifies its containing prefix, not smaller prefixes. Charge all
  prefixes and rate candidates to the simultaneous family. Select the
  smallest rate with a passing prefix; verification may restrict but
  never expand the selection-qualified dose roster. The floor and
  sample sizes are not registered. No decision threshold is relaxed.
- **Astra:S6.7d-02:** low-level verification re-runs the complete frozen
  selection calculation from candidate rows, candidate inventory,
  selection block identities, design and floor, and compares the entire
  record and digest. Archive-facing verification additionally requires
  the exact selection cohort archives and interval inventory, reproduces
  their evidence hashes and selection result, and verifies the assigned
  rate. Incomplete or retrospectively substituted decisions fail closed.
  The unsupported empty selection record is rejected. These are internal
  consistency checks, not contributor authentication.
- **Astra:S6.7d-01:** the conditional synthetic high-force planner requires
  the exact verification artifact digest and its selection/row provenance.
  Reject draws outside the resolved positive conversion interval; this
  is a deliberately conservative compatibility guard, **not** a claim
  that a confidence interval is the distribution's support. Use the
  verification lower conversion bound with every supplied parameter draw
  for the F5 force and deadline calculation. Archive the conversion
  interval, verification digest and draw digest. The demonstrated
  incompatible kappa=8 draw cannot qualify from a kappa=1 verification.
  Compatible draws with insufficient force cannot qualify either.
  A future statistical plan must reconcile calibration and verification
  uncertainty jointly; the current archive-facing POINT_ONLY result
  cannot be used as a verified artifact. No empirical F5 eligibility.
- **Astra:S6.7d-03:** archives now validate full vocabulary logits in
  every required bank and shortcut, initial/final model digests and
  matching checkpoint identities, optimizer types, rates, steps, moment
  records, diagnostic-arm provenance, finite loss components and exact
  objective composition, and required runtime metadata. Missing payloads
  fail at the archive boundary even if rehashed. No claim of authentication
  or proof that external records were honestly collected.

The original plan fixture and six historical reports remain unchanged.
The revised construction-only fixture is
[claim005_trainer_plan_corrective_fixture.json](../experiments/claim005_trainer_plan_corrective_fixture.json).
Its source hashes supersede those in the original plan. Both fixtures
have one block per cohort and no registered empirical n. Tests exercise
Astra's incompatible conversion and empty selection counterexamples,
missing measurement/metadata/loss/checkpoint mutations, a point-only
instrument guard, and a common first-update prefix with higher doses
below the floor. Two initial positive score fixtures were unresolved
under the stricter bounds; the historical-style conversion fixture
uses a fixed floor .84 instead of .8, and the prefix fixture uses 16,384
instead of 8,192 synthetic blocks. These are numerical fixture settings,
not actual qualification settings, empirical n or a power result.
No collection, model learning, confirmation or replication is authorized.
CLAIM-005 stays PROPOSED.

Corrective local checks: 49/49 standard-library focused tests and 6/6
isolated decoder checks passed; Python 3.12.16, NumPy 2.3.5.
The five-job workflow parses with PyYAML 6.0.3. Ordinary discovery
finds 926 tests (396 mirrors, 66 updater, 464 regressions), plus the
six backend checks. Full suite launched; completion and fresh CI
are not asserted. Corrective fixture file SHA-256
`203969bee5e205eac168e3d6a0b0392faa0839d49f2858dad1052a371807e8d5`;
canonical plan digest
`5ac1d8f85bf3a8eabcc560b78f21e2a040e152fc5ad714ad82bd4dccad68365f`.

## 8. Second corrective construction — Astra:S6.7d-04

**HOLD — construction only.** Review 36 addendum (#317, examined revision
`a3359eeec3e923070227aa35d2078fd66bda82c4`) confirms the prior three
adversarial corrections and reports a new conditional deadline defect.

The qualified high-force wrapper now requires a finite unit-scale
`initial_upper` no smaller than every represented initial E. Draws must
represent intervention onset: a preparation-origin distribution must be
propagated before calling the planner. The caller-supplied bound and
draws are checked for internal consistency; no independent measurement
coverage is implied. The successful conditional schedule records the
bound, maximum represented E, full checkpoint schedule, verification
artifact digest, conversion interval, prediction-draw digest and a
digest of the complete planning inputs. The origin and unregistered
bound provenance are explicitly identified. The non-strict time-zero
result is available only when the bound itself and all supplied draws
are at or below tolerance.

The regression uses the previously reconstructed selection and independent
verification fixture. With onset E=.999, the compatible bound .999
supports the schedule's t=10 checkpoint, at raw dose .5; .11 and .10
are rejected before deadline calculation. Also test a one-ULP understatement,
a higher-E draw later in the list, invalid/nonfinite bounds, and the
genuine non-strict boundary E=.10. The earlier accepted pilot's raw
deadline-arithmetic helper and historical reports stay byte-for-byte
unchanged: that helper's isolated rounding fixture is arithmetic only,
not eligibility for the represented trajectory. The guarded construction
wrapper is required for conditional qualified planning.

### Outstanding Claude:R36-07 — force qualification power

Claude demonstrated that the first-update mean-equivalence gate is
not practical at its proposed provisional range, even on ideal point
fixtures. Independently evaluating the variance-free range term at
floor .05, dt .01, family 1110 and n=65536 gives a residual half-width
of about .31598 at dose .3, against the ceiling .05. Even at zero
variance, that component alone requires at least 414,158 blocks at
dose .3; at dose 1.4 it requires at least 764,599. These are necessary
arithmetic constraints under this provisional bound, **not sample-size
recommendations**. The interval estimator and shared ruler dependence
remain unresolved. R36-07 must be resolved before collection
authorization, together with realistic joint measurement intervals,
prespecified estimands, error allocation, power and independent
examination. A blockwise pass-fraction criterion would answer a
different question from a mean-residual equivalence criterion; it cannot
silently replace the latter. No bound or tolerance is loosened here.

The revised plan is
[claim005_trainer_plan_second_corrective_fixture.json](../experiments/claim005_trainer_plan_second_corrective_fixture.json).
Both earlier plan fixtures and all six historical reports are preserved.
No empirical sample, instrument coverage, calibration, or F5 eligibility
is registered; archive-facing outputs remain POINT_ONLY, collection
locked, and CLAIM-005 PROPOSED.

Second corrective local verification: 49/49 standard-library focused
checks, 6/6 isolated backend arithmetic checks; LINKS_ONLY_PASS.
Ordinary discovery: 926 tests; full suite launched, completion
unconfirmed. Fresh repository-wide CI and renewed independent review
are required. The new fixture reproduced byte-for-byte, file SHA-256
`ed8d271525621173dd758967dcaa59e82b007f4f5c847987db2a665d9237ae02`;
canonical plan digest
`f7de409161931a92d7b2e26f7c32ad3834cb99b454840fcd6853f7a833044553`.
