# Step 6.7b — Synthetic qualification and falsification controls

**Builder:** Sol. **Review condition:** EXPOSED. **Date:** 2026-12-27 ET.

**Accepted design:** `a8600b833d01d4a2cee30086ef725c79e8096723`
([PR #306](https://github.com/ConnoteFathom/The-Objectiva/pull/306), accepted
after [PR #307](https://github.com/ConnoteFathom/The-Objectiva/pull/307)).
Accepted main: `ad2dded4cdc2c375925ff3e2376c016bce40ed77`.
All three seats approved design only; CI on that revision:
[Lean CORE_PASS](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52200600013),
[Python](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52200600033),
[rendered links](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52200600020).
Astra's S6.7a-07 and -08 were nonblocking design safeguards to incorporate
before an actual run.

## 1. Disposition and scope

Proposed synthetic qualification implementation and report, **not empirical
qualification or permission to run**. No language model was loaded, trained
or evaluated. No external records or human subjects were used. The controlled
synthetic examples validate behavior of parts of a decision procedure in
known artificial settings.

This revision implements a standard-library decision kernel, synthetic
calibration/forecast comparison, executable measurement-gate fixtures,
and preserved adversarial results. It does **not** complete all five
empirical feature estimators, implement the actual LM probes/trainer, or
establish that the joint empirical protocol is feasible. In particular,
the complete comparative positive control is still not established for
timing. The control report's PASS refers to the named synthetic checks,
not acceptance of a pilot, the entire research protocol, or CLAIM-005.

## 2. Reproducible artifacts

- [Synthetic specification](../experiments/claim005_qualification_spec.json):
  frozen design/control settings, fixed seeds, sample sizes, proposed gates
  and explicitly unfilled actual experiment fields. The constants in the
  Python implementation are the executed settings; the specification
  records those settings and the focused regression suite checks key matches.
- [Decision kernel](../experiments/claim005_qualification.py): lineage
  checks, anchors, force calibration, phenotype labels, joint and dynamic
  safeguards, threshold resolution, passage-shape checks, bounded scoring,
  calibration/forecast freeze and independent partition checks.
- [Synthetic runner](../experiments/claim005_synthetic.py): separate
  generator and forecasting implementations, finite-grid calibration,
  synthetic confirmation and replication, all listed control outputs.
- [Initial full report](../experiments/claim005_synthetic_initial_report.json)
  and [initial summary](../experiments/claim005_synthetic_initial_summary.json):
  original failed trial; includes then-current source hashes. It is not
  represented as a rerun of the revised code.
- [Corrected report](../experiments/claim005_synthetic_report.json): complete
  executed results, separate comparison results, intervals, counts and
  manifest/forecast/observation/code hashes.
- [Focused regressions](../tests/test_claim005_qualification.py).

From the repository root (Python 3.12.16 used for this local execution):

```sh
python -m unittest tests.test_claim005_qualification
python -m experiments.claim005_synthetic --out /tmp/claim005-synthetic-report.json
```

The recorded corrected report SHA-256 is
`89754936d1bededde860813d4323f3d3afda9a7e45679bcc5f442036437f613b`.
The runner writes a deterministic JSON report for the same saved code,
environment and seed; bitwise reproduction across Python versions,
platforms and future model-training hardware has not been established.
The initial report is preserved byte-for-byte with SHA-256
`749888d657ff2801f94d40f53639f2122907ebd5428e562f5336a8926fec101f`.
Only the revised executable is shipped; the initial report and source
hashes are historical evidence, not a claim that its original source
snapshot can be rerun from this revision.

The synthetic runner is explicit opt-in and does not fetch anything.
The normal test suite exercises short adversarial regressions without
rerunning the larger synthetic benchmark on every CI run.

## 3. Two additional safeguards, now executable

**S6.7a-07.** For an informative dynamic reduction test, the independently
measured lower bound on E(0) must exceed ε and the planned bound must be
eligible. Initial satisfaction, initial overlap with ε, and above-tolerance
but ineligible cases are counted separately. The dynamic denominator
contains all prospectively eligible above-tolerance starts, including
unresolved observations. A failed dynamic comparison is not rescued by
initially satisfied runs. The deadline function uses the non-strict
guarantee and returns zero when the upper E(0) bound is already ≤ε.
The feature-5 scorer receives the registered scheduled observation; exact
schedule selection and proof/verification of its conservative rate are
still required in the actual execution layer. A resolved above-tolerance
observation is conservatively recorded as a violation indicator, not as
independent replicated counterevidence by itself.

The original adversarial allocation (90 initially satisfied, 10 informative
but unresolved) gives zero successful reductions and an inconclusive
dynamic result. A separate fixture with 256 independently indexed above-
tolerance starts and qualified in-tolerance readouts passes the dynamic
criterion.

**S6.7a-08.** Low-C/high-E and upper-root correspondence have separate
assessments and a joined outcome, scored from the same assigned run.
The proposed joint bar is **80% with simultaneous lower bound ≥60%**,
in addition to the two marginal bars. The contingency table is retained.
This is a proposed joint criterion requiring review, not an alteration
of the mathematical result.

| Synthetic observation | Count |
| --- | ---: |
| Both phenotype and root | 600 |
| Phenotype only | 200 |
| Root only | 200 |
| Neither | 0 |
| Total | 1,000 |

Both marginal bars pass; the joint 60% fails. The scorer does not mistake
two 80% marginal proportions for 80% joint correspondence.
A separate jointly positive fixture passes. This scorer covers the
below-lg joint endpoint clause only, not all of F2 (the other basin,
perturbation and contrast checks remain separate).

## 4. Executed synthetic qualification and comparison

### Initial attempt (preserved)

21/24 named synthetic controls passed. Three did not:

1. The joint-margin fixture chose 1,024 rows in interlaced groups of five;
   its margins were exactly 819/1,024, below 80%. The decision rule was
   correct. Change the fixture to 1,000 exactly balanced rows, not the
   decision threshold.
2. The ODE trajectory-positive control was underpowered for the frozen
   simultaneous Hoeffding interval at 256 independent blocks.
3. The independent large-advantage score-gate repeated control was also
   underpowered at 256 blocks.

The revised synthetic design uses 8,192 blocks per positive ODE
confirmation/replication partition, 256 per rival partition, and 1,024
per score-level simulated partition. These were chosen to resolve the
declared artificial effect sizes (e.g., with the family bound 128, the
range-two Hoeffding radius at 8,192 is approximately 0.0457). The revised
benchmark uses new deterministic noise seeds; the score repetition
uses a fixed seeded revised simulation. This is a development correction
of synthetic-control sample sizes, not a post-outcome change to an
empirical registration. The initial failed report is retained.

### Corrected attempt

**25/25 named synthetic control checks passed.** Fifteen short focused
regressions also passed locally. The controls include intermediate
measurement distortion, exposure rather than endorsement, hidden direct
rehearsal, shared checkpoint ancestry, freeze/roster integrity, fixed
phenotypes, non-strict tolerance, joint/marginal and dynamic/initial
distinctions, fold-neighborhood cutoff ambiguity, shared threshold
uncertainty, sub-floor C, censoring, wrong rates and rival-generated
forecasts.

The conditional force calibration fixture estimates κ=1.5 with a
conservative interval approximately [1.301, 1.699]. A contaminated
direct-rehearsal fixture fails. This manufactured matched-clone slope
does not qualify a real instrument or imply the resolution needed for
a near-critical timing estimate.

The bounded score-level simulation (128 repetitions, each with independent
confirmation and replication) had 0/128 joint false passes in a
no-advantage fixture and 128/128 joint passes in a deliberately large-
advantage fixture. One-sided exact all-none limits at 95% give false-pass
upper bound 0.02313 and detectable-pass lower bound 0.97687 **for these
conditional score-level generators**. They do not bound the false
confirmation rate of the full five-feature procedure or show empirical
power. The multiplicity guard uses a conservative frozen synthetic
family-size upper bound of 128 for simultaneous normalized block-loss
and fraction contrasts. Actual multiplicity and sample size have not
been registered.

### Independent ODE and rival trajectory challenges

The synthetic generator uses an independent explicit midpoint solver
with step 0.005 and an independently coded field. Forecasts use the
repository's existing RK4 calibration trajectory helper with step 0.025.
The candidate and eight rival families receive the same synthetic
calibration histories and dose inputs. Each chooses among a finite grid
of candidate parameters by calibration-only C/E absolute prediction
error. The generating ODE rates are deliberately within that grid to
test distinguishable synthetic recovery. The fit includes latent A0;
the observed inputs do not contain A readings. The crude discrete
grid, fixed A0 parameter, toy observation noise, fixed history conditions
and rival laws are **synthetic fixture constructions**, not a frozen
estimation method for real model weights. There is no full latent-A
profile from actual measurements here.

The manifest separates instrument, calibration, confirmation and
replication; assignment IDs, ancestry, checkpoint blocks and prompt/
descriptor families cannot cross partitions. Forecasts are hashed before
the held-out fixture observations are generated. All assigned records
are scored; a missing record must be represented explicitly, not dropped.
Each synthetic benchmark uses independent observation noise from
deterministically seeded streams. The generator and candidate share the
stipulated equations only on ODE-generated fixtures; this is a positive
control, not an observation of reality. The rivals' finite-grid
generators and forecasts are independently coded equivalent simple
laws, intentionally giving each rival a fair matching positive control.

| Generator | ODE trajectory comparison (confirmation + replication) | Complete three-score comparison |
| --- | --- | --- |
| Objectiva-compatible independent ODE | Pass | **Not established** |
| Persistence | Not established | Not established |
| Linear | Not established | Not established |
| Logistic | Not established | Not established |
| 1D autoregression | Not established | Not established |
| Joint 2D autoregression | Not established | Not established |
| Fixed-anchor relaxation | Not established | Not established |
| Direct effects | Not established | Not established |
| Smooth sigmoid dose response | Not established | Not established |

The held-out ODE-generated confirmation mean upper trajectory error
is about 0.00113 vs the best rival about 0.06911; the replication
figures are 0.00113 vs 0.06911. The ODE comparison clears the
trajectory-specific bar in both partitions. No rival-generated benchmark
establishes ODE superiority on that bar. The intentionally incorrect
ODE parameters yield worse trajectory errors as required.

**Do not infer full positive recovery.** The separate timing score is
interval-censor-aware and conservatively compares lower rival loss to
upper candidate loss. For example, in the ODE-generated confirmation
fixture the ODE upper time score is approximately 0.05556, the direct
effects rival's upper time score is 0.09261, but its lower time score is
approximately 0.03705. The conservative paired improvement is negative
(about −0.01851); the logistic time comparison also does not resolve its
adjusted positive lower bound. Consequently the full comparison returns
NOT_ESTABLISHED, in both partitions. We have not retroactively changed
the cadence, censoring rule, comparator or scoring requirement to gain a
pass. These fixed-grid E-tolerance timing exercises are not a test of
the conditional bottleneck exponent. Separate profile/shape fixtures
show that shared calibration uncertainty, minimum C and a missing
passage preclude a resolved slope; a compatible shape is not evidence
of comparative or empirical support.

The recovered trajectory result and the successful negative controls
justify further construction of the instruments. They do not discharge
the accepted requirement for the full decision procedure to recover
distinguishable registered effects. The full positive timing control
must be reviewed and resolved prospectively; a complete four/five-feature
confirmation engine is not claimed finished.

## 5. What remains before the first actual model run

The next deliverable should make the pilot executable under review:
pin the actual model architecture/checkpoint or from-scratch initialization,
tokenizer, neutral descriptor prompt generator and exact disjoint banks,
calibration/anchor targets, optimizer and buffer reset arms, observation
cadence, isolation settings, and deterministic manifests. Confirm that
reference anchor validity, intermediate scaling and force mapping can
be tested independently of final outcomes. Produce and review the actual
probe-fitting and readout code, rate/history fit and joint profile,
frozen per-start probabilities (including ambiguous and near-fold starts),
schedule selection, passage bracketing and censoring scorer, all five
feature-specific tests with independent sample-size and multiplicity
plans, and analysis artifact/weight hashes. Resolve the synthetic timing
positive-control gap without tailoring the comparison to test outcomes;
if a comparator is observationally indistinguishable, record that fact.

A small non-human neutral-descriptor LM qualification pilot, not a
confirmation run, is the first intended actual experiment after those
instruments and its authorization are accepted. No human recruitment,
existing personal data, trainable consciousness claim, or empirical
promotion follows from this step. If the required scale or resolution
cannot be qualified, report the failure and stop before confirmation.
If the pilot qualifies, freeze the separate confirmation and replication
registration before opening new outcomes.

## 6. Review request

- Astra: attack the actual synthetic decision functions and artifacts,
  especially denominator/contingency, missing and mutated records,
  interval/censoring, and the preserved failed positive timing comparison.
- Claude: check the implementation's mathematical and statistical scope,
  exact cutoff semantics, independent-block and shared-threshold handling,
  calibration/forecast correspondence and the synthetic/actual boundary.
- Gemini: examine whether the proposed qualification progression can
  genuinely discriminate real measurements, comparator superiority and
  synthetic procedure validation.

CLAIM-005 remains PROPOSED. The five formally verified ledger claims
and all mathematical declarations are unchanged.

## 7. Second corrective revision — independent examination of PR #308

Astra independently reproduced the previous 25/25 report at
`9bc812e289e7b984f74542a3f71841ebea353d3d` and found three blocking
decision defects (S6.7b-01 through -03) and three nonblocking issues
(-04 through -06). Claude's R33 review independently confirmed the
report and recommended symmetric sample sizes and a shared-event timing
contrast. The old two reports and their source hashes are retained
unchanged; the current implementation no longer asserts that those
historical source hashes describe the corrected code.

### Record and measurement guards

- **S6.7b-01:** Every forecast and observation must contain the complete
  frozen checkpoint roster, in order, with exactly two finite unit-scale
  coordinates per present checkpoint. A missing observation must have an
  explicit null checkpoint; forecasts cannot have missing checkpoints.
  Both the freeze validator and standalone scorer reject truncated
  observations and forecasts. Missing readings contribute their entire
  conservative absolute-error interval over the unit ruler and retain the
  original denominator. A missing terminal-window observation prevents
  terminal phenotype confirmation (and gives an uninformative endpoint
  score interval), rather than reclassifying an earlier window as the end.
- **S6.7b-02:** The crossing locator retains the last known above-tolerance
  checkpoint before the first possible crossing, including missing or
  ambiguous observations. A rebound cannot move that lower bound
  forward. Without a definite crossing, the event-free horizon remains
  at that earlier checkpoint, or unknown if no such checkpoint exists.
  This brackets the first *sampled* possible crossing, not unobserved
  continuous-time excursions between checkpoints.
- **S6.7b-03:** The slope gate requires at least four distinct dose
  levels, positive distinct represented excesses and an eightfold span
  in every joint profile. Repeated observations may improve precision
  within an aggregated dose level; they do not count as extra dose levels.
- **S6.7b-04:** Empty, duplicate or unknown comparative channels are
  rejected rather than allowing an empty comparison to pass.
- **S6.7b-05:** Calibration assignments retain their actual raw dose and
  history identity. The report exposes these assignments, and the manifest
  hash incorporates them; the held-out assignments also retain history IDs.
- **S6.7b-06:** The original structurally high-loss null control is retained.
  An additional independent equal-expected-loss null has both models'
  losses wholly within the absolute 0.10 ceiling. It challenges the
  superiority rule itself rather than simply failing the absolute bar.

### Shared-event timing and symmetric synthetic challenge (Claude:R33-02–04)

The prior timing comparison used independently worst-case candidate and
rival score bounds. For the updated synthetic benchmark, the uncertainty
is shared: at each timing-grid entry let y be a compatible binary event
indicator, and let c and r denote the candidate and rival event
probabilities. The conservative absolute improvement is the minimum of
`(r-y)^2-(c-y)^2` over the same admissible y. For the 10% relative
criterion use the corresponding minimum of
`0.9*(r-y)^2-(c-y)^2`. Both are averaged over the fixed grid, then
over independent blocks. The relative contrast must be nonnegative and
the adjusted lower confidence bound for absolute improvement strictly
positive. Separate score-only artificial controls retain the old
conservative interval method; shared observation cases are checked
against the recorded time losses and model inventory. No claim of
complete sharpness of these interval bounds is made.

The 13 scheduled checkpoints and six timing-grid values are unchanged.
The point-derived 0/1 time forecasts are degenerate probability forecasts;
actual joint-profile predictive probabilities and prospective cadence/power
simulation are still required in the pilot specification. The direct-effects
rival is timing-indistinguishable on this grid in the ODE fixture; timing
alone cannot establish comparative superiority. The prior timing failure is
not erased. A single robust feature-5 deadline violation is labeled
VIOLATION_INDICATOR, not independently replicated counterevidence.

All nine generators now use 8,192 independently noise-seeded synthetic
blocks per confirmation and replication partition, cycling through nine
distinct history/dose conditions (not 8,192 distinct conditions). The
same registered empirical sample size must later be used for every
synthetic control relevant to the empirical confirmation plan. The
symmetric run is a development examination, not an empirical
registration. Neither these controls nor the timing contrast authorize a
real-model pilot.

The new report is
[second corrective report](../experiments/claim005_synthetic_corrective_report.json).
The earlier 21/24 and 25/25 reports remain historical artifacts at their
original digests. A new examination and maintainer acceptance are required.
CLAIM-005 remains PROPOSED; no experiment has been authorized.

### Executed corrective results

Python 3.12.16; command
`python -m experiments.claim005_synthetic --workers 4 --out /tmp/claim005-synthetic-corrective.json`.
The workers evaluate independent seeded generators; the report does not
depend on worker completion order. SHA-256 of the recorded report:

`d4b6d843944872a522f1b2f93f1fc7e026c7996d9bbf6748338982c4739c1b13`

| Examination | Result |
| --- | --- |
| Named synthetic controls | 33/33 passed |
| Focused regression tests | 20/20 passed |
| Held-out synthetic records | 147,456 (9 × 2 × 8,192) |
| ODE trajectory comparison | PASS in both partitions |
| Rival-generated trajectory/full false support | 0/8 in both partitions |
| ODE full comparison | NOT_ESTABLISHED in both partitions |
| Original high-loss null, joint passes | 0/128 |
| New low-loss equal-expectation null, joint passes | 0/128 |
| Detectable score positive, joint passes | 128/128 |

The two conditional null generators each have one-sided 95% exact
all-none upper bound 0.0231324, and the deliberately detectable
positive generator has lower bound 0.9768676. These are synthetic
score-level checks only.

The paired timing contrast is identical across both ODE partitions:

| Rival | Mean lower paired improvement | Adjusted lower bound | Timing result |
| --- | ---: | ---: | --- |
| Direct effects | 0 | −0.0456638 | NOT_ESTABLISHED |
| Logistic | 0.0555420 | +0.0098782 | PASS |

The direct-effects relative contrast is negative (about −0.0055562),
and the logistic relative contrast is positive (about +0.0444316).
The full comparison remains NOT_ESTABLISHED because the direct-effects
timing forecasts are observationally indistinguishable on this fixture
grid. The two ODE mean upper trajectory errors remain approximately
0.00112815 and 0.00113083. No actual instruments or real-model
observations have been produced. Fresh CI and renewed independent
examination are outstanding for this revision.
