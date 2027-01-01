# CLAIM-005 — Empirical phase-transition hypothesis

- Claim ID: CLAIM-005
- Source/version: [The Exonegalysis, untypeset December 2026 revised paper](https://github.com/ConnoteFathom/The-Objectiva/blob/0435397d9a070a09b74ababc80eb0126ba65e53d/docs/files/the-exonegalysis.pdf), Step 3, §IV, Hypothesis 2 and operationalization, PDF pp. 18–19; Git blob `327ead407623296f28d448b8ceac5f4084cfc884`; archive version DOI unverified (see [provenance](README.md#source-provenance-and-review-snapshots)).
- In the first version: unassessed; pre-Lean edition not compared.
- Claim type: Empirical hypothesis (cross-domain).
- Status: PROPOSED (ledger entry).
- Author of record / date: GPT-6.2 Sol, 2026-12-19; paper author Connor M. Craven.
- Reviews / date: Related prior findings [claude:R2-02](../reviews/2026-12-20-claude-review-2.md), [gemini:CLAIM-003 and reconciliation](../reviews/2026-12-19-gemini-review-1.md), [astra:R1-03–R1-05](../reviews/2026-12-19-astra-review-1.md), 2026-12-19 ET, reviewed commit `6e175f051b49924589be4d1ca34323abc86251bb`. Step 1 reviews: [Claude R3](../reviews/2026-12-20-claude-review-3.md), [Gemini review 2](../reviews/2026-12-19-gemini-review-2.md) at `68119c2ec9aa02dd5a92b164ae365e1ee60c1252` (2026-12-19 ET); Astra's S1-01/S1-02 review and reconciliation relayed by maintainer.
- Author's exposure: EXPOSED (Round 1 reviews and their reconciliations at `1141c291574d16c4ce4bdbea82fa17e3890168cc`). Addendum: EXPOSED (Step 1 reviews and reconciliations).
- Formal verification status: Not applicable to empirical validity; component mathematical propositions have separate verification obligations.
- Empirical status: INCONCLUSIVE / unestablished as a general real-system hypothesis; slowing-down prediction not supported in the reported language-model experiments, human near-threshold test unestablished.
- Originality: Unassessed.
- Canonical inclusion / maintainer decision: Existing published hypothesis, separate ledger record merged in PR 244; no new empirical conclusion, canonical change or experiment authorized.
- Correspondence level: Unestablished; proposed predictive correspondence, not demonstrated.

## Claim statement (paraphrase of Hypothesis 2)

The paper proposes that a system undergoing Exonegalysis exhibits an outcome
transition at a measurable critical force with the structure described by the
uncoupled ODE. Its five model-based features are:

1. Return above the critical force and absence of a stable Vanature rest point.
2. Bistability at positive subcritical force, with a persistent Eclipse
   possible in some regimes.
3. One-sided hysteresis and a kick-dependent loss of recovery.
4. Bottleneck slowing with exponent −1/2 for trajectories that pass the
   bottleneck when α≤γ; no generic slowing when α>γ.
5. A finite-time bound on reduction of E given the stated lower bound on A
   and βλ greater than δ(1−A_min).

This record concerns whether those features transfer to measured systems.
[CLAIM-002](CLAIM-002.md) and [CLAIM-003](CLAIM-003.md) record mathematical
portions of the hypothesis; features (2)–(5) beyond their scope need separate
mathematical records and review. The α=γ degenerate boundary and exact
conditions of the slowing estimate require special care.

## Definitions and assumptions

The proposed measurement requires a defined system, a clock, operational
definitions of C and E, a latent or observed A, independent units of force and a
held-out prediction rather than a threshold fitted back from the outcomes.
The paper's example uses language-model training steps and a probe for
representations. The withdrawal loss weight supplies a force unit; only βλ
enters the ODE. This does not define a validated measurement of a person.

## Evidence

- Paper pp. 18–19 gives the proposed language-model measurement and estimation
  protocol. The reported short rating burst healed in 20/20 runs; the
  near-gone experiment recovered in 7/60, with no force dependence or
  slowing. The paper explains that rival words intervened.
- [Experiments record](../experiments/README.md), sections on timing near the
  threshold, reports near-gone confounds and a distributed-rival attempt:
  3/16 recovered, two below the proposed threshold, with no threshold at λc.
  Retain the failures and confounds; neither constitutes affirmative validation
  of the uncoupled prediction.
- In the people's writing and diary checks, the relevant near-threshold
  cases were too scarce to test the slowing prediction. Reported proxy
  comparisons did not establish the reader's empirical validity.
- All of these are reported repository results, not newly run experiments.

### Evidence by feature and system

The overall empirical status remains INCONCLUSIVE / unestablished. These
rows distinguish observed outcomes rather than promote canonical statuses
([claude:R3-05](../reviews/2026-12-20-claude-review-3.md#r3-05-claim-005-needs-a-status-for-each-feature), [Gemini Step 1](../reviews/2026-12-19-gemini-review-2.md)).

| Feature | Language models | People's writing / human data |
| --- | --- | --- |
| 1. Return above threshold; no stable Vanature | No dedicated valid measured-system test. Near-gone outcomes did not track force, with rival-word confounding. | Untested. |
| 2. Subcritical bistability / possible Eclipse | Untested as a separate feature. | Untested. |
| 3. Hysteresis / kick-dependent recovery | Short rating burst healed in 20/20 reported runs, consistent with the kick-bound consequence; full one-sided hysteresis unestablished. | Untested. |
| 4. Bottleneck slowing exponent and branch difference | Not supported in reported runs (7/60 near-gone recovery without force dependence or slowing; 3/16 distributed-rival recovery, two below λc); rival-word confound noted. | Not adequately tested: too few relevant near-threshold observations. |
| 5. Finite-time bound on E | Untested as a measured-system bound. | Untested. |

Consistent observations are not independent validation; distinguish a prediction
not supported in the observed runs from a clean test of the uncoupled model.

## Formal mapping

| Claim part | Lean declaration | Hypotheses relative to claim | What is established / what is not covered |
| --- | --- | --- | --- |
| Model-internal threshold | See CLAIM-002 and CLAIM-003 | Different (mathematical ODE premises) | Conditional model results; no measured-system transfer. |
| Other H2 clauses (hysteresis, bottleneck estimate and finite-time bound) | Future separate mathematical records | Different | Do not infer their coverage from the threshold record. |
| Empirical transfer | No Lean declaration can supply the missing empirical evidence | Not applicable | Requires operationalization and comparative data. |

## Correspondence evidence

The predictive relationship is proposed, not established. Compare outcomes
against independently measured force and initial conditions, validate the
measurement model, and test held-out thresholds, path dependence and time
scales without treating formal proof as data.

## Competing frameworks / prior art

Gemini identifies standard bifurcation theory, critical-transition models
and simpler state-space/opinion-dynamics models as comparators. Test predictive
performance against suitable baselines, including simpler linguistic
predictors before fitting a three-coordinate psychological interpretation.
This record does not independently establish originality or cite a verified
cross-domain equivalence. See [Gemini's Step 1 review](../reviews/2026-12-19-gemini-review-2.md) for the proposed
Step 6 design: compare 1D logistic or autoregressive, Friedkin–Johnsen and
linear trend baselines before fitting the three-coordinate ODE; use held-out
comparisons. Before testing the −1/2 exponent, pre-register goodness-of-fit
criteria, sampling density near the bottleneck, competing power laws and
exponential or logarithmic alternatives as appropriate. These are design
requirements, not tests conducted by this addendum.

## Objections / conditions of correction

A force-independent outcome, missing or misplaced threshold, failure of
specified path dependence, or incompatible measured time-scale behavior
under a validated protocol would count against the corresponding empirical
feature. An unsuitable proxy or insufficient near-threshold observations
makes a test inconclusive rather than supportive. A confirmed discrepancy
between the exact model and the numerical solver is an implementation issue,
not an empirical test of H2.

## Outstanding work

Review the five features and their test definitions separately, design a
measurement and held-out comparison protocol, document existing negative
results, and obtain specialist review before any new empirical work.
The six-step construction sequence defers active cross-domain research to
Step 6. No human-subject study is authorized by this ledger entry.

Step 6.7 is concluded with `INADEQUATE_DISCRIMINATION_FOR_THIS_SCREEN`
(see [closure and handoff](../docs/STEP6_CLOSURE_AND_ORIGINALITY_HANDOFF.md)).
The examined instrument and synthetic design route do not justify a
third attempt, variance pilot or further outcome-informed tuning.
These outstanding questions remain research obligations, not an active
execution plan. A materially different, independently justified design
would require a separate prospective proposal, review and maintainer
authorization. R36-07 remains OPEN; attempt 003 remains LOCKED.

## Step 6.7a — Proposed empirical examination

[Measurement and falsification plan](../docs/STEP6_CLAIM005_PROTOCOL.md):
review the five features against independent measurement, fixed units,
calibration/confirmation separation, sufficient near-threshold resolution,
competing predictive baselines and independent replication. The first
proposed setting is a controlled non-human neutral-descriptor task, with
a measurement-qualification gate before any confirmatory experiment.
No new empirical data or results are introduced. Existing negative
language-model results and inadequately tested human results remain
distinct. CLAIM-005 remains PROPOSED; no human study, experiment, status
promotion or change to canonical content follows from this design proposal.

## Step 6.7b — Synthetic qualification controls (proposed)

[Step 6.7a](../docs/STEP6_CLAIM005_PROTOCOL.md) was accepted after PRs
#307 and #306 merged; all three seats and CI approved the design, not
an experiment. Accepted main `ad2dded4cdc2c375925ff3e2376c016bce40ed77`.
[Step 6.7b](../docs/STEP6_CLAIM005_QUALIFICATION.md) proposes an executable
synthetic decision kernel, initial and corrected control reports, and
the two further denominator/joint safeguards. The initial trial passed
21/24 named controls; the revised trial passed 25/25. The positive
synthetic trajectory comparison passed, but the complete comparative
timing gate remains not established. No actual model was run and
additional instrument implementation and review are required before
pilot authorization. These are synthetic controls, not measured-system
evidence. CLAIM-005 remains PROPOSED.

## Revision history

2026-12-19 — Proposed separate record in response to claude:R2-02 and
Gemini's reconciliation (PR 244, since merged and reviewed).

2026-12-19 — Maintainer-approved Step 1 reconciliation addendum proposal; review references and agreed refinements. Canonical status unchanged, merge pending.

2026-12-27 — Step 6.7a proposed measurement and falsification plan, pending independent examination and maintainer acceptance. No new experiments or status changes.

2026-12-27 — Step 6.7a corrective design following Astra:S6.7a-01–06 and Claude:R32-01–06, pending renewed examination. Common observation labels separated from root forecasts; finite-tolerance deadline made non-strict; qualification and synthetic-control gates strengthened. No run or status change.

2026-12-27 — Step 6.7a accepted (PRs #307 and #306); Step 6.7b synthetic qualification proposal submitted for review. Initial failed controls and unresolved complete timing comparison retained. No empirical promotion or pilot authorization.

2026-12-27 — Step 6.7b second corrective proposal after independent
reproduction and Astra:S6.7b-01–06 / Claude:R33. Checkpoint completeness,
missing observations, crossing uncertainty, distinct dose resolution and
comparison controls strengthened; historical reports preserved. See
[corrective examination](../docs/STEP6_CLAIM005_QUALIFICATION.md#7-second-corrective-revision--independent-examination-of-pr-308).
No empirical execution or status change. Pending renewed examination.

2026-12-27 — Step 6.7b reconciled within synthetic development scope.
All three seats independently reproduced the 33/33 report and previous
blockers withdrawn; PRs #308/#309 merged and CI passed. R34 and Astra's
S6.7b-07/-08 remain design obligations. [Step 6.7c](../docs/STEP6_CLAIM005_PILOT.md)
proposes a controlled neutral-token measurement and pilot specification,
joint-profile forecast/eligibility helpers, prospective timing correction
and statistical design controls. No actual model or empirical run,
registration, promotion, or canonical change. Further construction and
separate authorization required.

2026-12-28 — Step 6.7c corrective specification (PR #311, R35 and
Astra:S6.7c-01–05): separate preparation levels and held-out shortcut
checks, conservative sampled passage/deadline decisions, frozen block
rosters, stateless SGD force/sham and a training-mechanics rival.
Prior development report preserved; no trainer or empirical execution
authorized. See [correction](../docs/STEP6_CLAIM005_PILOT.md#7-corrective-specification--r35-and-astras67c-0105).

2026-12-28 — Second Step 6.7c corrective specification (PR #311):
Astra:S6.7c-06–08 shared-force compatibility across histories, stationary
training-mechanics boundary preservation and full-logit shortcut mass
guard. Claude:A35-01–03 tracked before trainer registration; historical
reports preserved. No empirical execution or promotion. See
[second correction](../docs/STEP6_CLAIM005_PILOT.md#8-second-corrective-specification--astras67c-06-through-08).

2026-12-28 — Step 6.7d construction candidate: [locked trainer and
measurement instrument](../docs/STEP6_CLAIM005_TRAINER.md), block-level
force equivalence and paired mechanics forecast profiles for A35-01–05.
No proposed experimental weights run, actual interval estimator,
calibration fit, sample registration, empirical execution or promotion.
Independent review and a separate authorization remain required.


2026-12-28 — Step 6.7d corrective construction (PR #315):
[review 36 and Astra:S6.7d-01–03](../docs/STEP6_CLAIM005_TRAINER.md#7-corrective-construction--review-36-and-astras67d-0103).
Fix workflow YAML, require complete archive payload and reconstructed
selection evidence, bind conditional high-force schedules to the
verified conversion and use first-update prefix scoring. The measurement
uncertainty method is unregistered; archive diagnostics remain POINT_ONLY.
No empirical execution or promotion.

2026-12-28 — Step 6.7d second corrective construction (PR #315):
[Astra:S6.7d-04 and Claude:R36-07](../docs/STEP6_CLAIM005_TRAINER.md#8-second-corrective-construction--astras67d-04).
Reject a conditional deadline whose supplied initial bound excludes any
intervention-onset draw; record reconciled planning inputs. R36-07 is a
prerequisite to collection, not resolved by the construction fix. The
archive-facing POINT_ONLY ceiling and execution lock remain in force.

2026-12-28 — Step 6.7d accepted (PRs #318 and #315); accepted main
`683ce79df5cd911c07ca11ccf7f32a081b05d184`. [Step 6.7e statistical
feasibility construction](../docs/STEP6_CLAIM005_FEASIBILITY.md)
proposes shared-ruler algebraic enclosures, same-estimand range
analysis, a non-adopted fixed-null product-test candidate and explicit
numerical onset replay. Synthetic sensitivity shows that actual
statistical feasibility remains unestablished. R36-07 and registered
measurement coverage remain open before collection. No empirical n,
qualification, execution or status promotion; prior artifacts and
the POINT_ONLY execution lock are preserved. Independent examination
and maintainer acceptance required.

2026-12-28 — Step 6.7e accepted (PRs #320 and #319); accepted main
`1f42bc9959088cbd87c8e53c5b94c5d2f5bbb65f`.
[Step 6.7f](../docs/STEP6_CLAIM005_REFINEMENT.md) proposes full-contrast
Taylor enclosures for shared-ruler uncertainty (R37-02), conditional
real-arithmetic decoder displacement and CE-gradient bounds (R37-05),
fixed fractional-mixture and relative-margin sensitivity (R37-03/04),
and full-frame onset/block reconciliation (Astra:S6.7e-01/02).
The illustrative norm envelope gives no useful displacement cap;
population support, finite-precision and measurement coverage, actual
noise and joint power remain outstanding. R36-07 stays open. No
alternative method adopted, sample registered, empirical collection
authorized or claim promoted. Independent examination required.

2026-12-28 — Step 6.7f corrective amendment (PR #321):
[Astra:S6.7f-01/02](../docs/STEP6_CLAIM005_REFINEMENT.md#6-corrective-amendment-after-astras-examination).
Report outward excess from returned interval endpoints and preserve the
exact supplied step in both enclosure calculations. Initial report
preserved; all six conditional ruler intervals and feasibility
conclusions unchanged. Claude:R38-03 withdraws the per-block support
proposal; R38-04 alternatives remain unadopted. No empirical execution
or promotion. R36-07 remains open and collection locked.

2026-12-29 — Step 6.7f accepted (PRs #322 and #321); accepted main
`96bd082189d676020286995c16bd447ee6599bde`.
[Step 6.7g architecture design](../docs/STEP6_CLAIM005_BOUNDED_ARCHITECTURE.md)
examines uniform real-arithmetic frozen-feature Gram and projected
nonlinear caps, exact CE mechanics and artificial force, geometry and
feedback controls (R39-03–05, Astra:S6.7g-01/02). The population
mean estimand and tolerances are unchanged; inference on one encoder
is scoped to that encoder. Original decoder preserved. Actual support,
float32 certification, representational capacity, measurement coverage
and power remain unestablished; R36-07 stays open. No method adoption,
empirical n, collection or promotion. Independent examination required.

2026-12-29 — Step 6.7g accepted (PRs #324 and #323); accepted main
`9714c434f6020d80d8891500e03dfbdbf4764c65`.
[Step 6.7h feedback controls and joint prediction design](../docs/STEP6_CLAIM005_FEEDBACK_CONTROLS.md)
preserves Astra:S6.7g-03–05: positive-force and kick-dependent
destinations, generic smooth-feedback fold slowing, and computed-floor
correspondence. Preserves linked per-draw threshold, root, kick, branch
and high-force relations, with revised Claude:R40-03/04 feasibility
and capacity qualifications. Toy rivals and numerical examples are
not empirical evidence or complete forecasts. No gate weakened,
sample size registered, method adopted or architecture selected.
R36-07 remains open; POINT_ONLY and execution lock intact.
Independent examination and maintainer acceptance required.

2026-12-29 — Step 6.7h accepted (PRs #326 and #325); accepted main
`682fd35f26e0be71679910cc9d2691bb83ce1f2a`.
[Step 6.7i matched histories and Ambiture examination](../docs/STEP6_CLAIM005_AMBITURE.md)
preserves R42-01–05 and Astra:S6.7i-01–04: numerical matched-history
existence with equal cumulative force and duration, distinct history
kernels, positive and zero-difference controls, prospective signed
existence/direction/magnitude and coupled temporal predictions.
Exact tangent controllability and a local analytical reachability
argument are recorded separately from numerical matching and future
formalization. Generic hidden-state and actual mechanics competitors
are retained; neither zero residual nor nonzero separation alone
establishes Ambiture. Synthetic point arithmetic only; empirical
matching, coverage, fit provenance, power and R36-07 remain open.
No new feature gate or empirical execution, architecture, statistical
method, sample count or status promotion. Independent examination
and maintainer acceptance required.

2026-12-29 — Step 6.7i accepted (PRs #329 and #328); accepted main
`6f15f194cc82e7fc31e7ea8de4bd2db4d9c94ca8`.
[Step 6.7j discrepancy boundary](../docs/STEP6_CLAIM005_BOUNDARY.md)
preserves R43-02 and Astra:S6.7i-05/06. Four positive matched states,
601 common-rate alternatives, a conditional shared-gain sensitivity
diagnostic with held-out positive and zero controls, the rounded
discrepancy rival, prior-fixture preservation, signed boundary offsets
and repeated crossings. Exact analytical onset-acceleration and
finite-window perturbation relations are distinguished from numerical
point trajectories. Finite resolution cannot discriminate every
arbitrarily small smoothing width. Independent calibration,
complete rivals, formal nonlinear reachability, validated measurement,
power and R36-07 remain outstanding. No empirical run or new gate,
statistical method, architecture, width, sample size or status
promotion is authorized. Independent examination required.

2026-12-29 — Step 6.7j accepted (PRs #330 and #332); accepted main
`ad28d1f387fb676395724ffae64969d6faacfd3b`.
[Step 6.7k reciprocal controls and precision arithmetic](../docs/STEP6_CLAIM005_RECIPROCAL.md)
records the conditional exposure-accumulator limit, both complementary
matched-history families (numerical point matches, not formal
reachability), and an exact nominal positive-force boundary dwell
with numerical sharp/rounded comparisons (R44-02/03, Astra:S6.7j-02/03).
The separate R36-07 work examines conditional linear dose curvature
support and complete prefix precision arithmetic, with adverse and
incompatible scenarios preserved. Actual support, interval coverage,
complete rival calibration and empirical power remain unestablished.
No gate, sample size, architecture or inferential method is adopted;
CLAIM-005 remains PROPOSED and empirical execution locked. Independent
review and maintainer acceptance required.

2026-12-29 — Step 6.7k accepted (PRs #333 and #334); accepted main
`cf9f73b312f9997aaa3c433182050d18f255f23c`.
[Step 6.7l measurement and population-support candidates](../docs/STEP6_CLAIM005_MEASUREMENT.md)
provides deterministic outward readout intervals for complete represented
logits, independent fit-block shared-ruler uncertainty arithmetic,
archive-facing paired summaries, a conditional uniform bounded-head
support certificate and complete exact-real reference replay.
Astra:S6.7k-01/02 are addressed in the new candidate path; R45-03/04/05
are preserved. An explicit anchor-domain feasibility challenge is
recorded without changing the reference or force gate. Actual population
generation, numerical execution correspondence, measurement validity,
coverage and joint power remain unestablished. R36-07 stays OPEN;
no method, architecture, error allocation or sample size adopted.
CLAIM-005 stays PROPOSED and collection stays locked. Independent
review and maintainer acceptance required.

2026-12-29 — Step 6.7l corrective review 46: Astra:S6.7l-01/02
addressed by complete, immutable reference dose rosters and lossless
binary64 dose identities. The initial report is preserved. The
[corrective reconciliation](../docs/STEP6_CLAIM005_MEASUREMENT.md#6-review-46-corrective-reconciliation)
records Astra:S6.7l-03's common-population qualification probability
upper bound and the author's authorization to construct a separately
reviewed signed-deviation reference policy. The accepted gate is
unchanged. R46-03/04 and R36-07 remain tracked; no empirical execution,
gate adoption or sample registration authorized.

2026-12-29 — Step 6.7m: the author authorized construction and
independent review of the [signed reference-only policy candidate](../docs/STEP6_CLAIM005_REFERENCE_POLICY.md).
The original measurement gate remains unchanged; all accuracy and mass
margins, complete assignment accounting and strict force-trajectory
domain/floor conditions are preserved. A separate variance-adaptive
ruler candidate examines R46-03 without selecting an error allocation
or sample size. The diagnostic remains POINT_ONLY or INCONCLUSIVE.
R36-07 is OPEN, CLAIM-005 is PROPOSED, collection is locked.

2026-12-30 — Step 6.7m and reviews 46/47 merged at
`7b70e4ef5daf494abe633314279f1fb77deb86d8` (PRs #335–338).
[Step 6.7n joint qualification feasibility](../docs/STEP6_CLAIM005_JOINT_FEASIBILITY.md)
addresses Astra:S6.7m-01 by enclosing common-ruler bank/reference
differences directly, preserving the assigned target checks and strict
force domain. R47-03 receives a conditional joint fit-scatter,
verification-tail, force-precision and workload budget including
adverse scenarios, centered versus full-width cases and a separate
unadopted error allocation. No actual population, numerical backend,
measurement coverage or power is established. No method, population,
resource commitment or sample size is adopted; R36-07 OPEN,
CLAIM-005 PROPOSED and empirical collection locked.


2026-12-30 — Step 6.7n corrective reconciliation (Astra:S6.7n-01):
the historical initial report is preserved; an exact sigmoid
bank displacement bound eliminates both incompatible kappa=1
scenarios before resource arithmetic. Remaining conditional counts
are recomputed. R48-02/03 establish reference-tail and joint
population/backend/resource go/no-go prerequisites for separately
reviewed construction. See [review 48 correction](../docs/STEP6_CLAIM005_JOINT_FEASIBILITY.md#6-review-48-corrective-reconciliation--astras67n-01).
R36-07 OPEN, CLAIM-005 PROPOSED, empirical collection locked.


2026-12-30 to 2027-01-01 ET — Steps 6.7o–x, consolidated in Step 6.8.
The accepted construction and review sequence is indexed in the
[closure record](../docs/STEP6_CLOSURE_AND_ORIGINALITY_HANDOFF.md#2-construction-and-review-trail).
Attempt 001 ended at the anchor gate (NO_GO); attempt 002 ended at the
force gate (NO_GO). The later finite-dose actuator candidate was not
adopted or executed. Conditional readiness of an engineered response
did not establish independent discrimination against its own mechanics.

2027-01-01 ET — Step 6.7x (PR #366; review records PR #367) concluded
with the frozen outcome `INADEQUATE_DISCRIMINATION_FOR_THIS_SCREEN`.
[Plan](../docs/STEP6_CLAIM005_FINAL_SCREEN_PLAN.md) at
`1cbf3e1331fc949386e44c5949ed3a71664cdaa4`;
[result](../docs/STEP6_CLAIM005_FINAL_SCREEN_RESULTS.md) at
`9359ea4d8ed77f212529044d50a492fc1dc66d19`.
All 96 assignments were retained (43 search refusals, 45 gate refusals,
8 admissible, all external-world); neither world supplied the complete
required roster. Dense interval-terminal and simple-relaxation
forecasts outperform the external-history model on both available
holdouts. Sparse readout leaves terminal intervals spanning [0,1];
the available gaps are inadequate and the nested rival ties the
external-history prediction. No complete-roster score or empirical
power estimate exists. Claude R62-03 and Astra:S6.7x-03 independently
show that even with a zero diagnostic envelope the optimistic pair
counts exceed the frozen 300-pair ceiling at hypothetical spread .003.
The screen is negative for this finite design space, not a universal
nonexistence result, a measured-system refutation, or a theorem
correction. The separate first-report audit is PR #368. The earlier
NO_GO records and all gates remain intact. The reviews support closure
without 6.7y, a variance pilot or attempt 003. CLAIM-005 remains
PROPOSED; empirical status INCONCLUSIVE / unestablished; R36-07 OPEN;
originality unassessed. Step 6.8 is documentation only, submitted for
independent examination and maintainer acceptance.
