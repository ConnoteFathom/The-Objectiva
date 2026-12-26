# Step 6.1 — Claim-promotion audit

**Builder:** Sol. **Date:** 2026-12-26 ET. **Review condition:** EXPOSED.

**Accepted base:** `ee4ff689289588e7a3dd3f7c0e5a2e54b30b7f02` (PRs 281, 280,
282 merged). The maintainer authorized this audit and the next research
stage. This is a recommendation for examination, not a status change.
All six existing records remain PROPOSED. No new empirical experiment,
canonical definition, proof, or numerical algorithm is introduced here.

## 1. Decision standard

Use the [ledger's existing rules](../claims/README.md#id-and-review-rules)
and the [participant protocol](OBJECTIVA_REVIEW_PROTOCOL.txt). Promotion is
a claim-level decision, not an award for the number of tests or the amount
of work. These are independent evidence tracks:

| Track | Evidence required | Insufficient by itself |
| --- | --- | --- |
| Mathematical | Exact statement, domain, assumptions, quantifiers, conclusion, and verified proof correspondence; accepted kernel build and allowed axiom dependencies; independent examination of the inference | Similar theorem name, spectral sign instead of nonlinear estimate, numerical support, or theorem count |
| Implementation | Reproducible code matching the stated rule/invariant, adversarial cases, regression tests, and successful candidate CI | A proof about exact reals, passing examples without coverage, or an output that happens to be correct |
| Empirical | Independently justified observables, fixed protocol and exclusions, comparison baselines, measurement uncertainty, held-out predictions, adequately sampled outcomes, and independent assessment | Analogy, assumptions of the ODE, fitted agreement on training data, or repeated runs on the same selected examples |
| Originality | Version-specific provenance and comparative research with relevant prior work | Mechanical verification, authorial recognition, or unfamiliar terminology |

A claim can be FORMALLY VERIFIED within stated mathematical assumptions
while empirical applicability and originality remain unestablished. An
empirical claim is not made true by kernel acceptance of its mathematical
premises. Conversely an empirical failure does not refute a theorem about
the stipulated equations.

Where a broad record contains a verified proper subclaim, record the subclaim
and its exact limits. If a separate status is needed, propose a new record
with a new ID and traceable source; do not silently narrow the original
to qualify it for promotion. Preserve negative results and earlier versions.
If a record is composite, examine conjunctions and dependencies explicitly.
One combined declaration is a useful unambiguous certificate, but separate
verified declarations can support the same claim if the composition and
hypothesis conversions are fully established. Do not call an uncompiled
new composition a kernel-checked declaration.

Before a status-changing PR, the reviewer must identify the precise
statement being promoted, every relevant declaration and hypothesis
conversion, the accepted version and build/audit evidence, and any remaining
limitation. The adversarial, architectural and interdisciplinary reviewers
examine that candidate; the maintainer alone accepts a change. A later
counterexample or discovery of a correspondence gap reopens the affected
status, not unrelated results. Promotion is not canonical incorporation
into an earlier published paper, a claim of novelty, or a license to apply
the app to real people.

## 2. Accepted evidence baseline

- [Integrated main Python CI, 51941283269](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/51941283269):
  all three shards and aggregate gate passed, 374 + 66 + 415 = 855
  discovered tests, two expected renderer integration skips, zero failures.
  Historical numerical agreement remains scoped to the reproduced sample
  ([Step 5.2 report](../experiments/step5-historical-rerun.md)).
- [Lean verification, 51892418026](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/51892418026)
  on `ea3d1889d698084d9cde25799c5fd2dbf51a70c6`: CORE_PASS,
  2,004 environment constants, 1,095 standalone authored theorem
  references and 1,037 annotation references passed. Five external theorem
  and annotation references remain EXTERNAL_NOT_RUN. Coverage of prose
  claims remains NOT_AUTOMATED. Lean 4.37.0 and the pinned Mathlib
  dependency are retained.
- The GitHub comparison from that audited revision to the accepted base
  shows no changes to Lean source, toolchain, Lake manifest, Lean
  verification workflow, formal mapping or axiom inventories. This
  transports the identified source evidence, not a fresh Lean compilation
  of the new merge. The renderer and axiom audit remain separate.

Specific proof evidence used below:

| Accepted construction | Source revision | Successful Lean run |
| --- | --- | --- |
| Step 4.1, moving-force paths | `401faea2c7671f895fe18ab03cf38ed96b764e15` | [50706500530](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/50706500530) |
| Step 4.2, external decay | `aea55f7dc8636350048997c97b49e669236f7687` | [50717184906](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/50717184906) |
| Step 4.3, boundary bound | `5bce2c0d15da6687bb39dd73bb9dec5f298e3897` | [50906805099](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/50906805099) |
| Step 4.4c, equal-coupling asymptotics | `de2b1bab701f3317bfecc450c90bfd2b6cd8b8b6` | [50974313330](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/50974313330) |

The Git blobs of Return.lean, PathExists.lean and Threshold.lean at
the relevant last proof revisions match their accepted-base blobs,
respectively `02b15f79c380013ecb785daea1c49dc2cc85b5ce`,
`2ff6b87d1409fa09152ff39502fca59bfb73b3be` and
`198d2778c5f6f191638dfe0d3ee8c058369ce5ea`. This is a provenance
check, not a renewed axiom audit. Use the pinned ledger source anchors
and the previously accepted [Step 4.5 correspondence record](STEP4_DECLARATION_CORRESPONDENCE.md).

## 3. Claim-by-claim disposition (recommendations only)

The order below separates a nearly complete record from stronger but
partial results. It does not assign a new canonical status.

| Record | What has earned recognition within the formal model | Missing for full-record promotion | Recommendation |
| --- | --- | --- | --- |
| [CLAIM-001](../claims/CLAIM-001.md) | Return.external_decay gives positive C at finite times; E tending to zero implies all three Asis limits; and the contrapositive. General continuous-force paths exist. | Fixed normalized density representative: support at finite times, limiting densities and the limiting verdict. State the function/measure conventions explicitly. | Keep full record proposed; review scalar subclaim for separate promotion or close density correspondence. |
| [CLAIM-002](../claims/CLAIM-002.md) | Rest points, spectral signs and weighted convergence/trap estimates are established under stated hypotheses. | Relative local exponential stability of Asis and upper Vanature for both positive-parameter branches; explicit strict-force and moving-force composition. A weight K=0 in Return.global_between by itself does not bound E. | Assemble and audit the four core assertions individually; do not promote the whole record yet. |
| [CLAIM-003](../claims/CLAIM-003.md) | Exact two-branch threshold algebra, branch-related results; a separate verified equal-coupling family with exact asymptotic limits. | The strict above/below trajectory and nonlinear stability assertions inherit CLAIM-002's obligations. Equality is not part of the strict-force record. | Review bounded algebraic and equality subclaims independently; don't promote the full threshold theorem on those alone. |
| [CLAIM-004](../claims/CLAIM-004.md) | PathExists.path_exists_moving, path_unique_on_moving and path_extends_moving; Return.walls_t for arbitrary paths with its full-derivative, whole-line-force premises. | Direct every-path half-line invariance with the intended endpoint class and explicit conversion; existence and uniqueness within the cube are not universal invariance. | Prioritize an exact standalone invariance corollary. Broader uniqueness and discontinuous forces are not implied. |
| [CLAIM-005](../claims/CLAIM-005.md) | Only the ODE-side dependencies, not empirical transfer. | Independent measurement, identifiability, calibration out of sample, separate tests for each of the five features; failed LLM slowing remains negative, sparse human near-threshold data inconclusive. | Keep proposed; no empirical promotion on current evidence. |
| [CLAIM-006](../claims/CLAIM-006.md) | Return.critical_boundary directly gives the specified finite-time positivity, exponential-over-linear upper bound and C tending to zero. Constant-force existence is separately verified in PathExists.path_exists. | Final check of path existence and proof-definition composition with the exact initial state, wording and equality computation; if required, a combined kernel declaration. | First full-record promotion candidate; see section 4. No wider equality or empirical claim. |

### Additional scoped candidates

The scalar implication in CLAIM-001 should not be stated with lambda
tending to zero as the premise; the premise is E tending to zero.
The separate force-decay boundary remains a distinct proof obligation.

For the equal-coupling example in CLAIM-003, let q(s)=1/(10+4s), s≥0.
At parameters (8,1,8,4,1), force 1, the non-return family starts at
(q(s)^2, 1/2+q(s), 1/2−q(s)). Threshold.equal_critical_paired_paths
provides paths for every s; Threshold.equal_critical_vanature proves the
complete non-return limit, and Threshold.equal_critical_asymptotics
proves t(E−1/2)→1, t(1/2−A)→1 and existence of K>0 with
t^16 C→K under its IsPath premise. The paired returning family and
relative instability are separate established assertions for the same
parameter set. These are promising candidates for their own reviewed
records, not universal critical laws. We recommend separate IDs if
promoted rather than changing CLAIM-003's published scope.

## 4. First promotion candidate: CLAIM-006

**Proposed promotion wording for independent review (not yet adopted):**

For the uncoupled exact scalar ODE with (alpha, beta, gamma, delta, eta)
= (1,1,3,4,1), constant force lambda=1 and initial point
(C,E,A)=(1/100,3/5,2/5), there exists an all-forward-time trajectory.
Every such trajectory with full derivatives at all t≥0 satisfies

$$
0 < C(t) \le \frac{e^{-t}}{100+40t},\qquad
\lim_{t\to\infty}C(t)=0.
$$

In particular, no such trajectory converges to (1,0,1). This is a
counterexample to unrestricted return for all positive-C starts at critical
force, not a counterexample to the published alpha>gamma equality result.

### Statement match and composition

1. In the specified parameters alpha<gamma. The second branch of
   CLAIM-003's critical-force formula yields delta/(4 beta)=4/(4*1)=1.
   This is an exact rational computation, not a float comparison.
2. The three initial coordinates are positive and at most 1. The signs
   required by PathExists.path_exists are satisfied: alpha,gamma,delta,eta
   are nonnegative and beta*lambda=1 is nonnegative. Its existential
   conclusion supplies C,E,A : real -> real, all three initial equalities,
   HasDerivAt component equations for every t≥0 and all six cube bounds.
3. Compare the three field definitions in
   [PathExists.lean at the accepted base](https://github.com/ConnoteFathom/The-Objectiva/blob/ee4ff689289588e7a3dd3f7c0e5a2e54b30b7f02/lean/PathExists.lean#L32-L34)
   and [Return.lean at the accepted base](https://github.com/ConnoteFathom/The-Objectiva/blob/ee4ff689289588e7a3dd3f7c0e5a2e54b30b7f02/lean/Return.lean#L40-L42).
   The bodies have the same arithmetic expressions and argument order.
   At the stated constants, the path's derivative premises specialize
   directly to those of Return.critical_boundary:
   exoC 1 3, exoE 1 4 1, exoA 1. There is no change of time, state,
   force interpretation or solution domain.
4. [Return.critical_boundary](https://github.com/ConnoteFathom/The-Objectiva/blob/ee4ff689289588e7a3dd3f7c0e5a2e54b30b7f02/lean/Return.lean#L3194-L3200)
   requires those three forward derivative equations and exactly those
   initial values; it does not assume cube membership. Its conclusion
   contains the positive upper bound for every t≥0, Tendsto C to 0 and
   the negation of Tendsto C to 1. The proof constructs cube bounds,
   the moving region, and the comparison for W=(10+4t)C.
5. Thus the existing existential path theorem and universal path bound
   cover existence and the universal property by this explicit
   composition. This is a statement-level check, not a freshly compiled
   Lean theorem combining the namespaces. If uniqueness is meant by
   "the exact solution," restrict it to the verified cube-valued
   solution class and compose the applicable uniqueness result; the
   proposed assertion above does not require uniqueness.

**Required review:** check that the two source definitions are
convertible, the initial equalities and derivatives match, and the
critical-force computation and full-derivative solution class match
the record. Decide whether a small combined declaration should be
required for the first formal promotion. Prefer that explicit
composition and a fresh pinned Lean/axiom verification if the reviewers
consider any residual correspondence uncertain. Preserve the
existing proof evidence; do not rewrite the governing equations.

**Explicit exclusions:** no exact asymptotic decay exponent, no
positive lower envelope uniform over infinite time, no complete
limiting E or A claimed for this example, no universal classification
of alpha<gamma or alpha=gamma, no empirical or originality inference,
no incorporation into a prior version of the paper.
The CLAIM-006 claim statement still says mechanical verification of the
stronger bound is outstanding; its formal status and revision history
record the successful Step 4.3 result. Correct that stale sentence in
the status decision without altering the historical revision record.
Canonical inclusion and formal verification must be considered separately.

## 5. Next Step 6 research lanes (proposed scope)

The formal-promotion lane should not delay documenting genuine empirical
and linguistic gaps, but neither lane silently authorizes new studies.

- **Hypothesis 1:** The Exonegalysis, Step 3, section IV, pp. 17–19.
  Establish a separate ledger record for knot, decay and recovery clauses.
  Preserve the experiments' seed-specific evidence, withdrawal versus
  contradiction versus rehearsal distinctions, degenerate parameter fits,
  and the conflicting observations. Use a separate status for each clause
  and measurement domain, not a global favorable verdict.
- **Linguistic reader:** explicitly separate the author's anchor
  conventions, language-to-record implementation, record arithmetic,
  and any claim about ordinary language. Claude:R1-04 remains open:
  "I used to be X" and "I am no longer X" do not yet share the same
  behavior on the core input path. Preserve the author-approved
  distinction, correct it through the canonical reader in a separate PR,
  test all caller paths, and version any reader-sensitive evidence.
  A Lean proof about an already supplied record is not a parser theorem.
- **Independent measurement:** address Claude:R7-03 by specifying a
  measurement floor before classifying a value as absent. Distinguish
  true model zero, rounded/underflowed zero, observed values below
  detection and missing observations. Design separate held-out tests
  for the five CLAIM-005 features; determine units, uncertainty,
  eligibility, sample sizes and failure rules before inspecting outcomes.
  Benchmark simple counts, linear trends and single-variable models
  before attributing extra predictive value to the three-coordinate model.
  Preserve the previously reported negative and inconclusive results.
- **Existing mathematical backlog:** Theorem 4 soundness and its
  numerical error-enclosure gap, ending/lasting-condition correspondence
  (Claude:R2-05), density support, boundary theorem assembly, and the
  separate general equality classification remain distinct from empirical
  evidence. Do not broaden Step 6 to change the model.
- **Future group investigations:** collective structure, relational
  inheritance, continuity of identity. Retain never-linked, continuously
  linked, and formerly linked counterfactual controls; constructive and
  destructive effects, shared uncertainty, and origin of memory remain
  independently examinable proposals. No group construction or
  empirical study is undertaken by this audit.

These lanes are a work plan, not independent results or additional
canonical claims.

## 6. Handoff and acceptance

Astra: try to defeat the exact proposed CLAIM-006 statement or its
composition and identify any quantifier/class mismatch. Claude:
check source correspondence across all six audit rows and the
placement of verified subclaims. Gemini: check empiricism, originality
and scope separation. Reconcile findings against the pinned candidate.
Only then seek the maintainer's separate approval for a status-changing
revision. A rejected promotion must remain recorded and its cause
identified. No approval is inferred from the existence of this audit.



## 7. Step 6.1 reconciliation and Step 6.2 candidate

PR #283 (audit, pinned `223931a629485bb4561f9d9563798f84a37fbc1d`)
and PR #284 (review records) were accepted. Claude R21-01 to R21-05,
Gemini's four-lane separation, and Astra:S6.1-01 are reconciled:
the maintainer authorizes submission of the CLAIM-006 promotion.
The combined theorem is to reside in the repository, not merely in
an examiner's scratch copy. The ledger's updated ID and review rules
require a kernel-checked composition and revalidation when evidence
becomes stale. No other claim is proposed for promotion here.

| Independent lane | Step 6.2 candidate disposition |
| --- | --- |
| Formal | FORMALLY VERIFIED within the exact stated assumptions, effective only after fresh candidate CI, independent examination and maintainer acceptance. |
| Empirical | Not applicable to this mathematical point result; applicability of the model to people, language and AI remains unestablished. |
| Canonical inclusion | Not decided; promotion is not an edit to the published paper or canonical definitions. |
| Originality | Unassessed; correctness of standard comparison/barrier techniques does not establish novelty. |

The declaration `Threshold.critical_boundary_claim006` uses
`Threshold.path_of` (which directly composes with `PathExists.path_exists`)
to produce an existential witness. It then invokes
`Return.critical_boundary` on every full-derivative `Threshold.IsPath`
with the exact specified values, and projects the first coordinate
of a hypothetical product limit at Asis to contradict the known
non-return conclusion. The statement includes the critical-force
calculation and coupling inequality. The Python mirror checks the
represented force and sampled finite-time upper bound; this is not a
proof of the limit or an error enclosure. The independent declaration
reported by Astra compiled, but the repository candidate must pass
its own fresh kernel and axiom audit. Mathlib cache trust and
EXTERNAL_NOT_RUN for RHLink remain as previously documented.


## 8. Step 6.2 final acceptance (2026-12-26 ET)

Connor M. Craven accepted the scoped promotion after the final reviewed
revision `62b195b2705fdd55ff13266393051c21b53826bf` passed every required
workflow and all three independent reviewer conditions. Review records
[PR #286](https://github.com/ConnoteFathom/The-Objectiva/pull/286) merged as
`9bfad38d00563664c40b5b7fbbbfe5abc7ae541c`; the construction
[PR #285](https://github.com/ConnoteFathom/The-Objectiva/pull/285) merged as
`056cadd60bd7b64d95f52ef3e7e78ccb2bb57505`.

- Original submission `cf397878`: failed compilation at the product-limit
  projection (Astra:S6.2-01 / Claude:R22-00).
- First correction `be5d8be`: compiled, but failed environment reconciliation
  because unfolding Cube generated an additional equation theorem
  (Claude:R22-05).
- Second correction `62b195b`: constructor-based witness; exact environment
  reconciliation restored with the pinned exception inventory unchanged.

Fresh candidate verification:
[Lean CORE_PASS](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/51996608229),
[Python PASS](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/51996608251),
and [rendered links PASS](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/51996608244).
The GitHub-reported artifact digest is
`sha256:0d778374a611769777b3c70a3818fcbe77c8a1a53545f62d15ac10d47d50c545`.
The reviewers reported 2,005 constants, 1,096 standalone authored theorems
and 1,038 standalone annotation references audited; five external theorem
and annotation references remain EXTERNAL_NOT_RUN. The combined theorem
uses only propext, Classical.choice, and Quot.sound, independently confirmed
by Astra. The verified declaration checks the exact arithmetic
δ/(4β)=1 for α=1<γ=3, not a general critical-force function.

CLAIM-006 is FORMALLY VERIFIED within its exact mathematical assumptions.
Empirical applicability remains unestablished (not applicable to the
point theorem itself); canonical inclusion remains undecided, and
originality remains unassessed. No other claim status, equations, proofs,
or numerical algorithms changed. The accepted ledger and provenance remain
subject to the Step 6 revalidation rule.
