# Step 4.5 — Declaration correspondence and expanded verification

Builder: Sol. Review condition: EXPOSED. Base:
`43b460ec4e22897c51a28826da3ced761c475083` (accepted Step 4.4c).

This revision implements the separately proposed expanded axiom audit and
mechanical annotation resolution (Claude:R4-01 item 2, R4-04), plus the two
reported hidden-link cases (Astra:S2-04). It records prior accepted proof
evidence in the ledger without changing any theorem, equation, test
interpretation, canonical claim status, or empirical status. The stronger
audit is a candidate until actual Lean CI and independent examination pass.

## Claim-level correspondence checkpoint

The following is a builder's statement-level review of the currently
mapped claims, not an automated entailment judgment or a new theorem.
References here are to the exact declarations in the ledger's formal
mapping. The reviewed inventory is unchanged.

| Claim | What the mapped statements cover | What remains |
| --- | --- | --- |
| CLAIM-001 | `Return.external_decay` quantifies over component functions on the half-line, with full derivatives from zero, continuous force there, nonnegative βλ, α,η>0, γ≥0 and a positive-C cube start. It gives finite-time positivity, E→0 implying all three Asis coordinate limits, and the contrapositive. | The fixed-density representative/support and explicit path-existence composition; λ→0 is not the premise. The positive-force boundary example is analytical, and a separate λ≡0 mechanical witness remains proposed. |
| CLAIM-002 | `Asis`, `Transition`, `Settle`, `Return` and `Threshold` establish equilibrium, spectral, weighted return and trap results under their own hypotheses. | Assemble relative local exponential stability for both branches and connect weighted estimates to all required coordinate limits. In particular a zero weight cannot be read as an E estimate, and a spectral fact alone is not nonlinear stability. The moving-force half-line extension/composition and Astra:R1-07 numerical sign issue remain separate. |
| CLAIM-003 | The strict-force threshold has algebraic, spectral and trajectory ingredients. At equality `Threshold.equal_critical_paired_paths` provides two families at fixed constants; `equal_critical_vanature` and `equal_critical_unstable` establish scoped non-return and instability. `equal_critical_asymptotics` assumes an IsPath at (8,1,8,4,1), λ=1 and shifted starts (s≥0), and concludes the two normalized first-order limits and existence of a strictly positive finite K for t^16 C. | Full two-branch strict theorem assembly with CLAIM-002. Equality results are outside the original strict inequalities; no general α=γ normal form or basin classification. No universal sixteenth-power law. |
| CLAIM-004 | `PathExists.path_exists_moving` constructs a cube-valued path from each cube start for continuous half-line force with nonnegative product and nonnegative listed parameters. `path_unique_on_moving` assumes both paths remain in the cube and have right derivatives on the finite window; `path_extends_moving` extends a finite cube path (T≥0). `Return.walls_t` bounds arbitrary paths satisfying its full-derivative and whole-line force assumptions; the force extension is used in `Return.external_decay` under that theorem's positive-C assumptions. | A standalone universal invariance/uniqueness statement with exactly the paper's quantifiers and endpoint conditions (Astra:S4.1-01), composition with moving-force soundness and verdicts (Claude:R11-02), and possible larger solution classes (R11-03). No measurable/discontinuous force claim. |
| CLAIM-005 | The threshold and asymptotic results are facts about the specified ODE, not the observed world. No declaration in this record verifies the empirical hypothesis. | Independent observables, measurement floor, competing baselines, preregistered fit and prediction tests, and the historical rerun. The negative empirical runs remain negative evidence; no empirical status upgrade. |
| CLAIM-006 | `Return.critical_boundary` quantifies over full forward paths with exact start (1/100,3/5,2/5) and fixed equations corresponding to (1,1,3,4,1), λ=1. It proves positivity, C≤exp(−t)/(100+40t), C→0 and not C→1; cube bounds are derived in the proof. | Existence is supplied separately by `PathExists.path_exists` (composition corollary R13-03). No exact asymptotic equivalent, universal critical-force classification or contradiction of the α>γ equality result. |

The ledger still deliberately labels claim coverage `NOT_AUTOMATED`.
This checkpoint preserves the outstanding mathematical correspondence
obligations rather than replacing them with a count of successful audits.

## Review and acceptance

- Astra: attempt omissions, wrong ownership, private theorem omission,
  illicit unused axioms, duplicate/invalid annotations, hidden links and
  false positives. Check actual module-wise output and clean-checkout CI.
- Claude: inspect the source-to-environment mapping, completeness checks,
  report compatibility, and exact hypotheses versus the claim statements.
- Gemini: inspect whether audit counts and numerical mirrors are presented
  as stronger proof coverage or empirical validation than warranted.
- Require fresh CORE_PASS, successful Python checks and independent review
  for the submitted revision, followed by the maintainer's merge decision.

The environment audit intentionally retains the original ledger queries
and compares their axiom lists to the environment results. It excludes
the separately documented RHLink workspace and does not replay Mathlib's
binary cache build. For current scope and commands see
[LEAN_VERIFICATION](LEAN_VERIFICATION.md).

Outstanding work is not implicitly authorized by this PR: near-threshold
numerical stability correction (Astra:R1-07), complete historical rerun,
direct-restoration redesign, rounding-margin investigation, reporting
refinements, exact mathematical composition and general classification,
linguistic reader claims and empirical work. No change to equations or
app behavior is proposed here.


## Corrective amendment after independent review

The initial submission at `55c5c7a3863b75e3f8544f8786743754f7f4d3a0`
passed Lean and Python CI. The reported kernel scope is 2,004 constants,
1,095 explicitly authored standalone theorems, and 1,037 standalone
annotation references (five more external). These are audit and reference
counts, not proven prose-claim counts.

| Finding | Amendment | Acceptance evidence required |
| --- | --- | --- |
| Astra:S4.5-01 | Recognize explicit public theorem/lemma and conservatively reject unsupported literal theorem/lemma tokens; keep private/source and ENVIRONMENT_ONLY kernel records distinct. The legacy coverage check also recognizes public declarations. | Missing-annotation and unsupported-form regression tests; actual pinned-Lean compiled extra-public-theorem negative and positive controls. |
| Astra:S4.5-02 | Reject duplicate annotated class definitions and reconcile the AST against fresh-process actual unittest discovery and named-suite loading, including runtime registry, class binding, source line and skip markers. The legacy coverage check separately tracks registered function identity. | Shadowed class, overwritten method, skipped method and custom load_tests tests. A positive discovery report is not an execution report. |
| Astra:S4.5-03 / Claude:R17-02 | Mask comments and fenced/indented code blocks; reject inline-code-enclosed links, images, raw HTML and unsupported containers; require dedicated reference cells/lists while retaining plain navigable code-label links. | Mutation tests with each previously reproduced non-navigable reference, ordinary-link positive control and unchanged 73-link inventory. |

The conservative source locator and Markdown subset are not general Lean
and GFM parsers. In particular, the environment-only records are a separate
audit category, not evidence of an authored theorem's corresponding mirror.
No Lean source, claim status, model rule, or numerical assertion changes.
Independent review and fresh CI on the amended revision remain required.

## Second corrective amendment

At `649539c5fab6491e04a417e93599c3bae36ca417`, the previous amendment
received CORE_PASS. The downloaded verification artifact (run 51089472559,
artifact 17563646289) matches recorded SHA-256
`239e2b8407e0a735e6028dd900b6a6354baf649d8079c8bd5128c79929bd5ad9`.
Its tested merge is `178ae7635d2e36871a8a7b1d1e34cf4159e65250`.
Astra independently identified two further failure cases.

| Finding | Correction | Acceptance evidence required |
| --- | --- | --- |
| Astra:S4.5-04 | Mask character literals without swallowing intervening declarations; retain identifier primes. Recognize inline comment whitespace in the separate lightweight public-theorem gate. Pin the exact environment-only theorem names per module from the prior audit; reject additions and removals. | Exact betweenQuotes negative and positive controls compiled in fresh CI; missing source-record control against actual compiled output; inspect the proposed 503-name exception inventory and repeat full audit. |
| Astra:S4.5-05 | Require complete rectangular formal-mapping tables with matching delimiter and body widths, explicit boundaries and dedicated reference cells. Remove a blank line that split CLAIM-003's table. | Overflow, short/malformed row, header and delimiter regressions; all 73 ordinary links remain present. |

The inventory is a proposed review baseline derived from actual prior kernel
output, not an assertion that each of its 503 names is compiler-generated.
It includes generated equation/proof helpers and structure projections.
Any difference needs explicit review. Axiom checking is unchanged, and
the check does not replace human inspection of mathematical correspondence.
The only ledger edit is table formatting; no Lean source, model equation,
empirical status or canonical claim status changed. Step 5 is not authorized.

## Third corrective amendment

The candidate at `affaee2bfcf1fa2127e07dd08f1d1e7234082478` passed both
GitHub workflows (Lean run 51162700527 and Python run 51162700462).
The independent examinations resolved the character-literal reproduction,
the original table-overflow reproduction, and the environment-only
inventory objections. Claude and Astra inspected the 503-name baseline:
500 names were identified as compiler/deriving helpers by their patterns,
and `NoFractal.Shape.mem`, `NoFractal.Shape.mono` and
`NoFractal.Shape.anti` are proposition-structure field projections, not
separately authored theorem declarations. This is a reviewed correspondence
baseline, not a proof of the generation history of every exception. Future
differences remain subject to explicit review (Claude:R17-05/R17-06).

Astra:S4.5-06 reproduces a different source/rendering discrepancy:
inserting `<!-- x | y | z | -->` into a table cell can hide excess pipes
from the masked source-width check, although GFM treats them as delimiters.
The supported formal-mapping section, including its heading, is now
comment-free; intersections with raw HTML comment spans cause verification
failure before table validation. This intentionally excludes even harmless
comments inside a mapping rather than guessing their rendering effects.
Comments elsewhere remain permitted. Regression tests include the exact
inline-comment pattern, multiline comments, header/delimiter comments,
standalone comments within a mapping, and normal comment-free mappings.
The 73-link inventory and Lean/annotation audit remain unchanged.

Fresh CI and renewed independent review are required for this amendment.
No Lean source, equations, claims, statuses or inventory names have been
changed. Step 5 remains unauthorized.

## Fourth corrective amendment

Both workflows passed on `516172858b969e31c81061332248111148c98f89`
(Lean 51171180942; Python 51171180788). Astra resolved S4.5-06 and
reproduced S4.5-07: four-space and blockquote-prefixed apparent fence
closers could mask the opener while exposing a formal mapping that GFM
actually displays as code. A raw closing fence must use the same character
and at least the opening length, with at most three leading spaces and
only trailing spaces/tabs. It cannot acquire closing status through
comment masking. Supported openers are intentionally limited to
column zero; ambiguous indented/container openers or comment/fence
interactions fail closed. These restrictions are not a general GFM parser.

Regression controls cover the exact four-space and quote cases, tabs,
list prefixes, mismatched/short fences, trailing text/comments, and
valid zero-to-three-space and longer closing fences for both fence
characters. The original claim files, 73-link inventory, 503-name
exception inventory, Lean sources, and canonical and empirical statuses
are unchanged. Fresh CI and independent examination remain required.

A separate independently rendered GFM visibility check is proposed, not
introduced by this amendment. It would reconcile heading, labels,
destinations/anchors and multiplicity against the reviewed inventory
using a pinned external renderer. Step 5 remains unauthorized.
