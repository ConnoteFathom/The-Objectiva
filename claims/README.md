# Claims

A ledger of statements from the published Objectiva papers, and of separately
identified proposals, under the [participant protocol](../docs/OBJECTIVA_REVIEW_PROTOCOL.txt)
and [review rules](../reviews/README.md).

## First set

| ID | Source in The Exonegalysis | Question |
| --- | --- | --- |
| [CLAIM-001](CLAIM-001.md) | Step 2, Theorem 2 | Non-erasure and resolution under external decay (FORMALLY VERIFIED within stated assumptions) |
| [CLAIM-002](CLAIM-002.md) | Step 3, Theorem 3 | Stability, convergence and end states (FORMALLY VERIFIED within stated assumptions) |
| [CLAIM-003](CLAIM-003.md) | Step 3, Theorem 3 and upper Vanature-root analysis | Critical force (FORMALLY VERIFIED within stated assumptions) |
| [CLAIM-004](CLAIM-004.md) | Step 3, I, Proposition 1 | Invariance of the unit cube (FORMALLY VERIFIED within stated assumptions) |

## Separate records introduced for reconciliation

| ID | Source | Question |
| --- | --- | --- |
| [CLAIM-005](CLAIM-005.md) | Step 3, IV, Hypothesis 2 | Empirical phase-transition prediction (separate from the ODE theorem) |
| [CLAIM-006](CLAIM-006.md) | astra:R1-05, astra:S1-02 | Critical-force boundary non-return for one α<γ parameter set (FORMALLY VERIFIED within stated assumptions) |

CLAIM-005 remains PROPOSED. CLAIM-006 was originally PROPOSED and became the first FORMALLY VERIFIED ledger claim upon the maintainer's acceptance of Step 6.2 on 2026-12-26 ET. CLAIM-004 became the second FORMALLY VERIFIED ledger claim upon the maintainer's acceptance and merger of PRs #289 and #288. CLAIM-001 and CLAIM-002 are the third and fourth formally verified claims; CLAIM-002 was accepted by the author and merged in PR #296 after review records PR #297 (2026-12-26 ET). CLAIM-003 became the fifth formally verified claim after PR #301 and PR #300 were merged with the maintainer’s acceptance (2026-12-27 ET). Ledger promotion does not authorize empirical experiments or adoption of new theorems into the paper.

CLAIM-001 received maintainer acceptance as the third formal promotion on 2026-12-26 ET (Step 6.4). The leaf-module migration and knot example passed fresh verification and independent review (PRs #293 and #292).

## Step 6.1 promotion examination

The [claim-promotion audit](../docs/STEP6_CLAIM_PROMOTION.md) reviews all
six records against accepted mathematical and implementation evidence,
proposes CLAIM-006 as the first formal-promotion candidate, and records
separate linguistic and empirical research lanes. Step 6.1 itself did
not change any claim status. The Step 6.2 status-changing proposal passed fresh CI and independent review of the combined declaration at `62b195b2705fdd55ff13266393051c21b53826bf` and was accepted by the maintainer through PR #285. Review records were merged through PR #286. No other claim status changed.

## Step 6.8 — Consolidation and handoff

[Step 6 closure and originality handoff](../docs/STEP6_CLOSURE_AND_ORIGINALITY_HANDOFF.md)
records the five formally verified mathematical claims within their
stated assumptions and the negative final synthetic feasibility screen
for CLAIM-005 (Step 6.7x, PR #366; reviews PR #367).
The examined route ends with inadequate discrimination, preserving both
previous NO_GO records, R36-07 OPEN, and attempt 003 LOCKED.
CLAIM-005 remains PROPOSED; real-system validity remains unestablished.
No Step 6.7y, variance pilot or new execution is authorized. This
closure is not evidence for or against the verified theorems, nor a
universal empirical impossibility result. The proposed Step 7 provenance
and prior-art examination is separate from formal verification and
requires its own review; no originality conclusion has been reached.

## Step 7.1 — Public-source provenance inventory

[Public-source edition and provenance register](../docs/STEP7_PUBLIC_PROVENANCE.md)
records the earliest located public repository implementation, reader and
Lean additions; authenticates the exact three December PDF blobs across
their addition, merger and the pinned ledger source; and distinguishes
the repository's archive citation history from independently retrieved
archive contents. In review 65, Claude retrieved a server-dated, earlier
24-page Exonegalysis in Zenodo version record 25364336 (different from
the pinned 25-page repository PDF), and compared v1.0/v1.1 code archive
file trees. The original public pre-Lean manuscript remains unassessed;
v1.2 archive payload and write-up correspondence remain unverified. No private
source metadata is included. This bounded inventory changes no
first-version field, originality conclusion, claim status or empirical
authorization.

## Step 7.2 — Claim-part version crosswalk

[Public-source claim-part crosswalk](../docs/STEP7_CLAIM_PART_CROSSWALK.md)
maps all six records to exact early code and terminology, paper statements
and proof methods, historical Lean declarations, and later accepted composite
proofs and supplements. The 25- and 34-page repository PDFs have separate
page references. [Claude review 66](../reviews/2027-01-02-claude-review-66.md)
reports matching extracted text on physical pp. 1–20 of the earlier
24-page Zenodo edition and pinned 25-page edition, covering all cited
claim parts; the deposit is the earliest located server-dated public
disclosure of those paper statements. This comparison is attributed to
Claude, not an independent Sol/Astra archive retrieval. The two earlier
conditional proof milestones and the later non-strict finite-time
deadline correction are recorded. Repository server events
do not establish historical unrestricted public visibility. The crosswalk
preserves original-first-version uncertainty, separate empirical and
formal statuses, and originality UNASSESSED. No external prior-art
classification or new experiment follows from this documentation.

## Source provenance and review snapshots

- Paper source snapshot: `0435397d9a070a09b74ababc80eb0126ba65e53d`. [Untypeset December 2026 revised paper](https://github.com/ConnoteFathom/The-Objectiva/blob/0435397d9a070a09b74ababc80eb0126ba65e53d/docs/files/the-exonegalysis.pdf), Git blob `327ead407623296f28d448b8ceac5f4084cfc884`. Cross-checked with [typeset copy](https://github.com/ConnoteFathom/The-Objectiva/blob/0435397d9a070a09b74ababc80eb0126ba65e53d/docs/files/the-exonegalysis-typeset.pdf), Git blob `9a1d019a8bbaefc45fdb1227915fb49760a69501`. Page numbers in the records use the untypeset PDF.
- "Untypeset" identifies a file, not its publication chronology. The cited revision reports later Lean work (claude:R2-01). The initial pre-Lean edition has not been located and compared; first-version presence is **unassessed** for the paper claims. Do not infer that a result predates Lean from this revision's text.
- Published archive link: [DOI 10.5281/zenodo.25364336](https://doi.org/10.5281/zenodo.25364336) (as cited by the repository). Sol could not retrieve the archive during the initial ledger examination. [Claude review 65 R65-06](../reviews/2027-01-01-claude-review-65.md#r65-06-zenodo-records-retrieved-access-date-2027-01-01) subsequently retrieved version record 25364336 (concept 25364335; server-created 2026-12-18 01:07:53 UTC) and reported a 24-page Exonegalysis that differs from the pinned 25-page December revision. It already mentions Lean; it is not an authenticated pre-Lean manuscript. The Git commit and blob above still identify the actual text used, not the earlier deposit. See the public provenance register for the two editions and their evidence conditions. Step 7.2 must identify edition-specific page references; no first-version field or paper source pin changes here.
- Initial ledger and Round 1 examination: `6e175f051b49924589be4d1ca34323abc86251bb`. Astra reports that the paper, all 54 top-level Lean files and `dynamics.py` matched the source snapshot byte for byte. References to Lean and Python below use the source snapshot; Round 1 evidence uses the reviewed snapshot.
- Reconciliation source: `1141c291574d16c4ce4bdbea82fa17e3890168cc` (after PRs 241, 242 and 243); see [Claude](../reviews/2026-12-20-claude-review-2.md), [Gemini](../reviews/2026-12-19-gemini-review-1.md), and [Astra](../reviews/2026-12-19-astra-review-1.md). The reconciliations are exposed rather than blind.

### Reported formal audit (Round 1)

In Astra's [formal audit](../reviews/2026-12-19-astra-review-1.md#reproducing-the-formal-audit), 12 modules were independently rebuilt using Lean 4.37.0 (commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`) and Mathlib v4.37.0 with its release manifest; 30 queried declarations reported only `propext`, `Classical.choice` and `Quot.sound`. The exact module list, commands and axiom queries are in that review. The 42 other modules were not rebuilt in that audit. Astra also reports 713/713 Python tests passed; Sol reproduced the two numerical discrepancies and the 3,000 sampled boundary signs on matching source. These are evidence at the stated versions and scopes, not a repository-pinned build or proof that every claim is completely formalized. This documentation revision does not rerun Lean or extend the proofs.

## Step 1 review addendum

Step 1 (PR 244) was examined at `68119c2ec9aa02dd5a92b164ae365e1ee60c1252` and merged as
`842b2482c845f59f99bd963f3473625aec579ac4`. [Claude review 3](../reviews/2026-12-20-claude-review-3.md)
and [Gemini review 2](../reviews/2026-12-19-gemini-review-2.md) entered through PR 245; Gemini's reconciliation
through PR 246. Astra's Step 1 review (S1-01 and S1-02) and reconciliation were
relayed by the maintainer on 2026-12-19 ET. No separate committed Step 1
Astra review file is cited. Addendum base: `72b41771914fd7fd94aed194451b42a69386dfe9`.

The six refinements are recorded in the affected claims. The stale Lean
comments in claude:R3-03 remain separate proposed documentation work.
For separately authorized Step 2 distinguish declaration resolution,
compilation, recorded axiom dependencies, and mathematical coverage of the
intended claim. Automate the first three where practical, including Claude's
declaration-link/namespace check; the fourth requires continued mathematical
examination. This addendum introduces no infrastructure or empirical research.

## ID and review rules

- Use one file per claim, `CLAIM-001.md`, `CLAIM-002.md`, and so on.
  Never recycle IDs. Keep the old record and link any replacement or split.
  A numbered result with several parts may list those parts under the same
  ID until separate records are needed.
- State the scope and assumptions. Label a quotation, paraphrase, inference,
  or new proposal accordingly. Pin the source, code and proof version.
- Reviewers record their findings in their own file under `reviews/` and
  cite claim IDs. The ledger can reference those records after initial
  reviews have been recorded. Follow the review rules for blind handoffs.
- Record the claim author's exposure separately from each reviewer's review condition.
  Preserve the original author/date and append dated exposure for revisions.
  Reviewers own their individual review files; the author of record or maintainer
  maintains the ledger's review links. Cite reviewer-qualified IDs, or the exact
  heading if a reviewer did not assign record IDs. An EXPOSED review can still
  offer independent reasoning. Do not import prior verdicts into a blind handoff.
- Only the maintainer changes a claim's status or approves changes to
  canonical definitions. Initial ledger entries are PROPOSED records of
  claims, including when the paper already presents a proof.
- Track formal verification, implementation checks, empirical evidence and
  originality separately. A proof in print, a reported Lean build, a fresh
  Lean build and a Python test each provide a different kind of evidence.
  When recording a build, record the commit, Lean/Mathlib versions, commands,
  result and axiom dependencies, where available.
- Status vocabulary: PROPOSED, UNDER REVIEW, FORMALLY VERIFIED (within
  stated assumptions), EMPIRICALLY SUPPORTED (within stated scope),
  INCONCLUSIVE, REVISED, REJECTED. Use unestablished or not applicable
  to identify a missing or irrelevant evidential dimension. Retain
  negative and inconclusive findings.
- A composite claim proposed for formal promotion must have a compiled
  combined declaration with the required quantifiers and hypothesis
  conversions, explicitly inventoried and axiom-audited on the proposed
  revision. Independent review checks the prose against its statement.
- Verification evidence is revision- and dependency-specific. A change
  to a promoted declaration, transitive proof dependencies, toolchain,
  dependency manifest, axiom policy or verification infrastructure
  requires re-examination of the affected evidence; mark the affected
  verification as pending revalidation if it is stale. Restore the
  status only after successful fresh checks and scope review. Unchanged
  blobs and toolchain can carry identified source evidence forward, but
  are not fresh compilation. Preserve the previous acceptance record
  and the reason for reopening; unrelated claims are not automatically
  demoted.
- For cross-domain claims, identify the level supported by evidence:
  resemblance (observed similarity), formal (specified relation-preserving
  mapping), explanatory (additional explanatory value), or predictive
  (independently testable consequences). Each requires its own evidence.
  Record unestablished or not applicable if appropriate. A philosophical
  claim need not make a prediction.
- Ledger inclusion alone neither adopts a new canonical claim nor validates
  it. A sound review process must remain usable regardless of the outcome of
  examination of the framework or the proposed Conjunctive Truce.

## Field template

Copy this template to a new claim file. Replace every placeholder with
specific information or an explicit statement of what is unestablished.

```markdown
# CLAIM-NNN — Short title

- Claim ID:
- Source/version (paper section, page, specific edition, DOI if verified, commit, blob and relevant links):
- In the first version: yes | no | changed | unassessed | not applicable (evidence or reason):
- Claim type:
- Status: PROPOSED
- Author of record / date:
- Reviews (reviewer-qualified record IDs or exact headings, links, date and reviewed commit):
- Author's exposure: BLIND | EXPOSED (prior refs: ...; dated revision notes as needed)
- Formal verification status:
- Empirical status:
- Originality:
- Canonical inclusion / maintainer decision:
- Correspondence level: resemblance | formal | explanatory | predictive | unestablished | not applicable

## Claim statement
State the claim and whether it is quoted, paraphrased or proposed.

## Definitions and assumptions
List the domain, parameters, exclusions and dependencies on other claims.

## Evidence
Paper argument, implementation and reproducible tests, or relevant empirical results.
Separate reported checks from newly executed evidence.

## Formal mapping
| Claim part | Lean declaration (actual fully qualified name and source link) | Hypotheses relative to claim | What is established / what is not covered |
| --- | --- | --- | --- |
| ... | ... | same / stronger / weaker / different / no declaration | ... |

Record hypotheses and conclusions separately. "Same" applies to the
specified part only; "different" denotes an auxiliary result or non-comparable
premises. If no declaration covers a part, retain the gap. Use the actual
namespace, not the module filename as a fabricated namespace; root declarations
can be referenced with the `_root_.` qualifier. A declaration's name,
a successful build, and an axiom audit do not establish full claim equivalence.
For empirical claims, list mathematical dependencies as context and state that
no Lean proof verifies the real-world hypothesis.

## Correspondence evidence
For cross-domain claims, identify the domains, mapping and evidence for the
level reached. Otherwise state not applicable.

## Competing frameworks / prior art
Record relevant alternatives or standard results and what comparison remains.

## Objections / conditions of correction
Record counterexamples, limitations and criteria that would defeat the claim.
Refer to reviewer-qualified record IDs after the initial reviews are recorded.

## Outstanding work
List unresolved questions and independent checks needed.

## Revision history
Date, change and maintainer decision.
```

CLAIM-001 through CLAIM-004 concern the uncoupled scalar model; the proposed
CLAIM-006 also concerns that model. CLAIM-005 keeps the empirical hypothesis
separate. None establishes that the language reader measures real people.

## Revision history

2026-12-19 — Step 1 documentation proposal after Round 1; provenance,
formal mapping, ownership and review traceability, separate hypothesis and
boundary records. Canonical claim statuses unchanged; maintainer merge pending.

2026-12-19 — Step 1 merged in PR 244. Maintainer-approved addendum proposed
six reconciliation refinements; canonical statuses unchanged, merge pending.
