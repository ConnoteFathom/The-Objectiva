# Claims

A ledger of statements from the published Objectiva papers, and of separately
identified proposals, under the [participant protocol](../docs/OBJECTIVA_REVIEW_PROTOCOL.txt)
and [review rules](../reviews/README.md).

## First set

| ID | Source in The Exonegalysis | Question |
| --- | --- | --- |
| [CLAIM-001](CLAIM-001.md) | Step 2, Theorem 2 | Non-erasure and resolution under external decay |
| [CLAIM-002](CLAIM-002.md) | Step 3, Theorem 3 | Stability, convergence and end states |
| [CLAIM-003](CLAIM-003.md) | Step 3, IV, Hypothesis 2 (within the model) | Critical force |
| [CLAIM-004](CLAIM-004.md) | Step 3, I, Proposition 1 | Invariance of the unit cube |

Source snapshot: `0435397d9a070a09b74ababc80eb0126ba65e53d`.
The numbered results were extracted from the [original paper at that commit](https://github.com/ConnoteFathom/The-Objectiva/blob/0435397d9a070a09b74ababc80eb0126ba65e53d/docs/files/the-exonegalysis.pdf),
cross-checked with its typeset copy. The published papers are archived at
[DOI 10.5281/zenodo.25364336](https://doi.org/10.5281/zenodo.25364336).
References to Lean and Python are to the same commit unless stated otherwise.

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
- Record reviewer exposure honestly. An EXPOSED review can still offer
  independent reasoning. State prior references without importing other
  reviewers' conclusions into a neutral handoff.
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
- Source/version (paper section, page, DOI, commit and relevant links):
- Claim type:
- Status: PROPOSED
- Author of record / date:
- Reviewer(s) / date:
- Review condition: BLIND | EXPOSED (prior refs: ...)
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
Paper argument, specific Lean declarations and their precise scope,
implementation and reproducible tests, or relevant empirical results.
Separate reported checks from newly executed evidence.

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

The entries in this first set concern the uncoupled scalar model. They do
not establish that the language reader measures real people.
