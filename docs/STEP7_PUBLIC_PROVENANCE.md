# Step 7.1 — Public-source edition and provenance register

Prepared 2027-01-01 ET by Sol under the maintainer's authorization and
the [accepted Step 7 methodology](STEP6_CLOSURE_AND_ORIGINALITY_HANDOFF.md#71--earliest-edition-authentication).
This is the first public-source inventory, not the Step 7.2 claim-part
crosswalk or a novelty determination. PRs #370, #371 and #372 have
merged; their Checks workflows passed. R36-07 remains OPEN, CLAIM-005
PROPOSED, attempt 003 LOCKED. The five formal claim dispositions are
unchanged.

## 1. Source policy and date meanings

The maintainer directed the use of openly available source information.
This register cites only public repository artifacts and verified public
repository metadata. Other documents and private revision histories are
excluded from the public evidence set; the register does not disclose
private file links, identifiers, text, dates, hashes, or identities.
No sharing or permission settings were changed. No inference is based
on private material, an unretrieved source, or model recollection.

All exact timestamps below are UTC. Commit timestamps are recorded Git
metadata; PR merger timestamps are GitHub-reported events. The
retrieved commit and blob identify content at a version, and the merge
event establishes a repository milestone. Neither alone establishes
the date of the original conception, initial writing, first public
posting, archive publication, or independent discovery. PDF metadata is
a statement embedded in the file, not an independently authenticated
date of authorship. A current source with an early file date cannot
prove that its current content was present at that date. A DOI string
in repository documentation does not establish the archive's actual
version, publication time or contents without retrieval.

Access date for every retrieved GitHub source and public web lookup:
2027-01-01. Search coverage is bounded to sources and queries below;
"earliest located" refers only to this accessible evidence set.

## 2. Repository chronology

The GitHub connector retrieved the following commit records and
artifact contents. The table separates the commit's recorded timestamp
from the PR merger where located. Commit search was ordered by
committer date; the connector's normalized timestamp for each listed
commit was checked against its retrieved commit record.

| Evidence | Git commit (UTC timestamp) | Public integration / scope |
| --- | --- | --- |
| PUB-GIT-01 — Initial repository README | [29df3c0](https://github.com/ConnoteFathom/The-Objectiva/commit/29df3c0ca83acaa1b05984d366229902e43641e8), 2026-10-24 16:54:17 | README identifies the project as a text-to-state generator; no equations or proofs in this README. |
| PUB-GIT-02 — First located core implementation | [9d63f2e](https://github.com/ConnoteFathom/The-Objectiva/commit/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa), 2026-10-24 16:57:09 | [PR #1](https://github.com/ConnoteFathom/The-Objectiva/pull/1), merged 2026-10-24 17:13:45; merge 459a81cd750f204aa672a5717f34ce2848ba430b. Initial Python logic, dynamics, certified-algorithm implementation, README and tests. |
| PUB-GIT-03 — Early Lexomorphia reader | [260aad2](https://github.com/ConnoteFathom/The-Objectiva/commit/260aad2bca3e299c1745e5e04d3b4c4d0ff2a3c3), 2026-10-24 16:59:19 | [PR #2](https://github.com/ConnoteFathom/The-Objectiva/pull/2), merged 2026-10-24 17:22:25; merge a7ca416969421b998d807085f96274567b88d79f. Lexicon and clause-to-state bridge. |
| PUB-GIT-04 — First located Lean proof addition | [e7a9469](https://github.com/ConnoteFathom/The-Objectiva/commit/e7a946959225a77bee24f83ffa40dd967a99b0b4), 2026-11-27 15:33:24 | [PR #99](https://github.com/ConnoteFathom/The-Objectiva/pull/99), merged 2026-11-27 15:34:41; merge e81d281dba913cca7bdca1dbf9916a868174cdc2. Knot and Asis proof files. |
| PUB-GIT-05 — Repository's first located citation changes | [b248227](https://github.com/ConnoteFathom/The-Objectiva/commit/b248227eba7c876f971b9fee151d754145d2c421), 2026-12-18 00:52:14 | DOI citation added; see section 5 for the corrected citation history. |
| PUB-GIT-06 — First located repository addition of all three paper PDFs and public-page copies | [54a86b6](https://github.com/ConnoteFathom/The-Objectiva/commit/54a86b611331c58f779ae448ed85cfcd71f95e04), 2026-12-19 04:36:42 | [PR #235](https://github.com/ConnoteFathom/The-Objectiva/pull/235), merged 2026-12-19 04:39:54; merge acf0a36b76adbb926294cf4b9e2114023f2eb738. |
| PUB-GIT-07 — Ledger paper source | [0435397](https://github.com/ConnoteFathom/The-Objectiva/commit/0435397d9a070a09b74ababc80eb0126ba65e53d), 2026-12-20 01:01:57 | The already pinned source snapshot in [claims/README.md](../claims/README.md#source-provenance-and-review-snapshots). The three PDFs match PUB-GIT-06 byte for byte. |

The initial README is a narrow source, not evidence that the author
had written nothing before it. The initial core source and reader were
integrated into the repository on October 24, before the first located
repository Lean addition on November 27. This is an evidenced order of
repository implementation and formalization milestones, not a
claim about the earliest offline proof, manuscript, or concept.
The search is not an exhaustive traversal of every Git object, tag,
unmerged branch, deleted repository or external publication.

## 3. Retrieved content: formalism, naming, implementation and proof

The following are source-location observations to support the next
stage, not a verdict on first-version presence or mathematical priority.

| Source (pinned primary location) | Git blob | What the source actually records |
| --- | --- | --- |
| [PUB-GIT-01 README](https://github.com/ConnoteFathom/The-Objectiva/blob/29df3c0ca83acaa1b05984d366229902e43641e8/README.md) | e76ce848185590f9a995a5dbbe098112aff71e40 | Project name and generator description. |
| [PUB-GIT-02 README](https://github.com/ConnoteFathom/The-Objectiva/blob/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa/README.md) | 1809a19b1a98ad80f667d45c545bdb9dd61f0ac0 | Names both frameworks and maps the implemented modules to paper steps, including Theorem 3 and Algorithm 1. These are implementation and reported-check descriptions, not the original manuscript or proof texts. |
| [PUB-GIT-02 dynamics.py, rhs and lambda_c](https://github.com/ConnoteFathom/The-Objectiva/blob/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa/objectiva/dynamics.py#L45-L68) | 7b00d08f25c4eb38285aecdae89df4b14f7caeb4 | All three governing right-hand sides including the positive-part discrepancy, positive parameter checks elsewhere in file, piecewise critical-force formula and Vanature roots. This establishes that these formulas were represented in code at this repository milestone; it does not establish the hypotheses and proof of the current claims. |
| [PUB-GIT-02 logic.py](https://github.com/ConnoteFathom/The-Objectiva/blob/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa/objectiva/logic.py#L15-L71) | 5095dad17f83d1e811998e76b1890b00258805bd | Binary records for the four Belnap-Dunn verdicts, record swap, meet/join-like operations and withdrawal. File explicitly uses the Belnap-Dunn description; this is documented terminology/exposure by the implementation, not evidence of the author's earlier exposure to any particular work. |
| [PUB-GIT-03 lexicon.py](https://github.com/ConnoteFathom/The-Objectiva/blob/260aad2bca3e299c1745e5e04d3b4c4d0ff2a3c3/objectiva/lexicon.py#L8-L19) | 6f98a62dbb1d1e042b790633b62339358b1f8fec | Five named loci and assigned English word lists; interpretive naming in repository evidence. |
| [PUB-GIT-03 text.py](https://github.com/ConnoteFathom/The-Objectiva/blob/260aad2bca3e299c1745e5e04d3b4c4d0ff2a3c3/objectiva/text.py#L1-L17) | 5f0ae9188a85826d27a02fc963897eaae9bcfa62 | Clause-to-state bridge explicitly distinguishes model-design choices from rules of the source texts. Implementation is separate from empirical validation. |
| [PUB-GIT-04 Knot.lean](https://github.com/ConnoteFathom/The-Objectiva/blob/e7a946959225a77bee24f83ffa40dd967a99b0b4/lean/Knot.lean#L1-L36) | 25358cc83f472771396ae768fefacdabe9a8cea4 | Formal verdict swap and withdrawal declarations, such as knot_survives_not and withdraw_knot. |
| [PUB-GIT-04 Asis.lean](https://github.com/ConnoteFathom/The-Objectiva/blob/e7a946959225a77bee24f83ffa40dd967a99b0b4/lean/Asis.lean#L18-L50) | 8d758353c0ce5b425e07166756d09a3766cd7890 | Matrix, characteristic polynomial, sign result and resting-point declarations. The source explicitly describes the linearization and its hand-derived partial derivatives. No fresh compilation of this historical file is claimed, and the declarations alone are not the present theorem-to-claim audit. |

These sources separate naming, executable equations, paper references
and actual formal declarations. The October core's README reports
paper-based results but is not a substitute for an authenticated
pre-Lean paper edition. For example, code containing a threshold
formula is evidence of the formula, not by itself of a general
threshold theorem including its limiting and degenerate cases.
No claim's first-version field changes on this basis.

## 4. Exact retrieved paper files

The three files were requested via the GitHub contents connector as
complete base64-encoded blobs at each of PUB-GIT-06, its merge and
PUB-GIT-07. After removing transport whitespace, the returned base64
strings matched exactly at all three refs. The decoded PUB-GIT-06
files were subjected to local Git blob hashing, SHA-256 hashing,
PDF information extraction and text extraction. The recomputed Git
blob IDs agreed with the returned IDs (3/3).

| Public evidence | Pages / bytes | Git blob | SHA-256 of exact PDF bytes |
| --- | --- | --- | --- |
| [PUB-PDF-01 — Lexomorphia Objectiva](https://github.com/ConnoteFathom/The-Objectiva/blob/54a86b611331c58f779ae448ed85cfcd71f95e04/docs/files/lexomorphia-objectiva.pdf) | 1 / 82,092 | cc2973fb15593ff863e8fbe7e0e11592715eb2c8 | 1b399efc5f633d57d6d678a227121f5246ce50d9d39af3ce6a627a9d49f1f5a5 |
| [PUB-PDF-02 — The Exonegalysis, untypeset](https://github.com/ConnoteFathom/The-Objectiva/blob/54a86b611331c58f779ae448ed85cfcd71f95e04/docs/files/the-exonegalysis.pdf) | 25 / 469,416 | 327ead407623296f28d448b8ceac5f4084cfc884 | c5795cf8360a6b072b4ca624a402cd0178ac61d51537b29462fd8a73117dafbb |
| [PUB-PDF-03 — The Exonegalysis, typeset](https://github.com/ConnoteFathom/The-Objectiva/blob/54a86b611331c58f779ae448ed85cfcd71f95e04/docs/files/the-exonegalysis-typeset.pdf) | 34 / 503,101 | 9a1d019a8bbaefc45fdb1227915fb49760a69501 | 18faad703420f54e6f00ebf301aa3ee7b571935399c9cf33801f04a35f25b936 |

The public integration timestamp for all three is 2026-12-19
04:39:54 UTC (December 18 ET). This dates the located public
repository copies, not their original writing or first-publication
dates. `pdfinfo -isodates` reports no creation/modification dates for
PUB-PDF-01 and PUB-PDF-02; PUB-PDF-03 carries creation and modification
2026-12-18T15:26:55Z. This embedded timestamp is not a publication record.
Do not infer a sequence of authorial drafting from the PDF producer or
embedded generation metadata.

- PUB-PDF-01, page 1, is the terminology and interpretive-framework
  source: core terms, five loci, recursive tools, archetypes and
  applied constructs. It is a different type of contribution from the
  scalar ODE implementation.
- PUB-PDF-02 contains Theorem 2 (PDF p. 7), Proposition 1 (p. 9),
  Theorem 3 (p. 10), and Hypothesis 2 (p. 18). Page 10 explicitly
  discusses later Lean proofs. This is affirmative evidence that
  this precise revision includes later work, not an authentication of
  the original pre-Lean manuscript.
- PUB-PDF-03 is the separate typeset rendition. Its page 14 also
  discusses later Lean proofs; Proposition 1 is at p. 13 and
  Hypothesis 2 at p. 25. Different page counts and digests mean it
  must not be silently substituted for PUB-PDF-02. No complete
  textual equivalence determination between these two paper
  renditions is made here.

This confirms the identity of the source actually used by the existing
ledger. It does not establish that each numbered theorem was stated
in the author's earliest version, nor that either PDF is byte-identical
to any particular archive deposit.

For reproduction, retrieve the three named files at any of the three
pinned refs through the repository, not a moving main-branch URL;
for each decoded file run:

```sh
git hash-object FILE.pdf
sha256sum FILE.pdf
pdfinfo -isodates FILE.pdf
pdftotext -layout FILE.pdf FILE.txt
```

Compare the computed identifiers and file lengths with the table and
the three refs above. These checks authenticate the retrieved artifact's
content identity, not an author's historical priority.

## 5. Zenodo citation history versus actual archive evidence

The repository contains an instructive distinction between a
citation's label and a retrieved archive. The following contents
were obtained from exact public Git revisions of CITATION.cff:

| Commit and UTC Git timestamp | Citation as recorded |
| --- | --- |
| [b248227 / CITATION.cff](https://github.com/ConnoteFathom/The-Objectiva/blob/b248227eba7c876f971b9fee151d754145d2c421/CITATION.cff), 2026-12-18 00:52:14 | 10.5281/zenodo.25363902 originally labeled as the write-up and two frameworks; blob cf5fe4ebe1487b57b986ec9e3e2b1361d2e6dad5. |
| [388ad3f / CITATION.cff](https://github.com/ConnoteFathom/The-Objectiva/blob/388ad3f2a44540c4a760ca5eca3059e8b2899d85/CITATION.cff), 2026-12-18 01:03:50 | Same DOI corrected to code release v1.0; blob b16571ff9ce161a7f3e1dd2a06d66b48e7cbc4d6. |
| [04ed635 / CITATION.cff](https://github.com/ConnoteFathom/The-Objectiva/blob/04ed6351ba283f5aef3e6a9c617e3a62ae658fb3/CITATION.cff), 2026-12-18 01:10:31 | Papers/write-up DOI 10.5281/zenodo.25364336 added, code v1.0 DOI retained; blob 3f572b7446eac40868d74c989d0c09e0871248bb. |
| [f07ca44 / CITATION.cff](https://github.com/ConnoteFathom/The-Objectiva/blob/f07ca442b412bb53f8e72cae9953cb419c55f94b/CITATION.cff), 2026-12-18 03:57:16 | Code citation switched to the repository-described all-versions DOI 10.5281/zenodo.25363901; papers DOI retained; blob df5f38748adee3fb2a001b3cc1209077010bf9ff. |

These are independently retrievable repository statements about
archive identifiers. They are not independently retrieved Zenodo
records. On the access date the exact DOI redirects for all three
identifiers, their Zenodo record pages, and the API record pages
for 25364336 and 25363901 could not be retrieved through the
available web search/open functions. The dated citations establish
that the repository recorded these identifiers and descriptions at
the listed Git milestones, including the correction. They do not
establish the Zenodo deposits' publication dates or membership.

| Archive lead | Role in repository record | Retrieval / evidence |
| --- | --- | --- |
| [10.5281/zenodo.25364336](https://doi.org/10.5281/zenodo.25364336) | Papers and write-up | Unretrieved; version-specific DOI relation, deposit date and file correspondence unverified. |
| [10.5281/zenodo.25363902](https://doi.org/10.5281/zenodo.25363902) | Corrected code v1.0 identifier | Unretrieved; version relationship, deposit date and archive contents unverified. |
| [10.5281/zenodo.25363901](https://doi.org/10.5281/zenodo.25363901) | All-versions code identifier per repository | Unretrieved; exact concept/version relationship and later releases unverified. |

Do not use the initial mistaken label as a claim that the two papers
were contained in that archive. Treat the three links as unverified
archive leads, not citations to retrieved paper content. Retrieve actual
version records and compare bytes before any archive authentication
finding.

## 6. Search inventory and coverage limits

| Surface | Queries / inspected locations | Result |
| --- | --- | --- |
| GitHub commit search, ascending committer date | initial, first, paper, exonegalysis, Lean, Lexomorphia, Failsafe, Zenodo, DOI; 12–20 results per query | Retrieved positive milestones and inspected exact commits, PR records, files and citation history. An empty-query ascending search returned no entries; the named queries are not an exhaustive chronological traversal. |
| GitHub contents | Initial README, core logic/dynamics, reader lexicon/text, Knot and Asis Lean files, public-page copies, paper PDFs at three refs, CITATION.cff at four refs, ledger README | Public artifacts retrieved; exact source identity and scopes as specified. |
| DOI and record lookups | Exact three DOI URLs, Zenodo record pages, two API record pages; search for the identifiers and framework names | Not retrievable via available web search/open paths. No inference that the records do not exist. |
| Public social-media record | Repository-linked Instagram profile, searches for framework titles and ConnoteFathom, including reel queries | No actual dated public reel and its content retrieved. No earliest reel date asserted. |
| Original authorial drafts and Google Drive revision history | Outside the public-source evidence boundary, unless an edition is already openly accessible and retrieved as such | Excluded from this public record; no private-source metadata disclosed. Earliest public original draft remains unassessed. |

The query terms are a documentary-source inventory for Step 7.1,
not the prior-art search of Step 7.3. The absence of a retrievable
result is not evidence of absence. If the maintainer later supplies
a publicly released earlier edition, exact public reel URL with
retrievable content, or version-specific archive record and files,
record the actual content, meaningful dates, evidence and byte
identity as a new version in this register. Do not silently replace
or backdate the current sources.

## 7. Bounded disposition and Step 7.2 prerequisites

- Publicly authenticated content identity: the three December
  repository PDFs, with independently recomputed hashes, and the
  October implementation/reader and November Lean milestones at
  retrieved pinned public source locations.
- Formalism and terms: present in the located October code (separately
  evidenced); full authorial definitions and later mathematical
  discussion are in the December copies. These are not the earliest
  authenticated dates of every idea.
- Earliest authenticated **public pre-Lean authorial manuscript**:
  not located in this evidence set. First-version presence for
  CLAIM-001–005 remains UNASSESSED, and CLAIM-006's separately
  constructed provenance remains as recorded in its ledger entry.
- Actual Zenodo version/file correspondence, dated public reels,
  original authorial chronology and historical priority remain
  UNASSESSED. No inference about independent discovery or derivation
  from missing exposure documentation.
- The next step may compare the retrieved public sources claim by
  claim, explicitly distinguishing paper statements from implementation
  evidence and proof declarations. It cannot assign a first-edition
  verdict to unavailable originals. The source-availability gap may
  remain unresolved without delaying every other bounded comparison,
  subject to independent review and maintainer direction.
- No claim status, governing equation, accepted theorem, interpretation,
  empirical status, prior-art classification or originality finding
  has changed. No private document is published; no learner training,
  variance investigation, execution authorization or new experiment.

Validation in this submission: paper-byte comparisons across three
refs (3/3), recomputed Git blobs (3/3), SHA-256 and PDF extraction
(3/3); pinned code and commit/PR records retrieved. Full fresh checkout
was blocked by a TLS certificate error; `python -m unittest` in
the empty workspace discovered zero tests, which is not a regression
pass. The documentation-only PR requires repository CI and
independent examination. The provenance register represents a bounded
public-source examination, not a complete original-edition authentication.
