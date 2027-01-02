# Step 7.2 — Public-source claim-part version crosswalk

**Builder:** Sol. **Date:** 2027-01-01 ET. **Review condition:** EXPOSED.

**Accepted base:** `16ab9c69574cef804564c94339f5b0c4da851286` (PR #375 merged;
its Checks, Rendered claim links, and Lean verification workflows passed).
This examination implements [Step 7.2](STEP6_CLOSURE_AND_ORIGINALITY_HANDOFF.md#72--claim-part-version-crosswalk)
and Astra:S7.1-01. PR #376 and review records PR #377 have merged;
CI on #376 passed. This documentary follow-up reconciles [Claude review 66](../reviews/2027-01-02-claude-review-66.md)
(R66-01–06), [Gemini review 66](../reviews/2027-01-02-gemini-review-66.md), and the maintainer-relayed
Astra:S7.2-01/02 (EXPOSED). It is a development history and evidence map, not a
literature-priority verdict. It changes no canonical statement,
first-version field, theorem, empirical status or execution authorization.

## 1. Evidence conditions and version key

Access date 2027-01-01. Publicly accessible sources only. The
[Step 7.1 register](STEP7_PUBLIC_PROVENANCE.md) contains edition
identities, release/deposit evidence, dates and retrieval limitations.
The chronological vocabulary used below is deliberately narrow.

- YES = the indicated component is present at the exact cited location,
  with the scope stated. CHANGED = a specified representation, hypothesis,
  coverage or formulation differs; this is not automatic contradiction.
  NO (local) = an examined declaration or stated proposition does not
  assert the indicated conclusion, not proof of global absence from an
  entire edition. UNASSESSED = insufficient direct evidence; N/A =
  inapplicable to that component. A code expression or numerical test is
  not a mathematical proof. A declaration in a historical file is not
  evidence of a fresh historical build.
- Earliest **located** repository evidence means earliest in the bounded
  examined source set, not the result of a fresh exhaustive all-ref
  traversal. Git times are self-asserted UTC; PR creation/merger times
  are GitHub server events. A later commit inside a PR may postdate its
  creation; creation alone does not date that later content. Merges
  corroborate integration, not original authorship.
- **Visibility qualification:** the historical December 6
  [experiment README](https://github.com/ConnoteFathom/The-Objectiva/blob/a6a6198f8db2cc34dce5530f31f9a222c5d6765b/experiments/README.md#L265-L273)
  describes the repository as private. Its statement is not a complete
  visibility audit, but it prevents treating earlier repository/PR dates
  as independently authenticated dates of unrestricted public access.
  All cited artifacts are accessible now. No historical visibility
  transition date has been established. The Zenodo server-dated deposit
  is a separate external archive milestone. Claude R66-05 reports
  repository creation at 2026-10-24 16:54:16 UTC, present public
  visibility, and no PublicEvent in the last 300 public events;
  the transition date remains undetermined.
- The original draft and any pre-Lean authorial paper, original naming
  chronology, and material before October 24 remain UNASSESSED; no
  private document or revision metadata is used. The external precedent
  and historical priority fields are UNASSESSED for every row in this
  examination. No inference about independent discovery or derivation
  follows from unknown exposure.

| Version | Evidence and access condition |
| --- | --- |
| L — [PUB-PDF-01](https://github.com/ConnoteFathom/The-Objectiva/blob/0435397d9a070a09b74ababc80eb0126ba65e53d/docs/files/lexomorphia-objectiva.pdf) | 1 page; Git blob cc2973fb15593ff863e8fbe7e0e11592715eb2c8; repository file integrated 2026-12-19 04:39:54 UTC. Claude R65-06 reports matching 82,092 B file in the earlier Zenodo deposit. Conceptual/naming evidence, not the ODE theorem text. |
| R — [PUB-PDF-02](https://github.com/ConnoteFathom/The-Objectiva/blob/0435397d9a070a09b74ababc80eb0126ba65e53d/docs/files/the-exonegalysis.pdf) | 25 pages, Git blob 327ead407623296f28d448b8ceac5f4084cfc884; repository integration 2026-12-19 04:39:54 UTC; the existing ledger's citation edition. |
| T — [PUB-PDF-03](https://github.com/ConnoteFathom/The-Objectiva/blob/0435397d9a070a09b74ababc80eb0126ba65e53d/docs/files/the-exonegalysis-typeset.pdf) | 34 pages, Git blob 9a1d019a8bbaefc45fdb1227915fb49760a69501; same integration event, not the same PDF. Embedded date 2026-12-18 15:26:55 UTC is not a public publication date. Checked claim locations in this rendition separately. |
| Z — [PUB-ZEN-01-EXO](https://doi.org/10.5281/zenodo.25364336) | 24-page Exonegalysis, server-created 2026-12-18 01:07:53 UTC; Claude R65-06 retrieved SHA-256 `d1bd5d4c5e4c464830d4251afbc1f1dadb37989d2e25832a56a7be43515ad207`, reports nine later additions and five existing Lean mentions. Direct API/PDF retrieval in Sol's environment failed. [Claude R66-04](../reviews/2027-01-02-claude-review-66.md#r66-04-zenodo-edition-z-against-the-pinned-edition-r-pages-120-identical) independently compared page text (`pdftotext -layout`, whitespace collapsed): Z and R pp. 1–20 are textually identical; Z pp. 21–24 differ from R pp. 21–25, which add Synthesis.lean material. The R claim locations in this crosswalk all fall in pp. 1–20 and thus carry over to the same physical pages of Z, with the same scope, including local absences. This is the earliest located server-dated public disclosure of the paper's claim statements, not the original pre-Lean manuscript. |
| O/N/D/R/F identifiers below | Exact source commits and associated server integrations; proof declarations checked at cited versions, not freshly mechanically built at all historical refs. |

I independently re-fetched all three repository PDFs at the ledger
pin, decoded their bytes, recomputed Git blob and SHA-256 digests
(3/3 match Step 7.1) and extracted text with `pdftotext -layout`.
The pages below are the physical PDF page numbers, not printed page
labels. The selected statement and argument locations in R and T
correspond within the indicated scope; this is **not** a complete
textual equivalence finding for either edition. Z/R page-text identity
is Claude's independently retrieved evidence, not Sol's direct
reproduction. It does not establish byte identity or whole-document
equivalence.

## 2. Dated source index

All timestamps are UTC. The commit column is self-asserted metadata;
the PR column gives server-recorded creation / merger. These
source keys identify **earliest located** or later accepted milestones
for individual components, not universal first appearances.

| Key | Exact commit | Git UTC | PR creation / merger UTC | Evidence purpose |
| --- | --- | --- | --- | --- |
| O1 | [9d63f2e](https://github.com/ConnoteFathom/The-Objectiva/commit/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa) | 2026-10-24 16:57:09 | [PR #1](https://github.com/ConnoteFathom/The-Objectiva/pull/1): 2026-10-24 16:57:24 / 2026-10-24 17:13:45 | Core governing code and tests |
| O2 | [260aad2](https://github.com/ConnoteFathom/The-Objectiva/commit/260aad2bca3e299c1745e5e04d3b4c4d0ff2a3c3) | 2026-10-24 16:59:19 | [PR #2](https://github.com/ConnoteFathom/The-Objectiva/pull/2): 2026-10-24 16:59:31 / 2026-10-24 17:22:25 | Five-locus reader and bridge |
| N1 | [e7a9469](https://github.com/ConnoteFathom/The-Objectiva/commit/e7a946959225a77bee24f83ffa40dd967a99b0b4) | 2026-11-27 15:33:24 | [PR #99](https://github.com/ConnoteFathom/The-Objectiva/pull/99): 2026-11-27 15:33:43 / 2026-11-27 15:34:41 | Asis spectrum and knot/withdrawal declarations |
| N2 | [7c15b13](https://github.com/ConnoteFathom/The-Objectiva/commit/7c15b1324bc3320de1948d6cda86cbc6b92ce1e5) | 2026-11-27 17:16:26 | [PR #101](https://github.com/ConnoteFathom/The-Objectiva/pull/101): 2026-11-27 17:34:09 / 2026-11-27 17:36:44 | Upper-root transverse sign, α > γ |
| N3 | [f4ac381](https://github.com/ConnoteFathom/The-Objectiva/commit/f4ac3815faa54b6f6dee2ed422ce28ff812dd4ca) | 2026-11-27 19:43:22 | [PR #106](https://github.com/ConnoteFathom/The-Objectiva/pull/106): 2026-11-27 20:06:17 / 2026-11-27 20:09:00 | Local weighted decay under auxiliary room assumptions |
| N4 | [895e6f0](https://github.com/ConnoteFathom/The-Objectiva/commit/895e6f0045fe04201cd9688b5839bf34dd785520) | 2026-11-28 00:00:58 | [PR #116](https://github.com/ConnoteFathom/The-Objectiva/pull/116): 2026-11-28 00:01:11 / 2026-11-28 00:16:41 | Four walls and restricted positivity |
| N4a | [5c50119](https://github.com/ConnoteFathom/The-Objectiva/commit/5c50119b37b6439b3d1255b67cc9c3ba8863063c) | 2026-11-28 00:38:38 | [PR #118](https://github.com/ConnoteFathom/The-Objectiva/pull/118): 2026-11-28 00:38:49 / 2026-11-28 01:17:19 | Small-kick conditional recovery bound |
| N5 | [7521cbd](https://github.com/ConnoteFathom/The-Objectiva/commit/7521cbd056a9a639003319ace11b29d9ab5c3dd0) | 2026-11-28 01:42:04 | [PR #120](https://github.com/ConnoteFathom/The-Objectiva/pull/120): 2026-11-28 01:42:16 / 2026-11-28 02:07:30 | General fixed-force positivity, six walls, quarter-force bound |
| N6 | [4890dd0](https://github.com/ConnoteFathom/The-Objectiva/commit/4890dd0d6b6b9ee0df772e28595ff518ec933a80) | 2026-11-28 02:14:16 | [PR #121](https://github.com/ConnoteFathom/The-Objectiva/pull/121): 2026-11-28 02:14:32 / 2026-11-28 02:18:11 | Moving-force six walls, exponential-input resolution and moving quarter bound |
| N7 | [c105305](https://github.com/ConnoteFathom/The-Objectiva/commit/c105305b769ad3d4ab89e0eef4e5faa6e8a42649) | 2026-11-28 02:54:51 | [PR #122](https://github.com/ConnoteFathom/The-Objectiva/pull/122): 2026-11-28 02:55:05 / 2026-11-28 03:03:10 | Strict-supercritical weighted bound |
| N8 | [7fe3273](https://github.com/ConnoteFathom/The-Objectiva/commit/7fe3273e91248970d90406a58940294046b991fb) | 2026-11-28 04:26:18 | [PR #125](https://github.com/ConnoteFathom/The-Objectiva/pull/125): 2026-11-28 04:28:32 / 2026-11-28 04:40:36 | Constant-force existence proof |
| D1 | [da6081c](https://github.com/ConnoteFathom/The-Objectiva/commit/da6081c5cc5ea7c3ee0796238fa7f16b2105e63e) | 2026-12-06 06:51:19 | [PR #150](https://github.com/ConnoteFathom/The-Objectiva/pull/150): 2026-12-06 06:51:32 / 2026-12-06 07:34:10 | Upper Vanature spectral sign (α > γ), bistability-related declarations |
| D2 | [3bff23a](https://github.com/ConnoteFathom/The-Objectiva/commit/3bff23aa59f461a0986d587c6dd74862984ea8ac) | 2026-12-06 07:25:09 | [PR #150](https://github.com/ConnoteFathom/The-Objectiva/pull/150): 2026-12-06 06:51:32 / 2026-12-06 07:34:10 | Model hysteresis and stable-Eclipse example |
| D2pre | [9c48a9a](https://github.com/ConnoteFathom/The-Objectiva/commit/9c48a9a4f43fb92795fa0dbf0d87c097b391b036) | 2026-12-06 21:06:24 | [PR #154](https://github.com/ConnoteFathom/The-Objectiva/pull/154): 2026-12-06 21:06:27 / 2026-12-06 21:10:22 | Equality α>γ: weighted bound assuming eventual positive C floor |
| D3 | [a6a6198](https://github.com/ConnoteFathom/The-Objectiva/commit/a6a6198f8db2cc34dce5530f31f9a222c5d6765b) | 2026-12-06 21:26:23 | [PR #155](https://github.com/ConnoteFathom/The-Objectiva/pull/155): 2026-12-06 21:26:32 / 2026-12-07 00:38:49 | Publicly retrieved historical experiment protocol |
| D2a | [014658b](https://github.com/ConnoteFathom/The-Objectiva/commit/014658b0c9ab6f6be4d48e31c1df773332f91ee6) | 2026-12-07 02:53:14 | [PR #157](https://github.com/ConnoteFathom/The-Objectiva/pull/157): 2026-12-07 02:53:23 / 2026-12-07 03:23:40 | Equality α>γ: weighted eventual bound |
| D4 | [0b9b0a6](https://github.com/ConnoteFathom/The-Objectiva/commit/0b9b0a6fac4317497d6ab3d015b7e3ef5d7714dd) | 2026-12-09 23:55:28 | [PR #170](https://github.com/ConnoteFathom/The-Objectiva/pull/170): 2026-12-09 23:55:39 / 2026-12-10 00:23:44 | Full convergence from weighted decay; threshold-curve consequence |
| R1 | [2d1013b](https://github.com/ConnoteFathom/The-Objectiva/commit/2d1013b01f021358469fc4c9d81c506c79e559d1) | 2026-12-20 01:42:37 | [PR #242](https://github.com/ConnoteFathom/The-Objectiva/pull/242): 2026-12-20 01:42:48 / 2026-12-20 02:12:10 | Round 1 boundary witness |
| R2 | [68119c2](https://github.com/ConnoteFathom/The-Objectiva/commit/68119c2ec9aa02dd5a92b164ae365e1ee60c1252) | 2026-12-20 02:37:42 | [PR #244](https://github.com/ConnoteFathom/The-Objectiva/pull/244): 2026-12-20 02:38:04 / 2026-12-20 02:43:33 | Separate CLAIM-005 and CLAIM-006 records |
| F1 | [401faea](https://github.com/ConnoteFathom/The-Objectiva/commit/401faea2c7671f895fe18ab03cf38ed96b764e15) | 2026-12-21 01:17:02 | [PR #263](https://github.com/ConnoteFathom/The-Objectiva/pull/263): 2026-12-21 01:17:34 / 2026-12-21 02:49:20 | Continuous moving-force existence, uniqueness in stated cube class, continuation |
| F2 | [aea55f7](https://github.com/ConnoteFathom/The-Objectiva/commit/aea55f7dc8636350048997c97b49e669236f7687) | 2026-12-21 02:51:27 | [PR #265](https://github.com/ConnoteFathom/The-Objectiva/pull/265): 2026-12-21 02:51:59 / 2026-12-21 03:41:35 | Rate-free scalar resolution |
| F3 | [5bce2c0](https://github.com/ConnoteFathom/The-Objectiva/commit/5bce2c0d15da6687bb39dd73bb9dec5f298e3897) | 2026-12-21 21:46:28 | [PR #267](https://github.com/ConnoteFathom/The-Objectiva/pull/267): 2026-12-21 21:33:40 / 2026-12-21 22:44:04 | Moving-wall bound |
| F4 | [65c32ff](https://github.com/ConnoteFathom/The-Objectiva/commit/65c32ffbc21198d89e6d46c488326cc4823365c8) | 2026-12-21 22:53:04 | [PR #269](https://github.com/ConnoteFathom/The-Objectiva/pull/269): 2026-12-21 23:02:30 / 2026-12-22 00:32:15 | Equal-coupling spectrum and paired nonlinear paths |
| F5 | [7739bc4](https://github.com/ConnoteFathom/The-Objectiva/commit/7739bc48bf3d5da50c5e40e4b9f1034ca0a4010c) | 2026-12-22 01:41:24 | [PR #271](https://github.com/ConnoteFathom/The-Objectiva/pull/271): 2026-12-22 00:41:56 / 2026-12-22 03:43:15 | Defective spectrum, full limit, instability |
| F6 | [de2b1ba](https://github.com/ConnoteFathom/The-Objectiva/commit/de2b1bab701f3317bfecc450c90bfd2b6cd8b8b6) | 2026-12-22 04:42:00 | [PR #273](https://github.com/ConnoteFathom/The-Objectiva/pull/273): 2026-12-22 03:53:34 / 2026-12-22 05:26:47 | Fixed-family asymptotics |
| F7 | [62b195b](https://github.com/ConnoteFathom/The-Objectiva/commit/62b195b2705fdd55ff13266393051c21b53826bf) | 2026-12-26 19:23:40 | [PR #285](https://github.com/ConnoteFathom/The-Objectiva/pull/285): 2026-12-26 18:34:26 / 2026-12-26 20:07:21 | CLAIM-006 combined nonvacuity and every-path theorem |
| F8 | [264e968](https://github.com/ConnoteFathom/The-Objectiva/commit/264e968c75b9df326cde0ef7fa80ccfc971564e7) | 2026-12-26 21:58:12 | [PR #288](https://github.com/ConnoteFathom/The-Objectiva/pull/288): 2026-12-26 21:58:50 / 2026-12-26 22:37:00 | CLAIM-004 direct half-line invariance |
| F9 | [4188a33](https://github.com/ConnoteFathom/The-Objectiva/commit/4188a334242c2192fc498bb8b25799c68e559e5d) | 2026-12-26 22:46:10 | [PR #290](https://github.com/ConnoteFathom/The-Objectiva/pull/290): 2026-12-26 22:46:46 / 2026-12-26 23:36:20 | CLAIM-001 density and combined result originally in Threshold |
| F10 | [23c28bd](https://github.com/ConnoteFathom/The-Objectiva/commit/23c28bdfbe29e2dec6c4168cedadba925976dad6) | 2026-12-26 23:38:25 | [PR #292](https://github.com/ConnoteFathom/The-Objectiva/pull/292): 2026-12-26 23:39:11 / 2026-12-27 00:21:01 | CLAIM-001 leaf module and knot example |
| F11 | [92a764b](https://github.com/ConnoteFathom/The-Objectiva/commit/92a764b31dc43804bb5e85aebf973fa8070de2d5) | 2026-12-27 00:30:56 | [PR #294](https://github.com/ConnoteFathom/The-Objectiva/pull/294): 2026-12-27 00:31:08 / 2026-12-27 01:02:29 | CLAIM-002 Asis neighborhood and convergence assemblies |
| F12 | [613a963](https://github.com/ConnoteFathom/The-Objectiva/commit/613a963a5124d442fcc9f62ee1ca00a0cbe16373) | 2026-12-27 01:38:00 | [PR #296](https://github.com/ConnoteFathom/The-Objectiva/pull/296): 2026-12-27 01:38:27 / 2026-12-27 02:42:47 | CLAIM-002 nonlinear upper-root result and composite |
| F13 | [120fb08](https://github.com/ConnoteFathom/The-Objectiva/commit/120fb083182ec5931540e1d2e282daade98461a2) | 2026-12-27 02:50:52 | [PR #298](https://github.com/ConnoteFathom/The-Objectiva/pull/298): 2026-12-27 02:51:01 / 2026-12-27 03:28:50 | Strictly interior distinct-outcome supplement |
| F14 | [122cf28](https://github.com/ConnoteFathom/The-Objectiva/commit/122cf286f05643cc8a096fcbfac76fe8c99a8e89) | 2026-12-27 20:24:38 | [PR #300](https://github.com/ConnoteFathom/The-Objectiva/pull/300): 2026-12-27 20:25:04 / 2026-12-27 22:14:08 | CLAIM-003 strict-force composite |
| F15 | [0e98b1b](https://github.com/ConnoteFathom/The-Objectiva/commit/0e98b1be887f5e2c84d388efc7671c9643871f91) | 2026-12-27 22:20:35 | [PR #302](https://github.com/ConnoteFathom/The-Objectiva/pull/302): 2026-12-27 22:21:02 / 2026-12-27 23:25:57 | Sharp infimum supplement |
| F16 | [7375d5e](https://github.com/ConnoteFathom/The-Objectiva/commit/7375d5e61930942d8222a55b6b0082fc39e5888a) | 2026-12-27 23:42:34 | [PR #304](https://github.com/ConnoteFathom/The-Objectiva/pull/304): 2026-12-27 23:43:01 / 2026-12-28 00:28:08 | Exact endpoint memberships in stated regimes |

The papers' integration record is [PR #235](https://github.com/ConnoteFathom/The-Objectiva/pull/235), 2026-12-19 04:36:46 /
04:39:54 UTC. Original ledger [PR #240](https://github.com/ConnoteFathom/The-Objectiva/pull/240) merged 2026-12-20 01:21:51
UTC. The ledger is separate from the authorial artifacts and the
construction and proof records. F-series declarations are cited at
their accepted review revisions; their verification and review
conditions are in the respective current claim entries. For
CLAIM-006/4.4 and associated addenda, the UTC date may differ from
the maintainer's ET record.

## 3. Shared terminology, formalism, and dependencies

L p. 1 gives the five loci and the interpretive Knot Principle, with
recursive tools and archetypes. O2 [lexicon](https://github.com/ConnoteFathom/The-Objectiva/blob/260aad2bca3e299c1745e5e04d3b4c4d0ff2a3c3/objectiva/lexicon.py#L8-L19)
has the five named loci and English word lists;
[text bridge](https://github.com/ConnoteFathom/The-Objectiva/blob/260aad2bca3e299c1745e5e04d3b4c4d0ff2a3c3/objectiva/text.py#L1-L17) distinguishes
implementation design choices from source rules. O1 already names
Asis (state `(1,0,1)`), Vanature and Eclipse
([state, rates and parameters](https://github.com/ConnoteFathom/The-Objectiva/blob/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa/objectiva/dynamics.py#L17-L34),
[equilibrium data](https://github.com/ConnoteFathom/The-Objectiva/blob/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa/objectiva/dynamics.py#L114-L128)). This establishes presence of
names and model coordinates in October repository evidence, not the
first conceptual definitions or a validated measurement. O1
[four-valued operations](https://github.com/ConnoteFathom/The-Objectiva/blob/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa/objectiva/logic.py#L15-L71)
explicitly describes the Belnap–Dunn scheme, followed by
N1 [knot negation and withdrawal](https://github.com/ConnoteFathom/The-Objectiva/blob/e7a946959225a77bee24f83ffa40dd967a99b0b4/lean/Knot.lean#L1-L35).
Neither is itself the ODE non-erasure theorem. R pp. 1–5, T pp. 2–7
give the set/density interpretation. R p. 9 / T pp. 12–13 gives
the positive-part coupled system, explicitly stated as a model
with positive rates. The October ODE source is affirmative
evidence independent of later Lean:

```text
C' = α A C(1-C) - γ E C
E' = -β λ(t) E + δ (1-A)(1-E)E
A' = η [1 - (E-C)_+ - A]
```

O1 [rhs](https://github.com/ConnoteFathom/The-Objectiva/blob/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa/objectiva/dynamics.py#L45-L51) and [parameter validation](https://github.com/ConnoteFathom/The-Objectiva/blob/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa/objectiva/dynamics.py#L23-L34).
The time-dependent force interface is visible at lines 17 and
41–42; it is not a proof for every continuous force. R p. 9 /
T pp. 12–13 explicitly calls the δ reinforcement term a postulate;
the scalar system is not mechanically derived from linguistic names
or verdict operators. Distinguish density realization, ODE results,
interpretive identification and empirical correspondence.

Documented exposure **in the sources**, not documented authorial
exposure dates: R p. 2 explicitly names Belnap and Dunn; p. 9
invokes Nagumo; pp. 11–12 cite Kamke's comparison and Smith 1995;
pp. 13–14 label standard normal-form estimates. T contains the
corresponding argument sections (pp. 13, 16–17, 19). These are
retrieved paper references and leads for Step 7.3, not independently
retrieved external primary works or equivalence verdicts. The
original author's exposure history to particular external texts,
earliest external precedent and priority are UNASSESSED.

## 4. Claim-part crosswalk

For each row, R/T YES refers to the cited statement or argument,
not proof coverage beyond the cited clause. For the Z column, every
R page reference in sections 3–5 also applies to that same physical
page in Z, per Claude R66-04's normalized-text comparison; all YES,
NO (local), and qualifications carry over without promoting a
mathematical or empirical result. The unlocated original remains
UNASSESSED. Where a later proof
uses a different method or stronger/restricted premises, retain
both the historical argument and the later statement.

### CLAIM-001 — Non-erasure and resolution under external decay

[Accepted claim](../claims/CLAIM-001.md).
One uncoupled cell, positive rates, continuous nonnegative force,
cube start with C(0)>0; fixed normalized nonnegative measurable
profile for the support result. The E→0 premise belongs to (b), not
a claim that E→0 under every force. Terms: Candature/internal hold,
Vanature/zero internal density and Asis/full hold and zero external
activation (O1, O2; L p. 1; R pp. 3–5 / T pp. 5–7).

| Component | Earlier located expression / proposition / proof | R and T statement and proof | Later mechanical statement / change |
| --- | --- | --- | --- |
| 001a finite-time scalar positivity | O1 YES multiplicative C equation, not proof; N4 [c_stays_pos](https://github.com/ConnoteFathom/The-Objectiva/blob/895e6f0045fe04201cd9688b5839bf34dd785520/lean/Return.lean#L522-L530) under R1 room, force and initial-box conditions; N5 [c_pos](https://github.com/ConnoteFathom/The-Objectiva/blob/7521cbd056a9a639003319ace11b29d9ab5c3dd0/lean/Return.lean#L1313-L1326) for constant force and full-real-line derivative representation. | YES R pp. 4, 7–8; T pp. 6, 11. Bounded g in C'=Cg and exponential integrating factor. | F2 [c_pos_cube](https://github.com/ConnoteFathom/The-Objectiva/blob/aea55f7dc8636350048997c97b49e669236f7687/lean/Return.lean#L2900) and [external_decay](https://github.com/ConnoteFathom/The-Objectiva/blob/aea55f7dc8636350048997c97b49e669236f7687/lean/Return.lean#L2994) remove fixed-force restriction by cube/force reasoning. F9/F10 direct half-line class; no assumed future cube membership. |
| 001a fixed-profile support/mass | O1 scalar implementation only; first located dated public authorial construction Z pp. 3–5 (same text as R, Claude R66-04). No support theorem inferred from N1 knot logic. | YES R pp. 3–5, 7–8; T pp. 5–7, 11. c=Cφ, e=Eφ, normalized mass, strict-positive support and L1 limit. | F9 [fixed_profile_realization](https://github.com/ConnoteFathom/The-Objectiva/blob/4188a334242c2192fc498bb8b25799c68e559e5d/lean/Threshold.lean#L1576); F10 [fixed_profile_realization](https://github.com/ConnoteFathom/The-Objectiva/blob/23c28bdfbe29e2dec6c4168cedadba925976dad6/lean/Claim001.lean#L15). Exact pointwise support at positive scale and integrals, not arbitrary varying density profiles. |
| 001b A→1, C→1 when E→0 | O1 YES A equation; N6 [resolve](https://github.com/ConnoteFathom/The-Objectiva/blob/4890dd0d6b6b9ee0df772e28595ff518ec933a80/lean/Return.lean#L1632-L1638) CHANGED/limited: C-bound in prescribed room with E exponentially small, positive lower C start. Not the full rate-free triple result. | YES R pp. 7–8; T p. 11. Stable linear driven A equation; reciprocal w=1/C−1 has eventually positive damping and vanishing input; C→1. | F2 [vanishing_input](https://github.com/ConnoteFathom/The-Objectiva/blob/aea55f7dc8636350048997c97b49e669236f7687/lean/Return.lean#L2861), [a_of_external_decay](https://github.com/ConnoteFathom/The-Objectiva/blob/aea55f7dc8636350048997c97b49e669236f7687/lean/Return.lean#L2914), [resolve_external_decay_cube](https://github.com/ConnoteFathom/The-Objectiva/blob/aea55f7dc8636350048997c97b49e669236f7687/lean/Return.lean#L2936); F10 [external_decay_halfline](https://github.com/ConnoteFathom/The-Objectiva/blob/23c28bdfbe29e2dec6c4168cedadba925976dad6/lean/Claim001.lean#L54) and combined theorem. |
| 001c contrapositive and limit density | Earliest directly examined full conclusion R/T; prior code does not establish it. | YES R pp. 7–8; T p. 11. Non-Asis limit behavior implies E does not tend to zero, and fixed-profile support of limiting external zero density is empty. | F2 [external_decay](https://github.com/ConnoteFathom/The-Objectiva/blob/aea55f7dc8636350048997c97b49e669236f7687/lean/Return.lean#L2994) scalar contrapositive; F9 [external_decay_claim001](https://github.com/ConnoteFathom/The-Objectiva/blob/4188a334242c2192fc498bb8b25799c68e559e5d/lean/Threshold.lean#L1715) combined half-line path existence, all-path scalar and mass/support conclusions; F10 [external_decay_claim001](https://github.com/ConnoteFathom/The-Objectiva/blob/23c28bdfbe29e2dec6c4168cedadba925976dad6/lean/Claim001.lean#L159) migrated to leaf module; [knots_persist_until_limit](https://github.com/ConnoteFathom/The-Objectiva/blob/23c28bdfbe29e2dec6c4168cedadba925976dad6/lean/Claim001.lean#L242) supplementary example. |

No first-edition verdict. The paper's prose itself says requirements
framing earlier statements were changed into properties of the model
(R pp. 7–8 / T p. 11). This is evidence of a revision history
described within the later edition, not a recovered earlier theorem.
The published fixed-profile inference is not the same as the later
formalized mass, exact support and nonvacuity obligations.

### CLAIM-002 — Stability, global convergence and end states

[Accepted claim](../claims/CLAIM-002.md). Same uncoupled cube,
strictly positive parameters. Items 1, 2 and 4 use constant force;
item 3 uses continuous force bounded below. The four assertions
below, not all later propositions in Theorem 3, define this record.

| Component | Earlier located expression / proposition / proof | R and T statement and argument | Later mechanical statement / change |
| --- | --- | --- | --- |
| 002.1 Asis rest and local exponential stability at λ>0 | O1 YES Asis tuple and numerical eigenvalues ([jacobian](https://github.com/ConnoteFathom/The-Objectiva/blob/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa/objectiva/dynamics.py#L72-L83), [eigenvalue check](https://github.com/ConnoteFathom/The-Objectiva/blob/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa/tests/test_dynamics.py#L28-L33)); N1 [asis_is_rest](https://github.com/ConnoteFathom/The-Objectiva/blob/e7a946959225a77bee24f83ffa40dd967a99b0b4/lean/Asis.lean#L47), [charpoly_at_asis](https://github.com/ConnoteFathom/The-Objectiva/blob/e7a946959225a77bee24f83ffa40dd967a99b0b4/lean/Asis.lean#L25), [asis_stable](https://github.com/ConnoteFathom/The-Objectiva/blob/e7a946959225a77bee24f83ffa40dd967a99b0b4/lean/Asis.lean#L33) YES rest and spectral signs, NO (local) nonlinear neighborhood theorem. N3 [settles_back_full](https://github.com/ConnoteFathom/The-Objectiva/blob/f4ac3815faa54b6f6dee2ed422ce28ff812dd4ca/lean/Settle.lean#L366-L383) weighted-decay region, requires auxiliary room/rate/weight conditions and full derivatives. | YES R pp. 10–11; T pp. 14–15. Smooth neighborhood away from kink, triangular Jacobian and negative rates. | F11 [asis_local_exp](https://github.com/ConnoteFathom/The-Objectiva/blob/92a764b31dc43804bb5e85aebf973fa8070de2d5/lean/Claim002.lean#L103): explicit relative cube neighborhood, positive rates, exponential bound; F12 composite. Spectral finding precedes assembled nonlinear proposition. |
| 002.2 all C(0)>0 starts return above λc at constant force | O1 YES critical formula, numerical sample ([above threshold sample](https://github.com/ConnoteFathom/The-Objectiva/blob/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa/tests/test_dynamics.py#L34-L41)); N5 [global_quarter](https://github.com/ConnoteFathom/The-Objectiva/blob/7521cbd056a9a639003319ace11b29d9ab5c3dd0/lean/Return.lean#L1422-L1433) and N7 [global_between](https://github.com/ConnoteFathom/The-Objectiva/blob/c105305b769ad3d4ab89e0eef4e5faa6e8a42649/lean/Return.lean#L2146-L2157) weighted eventual bounds, K≥0 not K>0; not a standalone E-limit statement. D4 [home_of_W](https://github.com/ConnoteFathom/The-Objectiva/blob/0b9b0a6fac4317497d6ab3d015b7e3ef5d7714dd/lean/Threshold.lean#L156) supplies E via equations; [thr_zero_above](https://github.com/ConnoteFathom/The-Objectiva/blob/0b9b0a6fac4317497d6ab3d015b7e3ef5d7714dd/lean/Threshold.lean#L457) gives threshold-curve consequence. | YES R pp. 10–12; T pp. 14–17: comparison on C=0; for α>γ in between regime a rising point and cooperative squeeze. No equality extension to all parameters. | F11 [supercritical_return](https://github.com/ConnoteFathom/The-Objectiva/blob/92a764b31dc43804bb5e85aebf973fa8070de2d5/lean/Claim002.lean#L233) connects exact inequalities, existence and every half-line path with vector limit; F12 combined. |
| 002.3 continuous λ(t)≥λ₀, βλ₀>δ/4 | O1 force callable and rates, not general theorem. N6 [global_quarter_t](https://github.com/ConnoteFathom/The-Objectiva/blob/4890dd0d6b6b9ee0df772e28595ff518ec933a80/lean/Return.lean#L1712-L1724) YES separate coordinate exponential estimates for full-real-line derivatives, whole-real-line continuous force/bound. | YES R pp. 10–12; T pp. 14–16. Ordered comparison to constant-force two-coordinate system and Theorem 2(b). Positive initial C needed for final return. | F1 [path_exists_moving](https://github.com/ConnoteFathom/The-Objectiva/blob/401faea2c7671f895fe18ab03cf38ed96b764e15/lean/PathExists.lean#L605); F11 [moving_force_return](https://github.com/ConnoteFathom/The-Objectiva/blob/92a764b31dc43804bb5e85aebf973fa8070de2d5/lean/Claim002.lean#L262) with half-line solution class and actual existence; F12 composite. |
| 002.4 upper Vanature local exponential stability at 0<λ<λc, distinct outcomes | O1 YES roots and numerical stability; N2 [letgo_is_rest](https://github.com/ConnoteFathom/The-Objectiva/blob/7c15b1324bc3320de1948d6cda86cbc6b92ce1e5/lean/LetGo.lean#L24), [letgo_trap_iff](https://github.com/ConnoteFathom/The-Objectiva/blob/7c15b1324bc3320de1948d6cda86cbc6b92ce1e5/lean/LetGo.lean#L42) restricted transverse sign α>γ; D1 [letgo_charpoly](https://github.com/ConnoteFathom/The-Objectiva/blob/da6081c5cc5ea7c3ee0796238fa7f16b2105e63e/lean/Transition.lean#L329) and [letgo_stable_below](https://github.com/ConnoteFathom/The-Objectiva/blob/da6081c5cc5ea7c3ee0796238fa7f16b2105e63e/lean/Transition.lean#L371) spectrum under α>γ, NO (local) all-branch nonlinear neighborhood bound. | YES R pp. 10–11; T pp. 14–15. E₂>max(1/2, α/(α+γ)), negative transverse eigenvalue, stable 2×2 block, hence distinct local destinations. | F12 [vanature_local_exp](https://github.com/ConnoteFathom/The-Objectiva/blob/613a963a5124d442fcc9f62ee1ca00a0cbe16373/lean/Claim002.lean#L612), [subcritical_distinct_outcomes](https://github.com/ConnoteFathom/The-Objectiva/blob/613a963a5124d442fcc9f62ee1ca00a0cbe16373/lean/Claim002.lean#L765), [claim002_theorem3](https://github.com/ConnoteFathom/The-Objectiva/blob/613a963a5124d442fcc9f62ee1ca00a0cbe16373/lean/Claim002.lean#L837) covers both branches and existence/limits of distinct starts. F13 [interior_pair](https://github.com/ConnoteFathom/The-Objectiva/blob/120fb083182ec5931540e1d2e282daade98461a2/lean/Claim002Interior.lean#L41) later strictly interior positive-C starts, distinct from destinations, not full basin geometry. |

R p. 10 / T p. 14 explicitly distinguishes later machine-checked
additions from the earlier document. Neither its full nonlinear
proof chronologies nor its earlier state can be dated from this
description alone. The persistent Eclipse criterion, no-loops
results, coupled-network results and boundary equality are
not silently included in the four-assertion composite. The
supplementary equal-force results below are tracked separately.

### CLAIM-003 — Critical force, strict scope, and separate boundary supplements

[Accepted claim](../claims/CLAIM-003.md).
For positive rates and constant positive force, the formula is
δ/β·αγ/(α+γ)² when α>γ, and δ/(4β) otherwise. Force units enter as
βλ. Strict above/below implications are distinct from equality,
from existence of a threshold-shaped surface, and from the claim
that a measured system has a threshold.

| Component | Earlier located expression / proposition / proof | R and T statement and proof | Later mechanical statement / change |
| --- | --- | --- | --- |
| 003 formula and branches | O1 YES [lambda_c](https://github.com/ConnoteFathom/The-Objectiva/blob/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa/objectiva/dynamics.py#L56-L60) both branches and [vanature_roots](https://github.com/ConnoteFathom/The-Objectiva/blob/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa/objectiva/dynamics.py#L63-L69), [branch test](https://github.com/ConnoteFathom/The-Objectiva/blob/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa/tests/test_dynamics.py#L24-L26); N2 [letgo_trap_iff](https://github.com/ConnoteFathom/The-Objectiva/blob/7c15b1324bc3320de1948d6cda86cbc6b92ce1e5/lean/LetGo.lean#L42) only α>γ, factorization of δαγ−βλ(α+γ)² under upper-root premise. Not an all-branch or global consequence. | YES R pp. 10–12, 18; T pp. 14–17, 25. Root collision at E=1/2 versus transverse eigenvalue crossing at E=α/(α+γ); βλ units R p. 9/T pp. 12–13. | F14 [critical_force_bounds](https://github.com/ConnoteFathom/The-Objectiva/blob/122cf286f05643cc8a096fcbfac76fe8c99a8e89/lean/Claim003.lean#L24), [critical_root](https://github.com/ConnoteFathom/The-Objectiva/blob/122cf286f05643cc8a096fcbfac76fe8c99a8e89/lean/Claim003.lean#L63), [upper_root_iff_subcritical](https://github.com/ConnoteFathom/The-Objectiva/blob/122cf286f05643cc8a096fcbfac76fe8c99a8e89/lean/Claim003.lean#L94) exact branch arithmetic and root condition. |
| 003 strict dynamical consequence | O1 numerical threshold and N5/N7/D4 model-internal components as in 002.2; D1 spectrum restricted α>γ. | YES R pp. 10–12, 18; T pp. 14–17, 25. Above: universal positive-C return. Below: two stable equilibria. Excludes equality from the strict claim. | F14 [claim003_critical_force](https://github.com/ConnoteFathom/The-Objectiva/blob/122cf286f05643cc8a096fcbfac76fe8c99a8e89/lean/Claim003.lean#L116) combines both strict directions using F12; accepted as formal status. |
| 003 sharpness as infimum | Formula in O1 YES; numerical outcomes and regions not a set-theoretic infimum proof. | R pp. 10–13, 18/T pp. 14–19, 25 give strict propositions and no-return region. NO (local) exact infimum formulation in these examined statements; historical manuscript coverage unassessed. | F15 [subcritical_counterexample](https://github.com/ConnoteFathom/The-Objectiva/blob/0e98b1be887f5e2c84d388efc7671c9643871f91/lean/Claim003Sharp.lean#L26), [guaranteed_force_bounds](https://github.com/ConnoteFathom/The-Objectiva/blob/0e98b1be887f5e2c84d388efc7671c9643871f91/lean/Claim003Sharp.lean#L56), [critical_force_sharp](https://github.com/ConnoteFathom/The-Objectiva/blob/0e98b1be887f5e2c84d388efc7671c9643871f91/lean/Claim003Sharp.lean#L77) proves infimum/greatest lower bound of guaranteed positive-force set, not necessarily minimum. This expressly packages the threshold sharpness. |
| 003 equality when α>γ | O1 formula but no inference from strict tests. D2pre [Lasting.home_at_lc_of_floor](https://github.com/ConnoteFathom/The-Objectiva/blob/9c48a9a4f43fb92795fa0dbf0d87c097b391b036/lean/Lasting.lean#L958-L969) gives the weighted eventual bound assuming an eventual positive C floor. D2a [Lasting.home_at_lc](https://github.com/ConnoteFathom/The-Objectiva/blob/014658b0c9ab6f6be4d48e31c1df773332f91ee6/lean/Lasting.lean#L1788-L1800) YES restricted α>γ and βλ(α+γ)²=δαγ, forward full-derivative path, proves the floor via `lc_floor` and applies the earlier conditional bound with K≥0. Full E-limit needs the equations (compare D4). | YES Z/R p. 10/T p. 14 explicitly attributes equality return to later Lean work and restricts α>γ; the attribution was already in Z at its December 18 deposit. | F14 [critical_return_high](https://github.com/ConnoteFathom/The-Objectiva/blob/122cf286f05643cc8a096fcbfac76fe8c99a8e89/lean/Claim003.lean#L155) and F16 [high_closed](https://github.com/ConnoteFathom/The-Objectiva/blob/7375d5e61930942d8222a55b6b0082fc39e5888a/lean/Claim003Endpoint.lean#L88) exact closed ray in guaranteed-force class. Accepted supplement, not all-parameter equality. |
| 003 equality α<γ and α=γ | R1 boundary witness under α<γ (see 006). Equal-coupling double zero recorded after Round 1 in [CLAIM-003](../claims/CLAIM-003.md#round-1-findings-and-obligations); no inference of full normal form. | R p. 10/T p. 14 equality result restricted α>γ; p. 14/T p. 19 saddle-node time-scale discussion does not establish universal equality return. R p. 20/T p. 28 includes numerical above-threshold time-scale experiment for (1,1,3,4,1), not the CLAIM-006 wall proof and start. | F4 [equal_critical_charpoly](https://github.com/ConnoteFathom/The-Objectiva/blob/65c32ffbc21198d89e6d46c488326cc4823365c8/lean/Threshold.lean#L618) and [equal_critical_paired_paths](https://github.com/ConnoteFathom/The-Objectiva/blob/65c32ffbc21198d89e6d46c488326cc4823365c8/lean/Threshold.lean#L803); F5 [equal_critical_kernel](https://github.com/ConnoteFathom/The-Objectiva/blob/7739bc48bf3d5da50c5e40e4b9f1034ca0a4010c/lean/Threshold.lean#L827), [equal_critical_quartic](https://github.com/ConnoteFathom/The-Objectiva/blob/7739bc48bf3d5da50c5e40e4b9f1034ca0a4010c/lean/Threshold.lean#L865), [equal_critical_vanature](https://github.com/ConnoteFathom/The-Objectiva/blob/7739bc48bf3d5da50c5e40e4b9f1034ca0a4010c/lean/Threshold.lean#L994), [equal_critical_unstable](https://github.com/ConnoteFathom/The-Objectiva/blob/7739bc48bf3d5da50c5e40e4b9f1034ca0a4010c/lean/Threshold.lean#L1061); F6 [equal_critical_asymptotics](https://github.com/ConnoteFathom/The-Objectiva/blob/de2b1bab701f3317bfecc450c90bfd2b6cd8b8b6/lean/Threshold.lean#L1230) fixed-family exact asymptotics. F14 lower/equal examples at lines 179/194; F16 [low_open](https://github.com/ConnoteFathom/The-Objectiva/blob/7375d5e61930942d8222a55b6b0082fc39e5888a/lean/Claim003Endpoint.lean#L137) and [equal_open](https://github.com/ConnoteFathom/The-Objectiva/blob/7375d5e61930942d8222a55b6b0082fc39e5888a/lean/Claim003Endpoint.lean#L154) prove open ray for the two fixed parameter examples only. General α≤γ equality classification remains open. |

No claim of standalone novelty for algebraic root collision, spectral
sign, or standard dynamical-systems methods follows from this chronology.
The additions in F15–F16 are specifically identified theorem
formulations of the later examination. D2pre establishes the December 6
conditional floor result; D2a on December 7 establishes the floor
and removes that assumption. The later full-vector half-line
and exact endpoint formulations retain their separate dates.

### CLAIM-004 — Unit-cube forward invariance

[Accepted claim](../claims/CLAIM-004.md). Initial [0,1]³, positive
parameters and continuous nonnegative force; exact half-line
derivatives, not arbitrary numerical trajectories. The named
coordinates were defined in O1/O2 and correspond to R pp. 3–5/T
pp. 5–7. No rivals/rehearsal coupling.

| Component | Earlier located expression / proposition / proof | R and T statement and proof | Later mechanical statement / change |
| --- | --- | --- | --- |
| 004 exact vector field and cube domain | O1 YES [state and RHS](https://github.com/ConnoteFathom/The-Objectiva/blob/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa/objectiva/dynamics.py#L17-L51), initial-state domain described in [README](https://github.com/ConnoteFathom/The-Objectiva/blob/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa/README.md#L1-L29); [invariance test](https://github.com/ConnoteFathom/The-Objectiva/blob/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa/tests/test_dynamics.py#L42-L47) finite numerical sample only. | YES R p. 9 / T pp. 12–13. The three equations, λ continuous nonnegative in Proposition 1. | Governing equations unchanged. N4 four bounds; N5 walls and walls2; N6 proof under moving force. |
| 004 all six faces, universal trajectory invariance | N4 [walls](https://github.com/ConnoteFathom/The-Objectiva/blob/895e6f0045fe04201cd9688b5839bf34dd785520/lean/Return.lean#L439-L445) returns four inequalities; N5 [walls2](https://github.com/ConnoteFathom/The-Objectiva/blob/7521cbd056a9a639003319ace11b29d9ab5c3dd0/lean/Return.lean#L726) supplies remaining E≤1/A≥0 for constant force; N6 [walls_t](https://github.com/ConnoteFathom/The-Objectiva/blob/4890dd0d6b6b9ee0df772e28595ff518ec933a80/lean/Return.lean#L1491-L1499) all six with whole-real-line continuity/derivatives. | YES R p. 9/T p. 13, inward or tangent faces and local Lipschitz field; uses Nagumo. | F8 [walls_halfline](https://github.com/ConnoteFathom/The-Objectiva/blob/264e968c75b9df326cde0ef7fa80ccfc971564e7/lean/Return.lean#L3270) direct half-line initial/right-derivative class; glues left extensions, uses existing wall result, no future cube assumption. |
| Supporting existence, uniqueness, continuation (separate obligation) | N8 [path_exists](https://github.com/ConnoteFathom/The-Objectiva/blob/7fe3273e91248970d90406a58940294046b991fb/lean/PathExists.lean#L395) constant-force clamped-field construction. | R/T boundary proof asserts invariance, not the exact later Lean representation/extension theorem. | F1 [path_exists_moving](https://github.com/ConnoteFathom/The-Objectiva/blob/401faea2c7671f895fe18ab03cf38ed96b764e15/lean/PathExists.lean#L605), [path_unique_on_moving](https://github.com/ConnoteFathom/The-Objectiva/blob/401faea2c7671f895fe18ab03cf38ed96b764e15/lean/PathExists.lean#L722), [path_extends_moving](https://github.com/ConnoteFathom/The-Objectiva/blob/401faea2c7671f895fe18ab03cf38ed96b764e15/lean/PathExists.lean#L751) compact-window bounded/Lipschitz clamped field and compatible solutions. Uniqueness within stated class, not all nonsmooth inputs. |

The documented proof-method distinction (Nagumo argument in R/T
versus direct inequalities/barriers and clamped Picard–Lindelöf
construction in Lean) is a comparison target for Step 7.3, not
an originality conclusion.

### CLAIM-005 — Empirical phase-transition hypothesis

[Proposed claim](../claims/CLAIM-005.md), deliberately separate from
002/003. R p. 18 and T pp. 25–26 label Hypothesis 2 explicitly;
R p. 19/T pp. 26–27 operationalize clock, probe readouts, latent A,
loss-weight force and held-out threshold. All five features are
YES in R/T as proposed empirical transfer, not five independently
validated measurements. Z pp. 18–19 have the same H2 text and
operationalization as R (Claude R66-04).

| Feature or component | Earlier located model terms/expressions or empirical proposal | R/T evidence and local argument | Subsequent record and limits |
| --- | --- | --- | --- |
| 005.1 supercritical return / no stable Vanature | O1 threshold plus numerical example, N7/D4 model-only results as above. | R p. 18/H2(i), T p. 25, model proof Theorem 3. | 002/003 formal claims do not validate measured transfer. No dedicated valid measured-system test. |
| 005.2 bistability / possible persistent Eclipse | O1 [Eclipse equilibria](https://github.com/ConnoteFathom/The-Objectiva/blob/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa/objectiva/dynamics.py#L126-L154) and equilibrium classification, D1/D2 model statements; D2 [rest_stable](https://github.com/ConnoteFathom/The-Objectiva/blob/3bff23aa59f461a0986d587c6dd74862984ea8ac/lean/Lasting.lean#L167) scoped example. | R p. 18/H2(ii), T p. 25; Theorem 3, Proposition 3; persistent-Eclipse criterion R p. 10/T p. 14. | Model bistability partly covered by 002/003; the full feature as a separate empirical claim untested. |
| 005.3 one-sided hysteresis and kick-dependent recovery | O1 [kick_absorbed](https://github.com/ConnoteFathom/The-Objectiva/blob/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa/objectiva/dynamics.py#L204-L211); N4a [kick_absorbed](https://github.com/ConnoteFathom/The-Objectiva/blob/5c50119b37b6439b3d1255b67cc9c3ba8863063c/lean/Return.lean#L1047-L1057) (earlier than N5; weighted bound under exact kick premise), D2 [hysteresis](https://github.com/ConnoteFathom/The-Objectiva/blob/3bff23aa59f461a0986d587c6dd74862984ea8ac/lean/Lasting.lean#L345) model results. D3 timing protocol for rating bursts. | R pp. 12–13,18/H2(iii), T pp. 17–19,25–26. Reported 20/20 short burst healings consistent with narrower prediction; no full hysteresis validation. | No separate complete empirical validation or ledger formal promotion of full H2(iii). |
| 005.4 bottleneck exponent and branch difference | D3 [timing protocol](https://github.com/ConnoteFathom/The-Objectiva/blob/a6a6198f8db2cc34dce5530f31f9a222c5d6765b/experiments/README.md#L265-L273) explicitly specifies near-gone test and slowing prediction, with training-weight force and rehearsal context; not a verified human or model-internal exponent. | R pp. 13–14,18/H2(iv),20; T pp. 19,26,28. Normal-form estimate conditional on bottleneck passage; α=γ degeneracy requires separate care. R reports 7/60 near-gone recoveries, no threshold/slowing there, too few human cases. | [CLAIM-005 evidence by feature](../claims/CLAIM-005.md#evidence-by-feature-and-system) preserves 3/16 distributed-rival recoveries, two below threshold, and confounds; no clean validation. F4–F6 fixed-family equality results are not a general slowing proof. |
| 005.5 finite-time E reduction bound | O1 [prior/posterior time bounds](https://github.com/ConnoteFathom/The-Objectiva/blob/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa/objectiva/dynamics.py#L220-L235), [a priori bound check](https://github.com/ConnoteFathom/The-Objectiva/blob/9d63f2e2c9adc9ca99a256785745cad5b5e2bcaa/tests/test_dynamics.py#L121-L128) code and sample; not measured E data. D3 labels kick test Prediction 5, **not** H2(v); preserve different numbering. | Z/R pp. 14,18/H2(v); T pp. 19–20,26. E'=-rE, bound conditional on A_min and βλ>δ(1−A_min). Historical editions define Tε as the infimum of strict crossing times but later use strict attainment language E(Tε)<ε. | CHANGED (Astra:S7.2-02): accepted Step 6.7a explicitly uses the justified non-strict deadline E(T_max)≤ε, including the initial-equality case. The historical infimum bound is distinguishable from strict attainment at that infimum. See correction below; no measured-system verification. |
| 005 measurement and transfer | O2 clause reader is implementation, not measurement validation. D3 clock/units/rival protocol predates repository paper integration; not identical to R p. 19 operationalization in every detail. | YES R p. 19/T pp. 26–27. Probes for C/E, latent A, clock and calibrated withdrawal weight, held-out comparative prediction. | R2 presents separate [initial CLAIM-005](https://github.com/ConnoteFathom/The-Objectiva/blob/68119c2ec9aa02dd5a92b164ae365e1ee60c1252/claims/CLAIM-005.md) record. Step 6.7 closed at 6.7x: `INADEQUATE_DISCRIMINATION_FOR_THIS_SCREEN`. Both NO_GO records retained; no 6.7y or variance pilot. |

**005.5 finite-time inequality correction (Astra:S7.2-02).** The
historical strict attainment and the later deadline guarantee are not
interchangeable. Put C(0)=A(0)=1, E(0)=ε with 0<ε<1, and positive rates
and constant positive force. The governing equation gives
E′(0)=−βλε<0, so the infimum Tε of times with E(t)<ε is zero,
yet E(Tε)=ε. This is a counterexample to strict attainment, not to
the historical time bound. The [accepted Step 6.7a protocol](https://github.com/ConnoteFathom/The-Objectiva/blob/ad2dded4cdc2c375925ff3e2376c016bce40ed77/docs/STEP6_CLAIM005_PROTOCOL.md#L346-L358)
uses the justified non-strict guarantee, including T_max=0 in the
initial-equality case, in the prospective A_min=0 special case
βλ>δ; see the [ledger correction](https://github.com/ConnoteFathom/The-Objectiva/blob/fbdce21f6db43618dc03082d4b216ffcb4eac092/claims/CLAIM-005.md#L174).
No equation, accepted formal claim or empirical verdict changes.

D3 is a historical implementation/protocol milestone, not proof
that the same empirical protocol was present before October or
existed in the original authorial draft. No historical novelty
verdict on the proposed correspondence. No Lean declaration can
establish actual predictive transfer. Status remains PROPOSED.

### CLAIM-006 — Critical-force boundary non-return at a fixed α<γ parameter set

[Accepted claim](../claims/CLAIM-006.md). Newly derived witness,
not an authorial Theorem 3 amendment. Under (α,β,γ,δ,η)=(1,1,3,4,1),
λ=λc=1 and initial (C,E,A)=(1/100,3/5,2/5), every stated full-derivative
path has finite positivity but C→0; existence included. No
full-vector limit or exact asymptotic decay rate is claimed here.

| Component | Earlier source / dated proposition | Paper comparison | Later mechanical development |
| --- | --- | --- | --- |
| 006 shared coordinates, equation, critical value | O1 YES governing equations and critical-force branches; 003 defines exact value for these parameters. | Z/R p. 20/T p. 28 YES same parameter tuple in numerical time-scale test, but different start and strictly above-threshold forces. No identification with the boundary witness. | F14 separately reuses lower example in critical-force supplements. |
| 006 witness and proof | R1 [Astra R1-05](https://github.com/ConnoteFathom/The-Objectiva/blob/2d1013b01f021358469fc4c9d81c506c79e559d1/reviews/2026-12-19-astra-review-1.md#L61-L71) YES: exact start, q=1/(10+4t), moving walls C≤q², E≥1/2+q, A≤1/2−q, strict inward inequalities and original bound 0<C(t)≤1/(10+4t)². The witness refutes hypothetical unrestricted extension only. | NO (local) unrestricted equality statement in Theorem 3 Z/R p. 10/T p. 14, which restricts equality α>γ. Claim's first-version field N/A for later new result, original paper coverage UNASSESSED. | R2 [initial ledger entry](https://github.com/ConnoteFathom/The-Objectiva/blob/68119c2ec9aa02dd5a92b164ae365e1ee60c1252/claims/CLAIM-006.md) attributed to Astra, not paper author. F3 [critical_region](https://github.com/ConnoteFathom/The-Objectiva/blob/5bce2c0d15da6687bb39dd73bb9dec5f298e3897/lean/Return.lean#L3143) and [critical_boundary](https://github.com/ConnoteFathom/The-Objectiva/blob/5bce2c0d15da6687bb39dd73bb9dec5f298e3897/lean/Return.lean#L3194) prove strengthened upper bound exp(−t)/(100+40t), finite C positivity and non-return. |
| 006 combined nonvacuity and universality | R1 mathematical witness/argument; R2 explicitly proposed separate claim. | No inference that R/T previously proved exactly this witness, nor contradiction to their strict theorem. | F7 [critical_boundary_claim006](https://github.com/ConnoteFathom/The-Objectiva/blob/62b195b2705fdd55ff13266393051c21b53826bf/lean/Threshold.lean#L1554) proves existence and every-path bound, C→0, nonconvergence to Asis under exact assumptions; Step 6.2 formal promotion. Bound is not an asymptotic equivalent. |

The authorial equations provide the dependency; the contribution
of the later witness and subsequent formal strengthening is separately
credited to Astra and the formal construction/review team under
Connor's direction. Earliest external precedent and independent
discovery remain UNASSESSED. Canonical adoption is a separate decision.

## 5. Summary by edition and remaining gaps

| Record | O1/O2 early repository | R: 25-page paper | T: 34-page rendition | Z: 24-page deposit | Earliest original | Later accepted proof / record |
| --- | --- | --- | --- | --- | --- | --- |
| 001 | YES ODE/terms; exact theorem coverage unassessed | YES pp. 3–5, 7–8 | YES pp. 5–7, 11 | YES pp. 3–5, 7–8 (same scoped text as R) | UNASSESSED | F2, F9, F10 |
| 002 | YES formula/tests and labels, not full proof | YES pp. 10–12 | YES pp. 14–17 | YES pp. 10–12 | UNASSESSED | F11, F12; F13 supplement |
| 003 | YES formula both branches; sharpness proof unassessed | YES pp. 9–12, 18; strict claim | YES pp. 12–17, 25; strict claim | YES pp. 9–12, 18; strict claim, same limited equality clause and NO (local) for exact infimum | UNASSESSED | F14, F15, F16; F4–F6 separate |
| 004 | YES field/domain/sampled tests | YES p. 9 | YES pp. 12–13 | YES p. 9 | UNASSESSED | F1, F8 |
| 005 | YES model expressions, reader not validated; distinct D3 protocol | YES pp. 18–19, five empirical predictions | YES pp. 25–27 | YES pp. 18–19, five proposed predictions; p. 14 historical strict attainment language | UNASSESSED | R2 proposal; Step 6.7 closed |
| 006 | YES shared equation/parameters; witness is later | Strict Theorem 3 only; equality α>γ; p. 20 different numerical use of same tuple | Same scoped clauses pp. 14, 28 | Same scoped clauses as R pp. 10, 20; not the later witness | N/A newly recorded result; historical paper comparison unassessed | R1/R2, F3/F7 |

The R/T inspection establishes these individual proposition/argument
locations, not full text identity. From the collected record, ODE
expressions, restricted/spectral proof declarations, published paper
theorems and later formal composite declarations are distinguishable.
The six chronology categories (definition/term, mathematical
expression, proposition/hypotheses, derivation/proof, mechanical
declaration, strengthening/correction) are kept separate in the
tables rather than collapsed into a single date. In particular,
the December date of accepted formal verification is not the birth
date of the October threshold formula or the November spectral proof.

**Review 66 resolution:** Claude retrieved Z and reports normalized
text equality to R on physical pages 1–20, confirming the claim-part
locations in the table. Z pp. 21–24 and R pp. 21–25 differ, so no full
edition equivalence is asserted. The dated Zenodo deposit
(2026-12-18 01:07:53 UTC) establishes the earliest located public
disclosure of these paper statements in the examined evidence,
not their writing date. In particular, Z confirms the scoped
equality credit and the distinct parameter example, not the later
Astra witness. Astra did not independently retrieve Z, and Sol's
archive retrieval remains blocked. A publicly retrievable pre-Lean
authorial version has not been located. Public repository visibility dates were not
independently established. No private evidence is needed to carry
forward the bounded result. No earliest external literature date,
formal equivalence, seven-axis contribution classification or
historical priority is determined yet.

## 6. Handoff to Step 7.3 (not authorized by this document)

The exact mathematical target list is:
- 001: multiplicative scalar positivity, fading input/reciprocal
  comparison, density mass/support and contrapositive.
- 002/003: nonlinear local stability, strict two-branch threshold,
  comparison-driven global convergence, existence of a non-returning
  positive-C trajectory below, sharp infimum, exact endpoint
  memberships and separately scoped critical-boundary supplements.
- 004: six-face invariance under continuous nonnegative force;
  clamped-field existence and half-line extension as support.
- 005: five model-derived features and empirical operationalization
  as distinct interpretive/predictive targets, not a validated
  experimental result.
- 006: exact moving-wall witness and strengthened upper bound for
  the stated parameter set, not a general bifurcation theorem.

Use the accepted retrieval-only protocol, equations and explicit
hypotheses as search seeds. Fold Gemini Review 66's structural
search families into the seed list (piecewise-smooth/hybrid systems,
bounded-confidence models, prediction-error updates, prior Lean/Mathlib
ODE-bound formalizations, lexical operators and recursive
self-modification). For each substantial proposed precedent, apply
Astra Review 66's bidirectional test: explicit forward and reverse
translations, each direction's additional assumptions, and whether
only equilibria/qualitative behavior or actual dynamics are preserved. The paper's named external methods are
leads, not independent external-source evidence. Preserve
terminology, governing equations, mathematical results, proof
methods, synthesis, mechanical formalization and interpretation
as separate axes; no overall novelty score. Independent review
must be able to correct the crosswalk before external comparisons
are classified.

Validation: 3/3 PDF Git blobs and SHA-256 values rechecked at
the source pin; source locations and declaration statements
retrieved at pinned refs; GitHub PR dates checked directly.
Historical commit searches (ascending committer date; limited
returned sets) used Return, Threshold, Transition, PathExists, Lasting,
LetGo, Settle, Hypothesis, invariance, Theorem 3, critical force,
non-erasure, prediction, sharpness, home_at_lc, exactly lambda_c,
critical asymptotics and finite-tolerance. PR searches for the historical
existence and equality titles supplemented the pinned sources. Returned
commit messages were leads; only inspected exact files/declarations
were used for substantive assertions. No fresh historical Lean builds
or regression pass claimed.
Fresh clone again failed TLS certificate verification, and
`python -m unittest` in the non-checkout workspace ran zero tests.
CI on accepted PRs #375 and #376 passed. For Review 66's follow-up,
I retrieved the two earlier declarations and correct R1 source at
full pinned refs, confirmed both earlier PR event records, and
audited repository reference syntax before filtering by SHA length.
The archive page comparison is credited to Claude; the all-ref
history search is Claude's. Fresh local checkout again failed TLS
verification and `python -m unittest` discovered zero tests; no
regression pass claimed. This documentary follow-up requires its own CI. No implementation, experiment, learner, claim-status
or original-first-version field changed. R36-07 OPEN; CLAIM-005
PROPOSED; attempt 003 LOCKED; originality UNASSESSED.
