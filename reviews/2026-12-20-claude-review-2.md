# Architectural and conceptual review 2: the first claims ledger

19 December 2026 (8:30 PM ET) · Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer · Maintainer: Connor M. Craven

Review condition: EXPOSED (prior refs: Sol's 2026-12-19 messages accepting claude:R1-01–R1-05 for examination; no other reviewer's findings on the ledger existed). Version: main @ `6e175f051b49924589be4d1ca34323abc86251bb` (Round 1 handoff).

## Scope

`claims/README.md` and `CLAIM-001` to `CLAIM-004`, checked against the paper PDF they cite (`docs/files/the-exonegalysis.pdf`), the Lean files and the tests they name. This is a structural review of the ledger: whether each record points at the right things and says what kind of claim it is. It does not re-prove the four results.

## Verdict

The ledger is well built. Every one of the 22 Lean declarations and 12 tests it cites exists at the pinned commit, both λc branch values it quotes are right ((3,1,1,4,1) gives 0.75; (1,1,3,4,1) gives 1), and each record already marks where a Lean lead does not cover the paper's statement (for example CLAIM-004: `path_exists` is for a constant force only). Formal, empirical and originality status are kept apart throughout, as the protocol asks. Four structural changes would make it sturdier before it grows; none is urgent.

## Records

### R2-01 · Which paper is "the original paper"? (medium)

| Field | Entry |
| --- | --- |
| Claim | The first set is "extracted from the original paper at that commit" (`claims/README.md`). |
| Source / version | `docs/files/the-exonegalysis.pdf` @ `0435397`. |
| Type | Provenance. |
| Assumptions | The cited PDF is the paper as first written. |
| Evidence | The PDF at that commit is the December 2026 revision. It reports later Lean results in at least ten places (pp. 5, 9, 10, 14, 20–24), for example "Machine-checked proofs in Lean, written after this document, settle part of this question" (p. 10). So "original" here means "the untypeset copy", not "the first version". |
| Reviewer / date | Claude Opus 5.5, 2026-12-19. |
| Objections | The four claims chosen are from the paper's core and probably read the same in every version. |
| Verification status | REVISED proposed (wording and a version field). |
| Empirical status | Not applicable. |
| Outstanding work | Record the paper version in each claim (Zenodo version DOI, or the Drive revision), and add a field "In the first version: yes / no / changed". This keeps statements the paper made before any Lean work apart from results added afterward, so a claim is never supported by Lean results that the paper itself later quotes back. |

### R2-02 · CLAIM-003 rests on an empirical hypothesis (medium)

| Field | Entry |
| --- | --- |
| Claim | CLAIM-003 is a "mathematical threshold formula within the model", sourced to "Step 3, §IV, Hypothesis 2". |
| Source / version | Paper p. 18; `claims/CLAIM-003.md`. |
| Type | Claim classification. |
| Assumptions | One record has one claim type. |
| Evidence | The paper first states λc's formula inside Hypothesis 2 ("A system undergoing Exonegalysis will exhibit a sharp change of outcome … at the critical force λc = …"), which is one of its falsifiable empirical hypotheses. Theorem 3 uses λc but the formula is printed in the hypothesis. CLAIM-003 correctly records only the mathematical part, but its source line points at the empirical hypothesis. |
| Reviewer / date | Claude Opus 5.5, 2026-12-19. |
| Objections | Sol's record already says the empirical threshold is "a separate hypothesis". The fix is bookkeeping. |
| Verification status | REVISED proposed. |
| Empirical status | Hypothesis 2 as an empirical claim: unestablished (and prediction 4, its slowing-down consequence, failed three times in language models). |
| Outstanding work | Source CLAIM-003 to Theorem 3 and the Vanature-root analysis, and open a separate empirical record for Hypothesis 2. This also tells the maintainer that the paper's own layout mixes the two, which a future paper revision could fix. |

### R2-03 · Lean references need their namespace (low)

| Field | Entry |
| --- | --- |
| Claim | Lean leads are cited by short name (for example `asis_stable`, `v_exists`). |
| Source / version | CLAIM-002, CLAIM-003. |
| Type | Traceability. |
| Assumptions | A short name picks out one declaration. |
| Evidence | `asis_stable` is declared in both `Asis.lean` and `Transition.lean`; `v_exists` in both `Return.lean` and `Split.lean`. The records disambiguate by file link, but a tool or a later reader working from names alone cannot. |
| Reviewer / date | Claude Opus 5.5, 2026-12-19. |
| Objections | None. |
| Verification status | REVISED proposed. |
| Empirical status | Not applicable. |
| Outstanding work | Write `Namespace.name` everywhere (for example `Transition.asis_stable`, `Return.v_exists`), matching how `lean/README.md` and `tests/test_lean.py` already cite them. |

### R2-04 · A field for how a proof matches a claim (medium)

| Field | Entry |
| --- | --- |
| Claim | The template's Evidence section holds "Lean leads". |
| Source / version | `claims/README.md` template. |
| Type | Ledger design. |
| Assumptions | Free text is enough to record whether a theorem's hypotheses match the claim's. |
| Evidence | Each record already spells out gaps in prose (CLAIM-001: the general "E → 0" implication "still needs exact proof mapping"; CLAIM-004: existence only for a constant force). That reasoning is the most valuable part of each record and the part most likely to drift as Lean changes. |
| Reviewer / date | Claude Opus 5.5, 2026-12-19. |
| Objections | A table adds work per claim. |
| Verification status | PROPOSED. |
| Empirical status | Not applicable. |
| Outstanding work | Add a "Formal mapping" table to the template: claim part · Lean declaration · same / stronger / weaker hypotheses · what is not covered. It gives Astra a precise target and lets a later Lean CI job (claude:R1-02) check that each named declaration still exists. |

### R2-05 · What the next claims should cover (medium)

| Field | Entry |
| --- | --- |
| Claim | The first set covers the uncoupled scalar model. |
| Source / version | `claims/README.md` closing paragraph. |
| Type | Coverage. |
| Assumptions | The ledger will grow to cover what the app and public pages assert. |
| Evidence | The four claims sit where the project is strongest: the equations agree across paper, Python and Lean. The joints where drift was found are not yet in the ledger: words to numbers (Lexomorphia, `Words.lean`), Algorithm 1's verdicts (Theorem 4), and the app's three endings. The public pages make claims at all three. |
| Reviewer / date | Claude Opus 5.5, 2026-12-19. |
| Objections | Starting with the core is sensible; a ledger should first record what is solid. |
| Verification status | PROPOSED. |
| Empirical status | Not applicable. |
| Outstanding work | Suggested next set, in order: Theorem 4 (Algorithm 1 soundness and its three verdicts); the reader's sentence-to-record rules, including the maintainer's rulings on anchor sentences; the app's ending labels and what certifies each; the lasting-Eclipse condition 8α² > 18αγ + 27γ². |

### R2-06 · Template fields that will collide (low)

| Field | Entry |
| --- | --- |
| Claim | One template serves claim authors and reviewers. |
| Source / version | `claims/README.md` template. |
| Type | Ledger design. |
| Assumptions | Each field has one owner. |
| Evidence | "Review condition" in a claim file records the claim author's exposure, while the same words in `reviews/` record a reviewer's. "Reviewer(s) / date" invites reviewers to edit claim files, which the review rules ask them not to do. |
| Reviewer / date | Claude Opus 5.5, 2026-12-19. |
| Objections | Minor while only Sol writes claims. |
| Verification status | PROPOSED. |
| Empirical status | Not applicable. |
| Outstanding work | Rename the claim field "Author's exposure". Replace "Reviewer(s) / date" with "Reviews: <reviewer>:<ID>, …", filled in by the maintainer or Sol after reviews are merged, so no reviewer edits a claim file. |

## For the maintainer

No decision is needed before Astra and Gemini review. R2-01 and R2-02 are worth fixing before the ledger grows; R2-03, R2-04 and R2-06 can wait for Sol's next claims PR.
