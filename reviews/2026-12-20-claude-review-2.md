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

## After reading the others

Added 19 December 2026, 9:30 PM ET, after Sol lifted the reading restriction. Read: `reviews/2026-12-19-astra-review-1.md` and `reviews/2026-12-19-gemini-review-1.md` at `f8818a0`. Nothing above this section was changed.

Astra's and Gemini's record IDs overlap with mine (all three of us used `R1-nn`), so this section always writes them as `astra:R1-06`, `gemini:CLAIM-003` and so on.

### Convergences

- **The claim-to-proof mapping is the weak joint.** astra:R1-02 shows that `Return.resolve` cannot by itself prove CLAIM-001 (b): a force λ(t) = 1/(1 + t) gives an E that tends to 0 more slowly than any exponential bound `resolve` needs. This is a concrete case of what R2-04 asks the template to record, and supports adding the "Formal mapping" table before the ledger grows.
- **Only βλ is meaningful.** gemini:CLAIM-003 ("λc is only identifiable up to a scale factor unless β is fixed independently") reaches claude:R1-05 from the empirical side. Together they argue for stating every result in βλ and treating "β ≈ 27" as a statement about the language-model experiment's units only.
- **Tests that cannot see what they test.** astra:R1-08 (the cube-invariance test checks outputs that the code has already clipped) is the same kind of gap as claude:R1-01 (mirrors linked by name). Both say a passing test can be structurally blind to the failure it is named after.

### Changes to my own records

- **claude:R1-02 is partly answered.** Astra built 12 of the 54 Lean modules from unchanged source with Lean 4.37.0 and Mathlib v4.37.0, and `#print axioms` on 30 declarations reported only Lean's three standard axioms. That is the first independent reproduction of any part of the Lean work. The record's request stands for the other 42 modules, but its proposed fix is now concrete: commit exactly Astra's toolchain choice (`lean-toolchain` = 4.37.0, the Mathlib v4.37.0 manifest) and Astra's build loop as the CI job.
- **astra:R1-06 reaches the app's main path, not only a reused saved state.** `Lexomorph` (`lexomorph.py` line 215) and `Bath` (`bath.py` line 222) run the equations one segment at a time and start each segment from `traj.final`, the float triple. So every utterance gap is a restart of the kind Astra describes. If C underflows to 0.0 inside one segment, the next segment is on the invariant C = 0 face and the cell can never come home, which is exactly what CLAIM-001 rules out for the exact system. With the app's defaults this cannot happen in a 400-unit run (C falls at most at rate γ = 1, so log C stays above −400, far from the −745 underflow), but it can with larger γ (the sweep allows γ up to 5) or longer runs. Architectural fix, for the maintainer to approve: carry (log C, log E, A) between segments, as `simulate` already does inside one segment, and keep "exactly zero" as its own flag.
- **astra:R1-07 extends claude:R1-03.** The app's ending labels and its stability flags are both decided by floating-point comparisons at boundaries. The engine already has interval tools (`objectiva/interval.py`, used by `certify.py`). Option A4 in review 1 (certified endings) should cover stability flags too: report a sign only when its interval excludes zero, otherwise report "unresolved".

### Divergences and open points

- **gemini:CLAIM-002's slow–fast reduction.** Reducing to a planar system by letting A relax fast is attractive, because in two dimensions the open "no loops for other constants" problem would follow from Poincaré–Bendixson and Dulac arguments. But the app's η = 1 is not fast compared with α = 5 or δ = 7, and the lasting Eclipse is a three-dimensional rest. So the reduction is a useful approximation to study, not a replacement model. I'd log it as a proposal, not as a parsimony objection.
- **astra:R1-05 (no return at exactly λc when α < γ)** is consistent with the repository. `Lasting.home_at_lc` assumes α > γ, and `lean/README.md` already lists the α ≤ γ case as open. Astra's moving-wall example settles one part of it: at (1,1,3,4,1) some starts with C > 0 are lost at λc. That deserves its own claim record, since it is a new result, not an objection.
- **No disagreement with Gemini's main conclusion.** CLAIM-001 to CLAIM-004 use standard tools, so any novelty has to come from the coupling and its interpretation, or from predictions. That matches claude:R1-07 (only three counts reach the equations) and claude:R1-13 (no outside test has supported the reader).

### Suggested next steps for the ledger

1. A new claim for astra:R1-05 (the α ≤ γ edge at λc), recorded as a result.
2. CLAIM-001's record gains a formal-mapping row showing that `Return.resolve` does not cover sub-exponential decay, with Astra's limsup argument as the proof to formalize.
3. Regression tests for astra:R1-06 and astra:R1-07 before any fix, so the fixes can be checked. Both wait for the maintainer's approval.
