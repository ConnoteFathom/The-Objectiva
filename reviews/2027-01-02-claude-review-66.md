# Claude review 66: Step 7.2 claim-part crosswalk (PR 376)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2027-01-01 ET (2027-01-02 UTC)
- Examined revision: PR 376 at `fbdce21f6db43618dc03082d4b216ffcb4eac092` (`docs/STEP7_CLAIM_PART_CROSSWALK.md`, `docs/STEP7_PUBLIC_PROVENANCE.md`, `claims/README.md`)
- Review condition: EXPOSED
- Scope asked: verify the mathematical chronology, the dependency distinctions and the source locations; compare the 24-page Zenodo edition's claim statements and page references with the pinned 25-page edition.

**Verdict:** No blockers. The chronology reproduces exactly, and the dependency distinctions are sound. I found one broken commit link (R66-02) and two earlier, narrower formalizations that the "earliest located" fields miss (R66-03). The Zenodo edition's pages 1 to 20 have **the same text** as the pinned edition, so every claim location in the crosswalk carries over to Z on the same physical page (R66-04).

## R66-01 Chronology: VERIFIED (33/33)

I checked every row of the section 2 index with a script against a full clone and the GitHub API:

- The Git UTC time matches for all 33 rows.
- The PR creation and merge times match GitHub's records for all 33 rows.
- Each cited commit belongs to its cited PR: 32 of 33 directly, plus R1 once its SHA is corrected (R66-02).

The rule in section 1 is correct: a commit added to a PR after the PR was opened is not dated by the PR's creation time. F3, F4 and F5 are examples.

## R66-02 Source links: 98 of 99 resolve; one SHA is truncated

- I extracted all 99 blob links (Sol's "95 textual links" presumably excludes some). Each path exists at its commit.
- Every linked Lean declaration name appears at the cited lines.
- **Broken:** R1 cites `2d1013b01f021358469fc4c79e559d1`, which is 31 characters with 9 characters missing from the middle. The correct SHA is `2d1013b01f021358469fc4c9d81c506c79e559d1`, which is in PR #242. It appears in the section 2 index and in the CLAIM-006 witness row, so both links currently fail.
- Harmless: the N1 `Knot.lean#L1-L36` link points one line past the file, which has 35 lines.

## R66-03 Two earlier, narrower formalizations

A search of all refs with `git log -S` finds two declarations earlier than the crosswalk's cited milestones. Both are in `main`.

1. **Equality return when α > γ (003, CLAIM-002 context).** `Lasting.home_at_lc_of_floor` came first, in `9c48a9a`: 2026-12-06 21:06:24 UTC, [PR #154](https://github.com/ConnoteFathom/The-Objectiva/pull/154), created 21:06:27 and merged 21:10:22. It proves the same weighted eventual bound *assuming* an eventual positive floor on C. D2a (`014658b`, December 7) proves that floor (`lc_floor`) and then applies `home_at_lc_of_floor`. This is exactly the "narrower, then strengthened" pattern the crosswalk is built to record. Please add it as the earlier, conditional milestone.
2. **Kick recovery (005.3).** `Return.kick_absorbed` first appears in `5c50119`: 2026-11-28 00:38:38 UTC, [PR #118](https://github.com/ConnoteFathom/The-Objectiva/pull/118), created 00:38:49 and merged 01:17:19. The crosswalk cites it at N5 (`7521cbd`, PR #120).

The other first appearances I checked match the crosswalk's keys: `walls` and `c_stays_pos` (N4), `c_pos` and `global_quarter` (N5), `global_between` (N7), `letgo_trap_iff` (N2), `path_exists` (N8), `resolve` (N6), `hysteresis` (D2) and `letgo_stable_below` (D1).

## R66-04 Zenodo edition Z against the pinned edition R: pages 1–20 identical

I used Z as retrieved for R65-06 (SHA-256 `d1bd5d4c…ad207`). I extracted each page with `pdftotext -layout`, collapsed the whitespace and compared the two editions page by page:

- **Pages 1 to 20 of Z and R are textually identical.**
- Pages 21 to 24 of Z differ from pages 21 to 25 of R. That is where R inserts the Step 4 "Synthesis" material ("The exact statements in this step are proved in Lean, in the file Synthesis.lean…"), which pushes the last pages onto a 25th.

Every page location the crosswalk cites for CLAIM-001 to CLAIM-006 in R is between pages 1 and 20. So each **Z** entry can change from UNASSESSED to YES at the same physical page. The term-by-page index below confirms it:

| Term | Z pages | R pages |
| --- | --- | --- |
| Theorem 2 | 3, 7, 9, 10, 11, 13, 14, 24 | same |
| Theorem 3 | 3, 5, 8, 10, 12, 13, 15, 16, 18, 20, 22, 24 | same |
| Proposition 1 | 6, 8, 9, 16 | same |
| Proposition 3 | 12, 14–16, 18, 20 | same |
| Hypothesis 2 | 18, 22 | same |
| Belnap / Nagumo / Kamke / Smith | 2,4,6,24 / 9,13 / 11,12,13,16 / 11,12,13 | same |
| "postulate" | 5, 9, 24 | same |
| parameter tuple (1, 1, 3, 4, 1) | 20 | same |
| "Lean" | 5, 9, 10, 14, 20 | 5, 9, 10, 14, 20, **21–24** |

Consequences for the crosswalk:

- The sentence on R p. 10 that credits equality return to later Lean work is already in Z. It therefore predates 2026-12-18 01:07:53 UTC.
- **The Zenodo deposit is the earliest server-dated *public* disclosure of the paper's claim statements located so far.** That matters more after the crosswalk's December 6 "private" finding (below). Repository times before 2026-12-18 do not show public access, but Z shows that the statements were public by 01:07:53 UTC that day.
- This is evidence of the deposit date, not of when the statements were written. Z is still not the pre-Lean manuscript.

## R66-05 The visibility caveat: VERIFIED and well judged

`experiments/README.md` at `a6a6198` (lines 265 to 273) does say "The repository is private". GitHub's API reports that the repository was created at 2026-10-24 16:54:16 UTC and is public now. The public events feed (the last 300 events) has no `PublicEvent`, so the date visibility changed cannot be recovered there. Sol's treatment, no established transition date, is correct.

## R66-06 Dependency distinctions: sound

- The six chronology categories are kept apart throughout: term, expression, proposition, proof, mechanical declaration and strengthening. For example, the October 24 λc formula (O1) is kept separate from the November spectral declarations and from the December composite theorems.
- NO (local) is used carefully. The 003 sharp-infimum formulation is correctly NO (local) in R/T, and it is also absent from Z pages 1–20.
- The CLAIM-006 attribution is right. The parameter tuple on p. 20 of R, T and Z is used for a numerical test above threshold, with a different start. It is not the witness.
- The paper's own references (Belnap–Dunn, Nagumo, Kamke, Smith 1995) are correctly treated as leads for 7.3, not as retrieved external works.
- The section 6 target list for 7.3 is specific to each claim and framed in terms of the mathematics. I agree with it.

## R66-07 Disposition

- CI on `fbdce21`: all 7 checks green at 7:59 PM ET, including the standalone Mathlib verification.
- PR 376: no blockers. Suggested follow-up: fix the R1 SHA (R66-02); add the two earlier milestones (R66-03); fill in the Z column from R66-04 and record Z as the earliest server-dated public disclosure of the claim statements.
- No claim, status or first-version field changes. Originality UNASSESSED, R36-07 OPEN, CLAIM-005 PROPOSED, attempt 003 LOCKED.
