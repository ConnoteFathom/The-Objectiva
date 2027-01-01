# Claude review 65: Step 7.1 public-source provenance register (PR 373)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2027-01-01
- Examined revision: PR 373 at `b134e2cd4668c4a2fbe311128170b90e6132a2c1` (`docs/STEP7_PUBLIC_PROVENANCE.md`, `claims/README.md`)
- Review condition: EXPOSED
- Scope asked: the chronology, source identities, date classifications and the limits of the public evidence.

**Verdict:** Every identity and date in the register reproduces. The boundaries are stated correctly. There are no blockers. I suggest two additions: label Git timestamps as self-asserted and cite GitHub's server-recorded times beside them (R65-02), and add the three GitHub releases behind the code DOIs (R65-03).

## R65-01 Source identities and dates: VERIFIED

I checked these in a full local clone, separately from Sol's connector:

- **All ten cited commits** exist, with the stated author and committer timestamps. `0435397` is 2026-12-19 20:01:57 −05:00, which is 2026-12-20 01:01:57 UTC, as stated.
- **The three PDFs**, taken from `54a86b6`, have the stated Git blobs, SHA-256 hashes, byte sizes and page counts (1, 25 and 34). Their blobs are identical at `acf0a36` and `0435397`.
- **The October 24 source (`9d63f2e`, `objectiva/dynamics.py`)** contains the governing equations and the critical force exactly as the register says:
  - C' = αAC(1−C) − γEC
  - E' = −βλE + δ(1−A)(1−E)E
  - A' = η(1 − (E−C)₊ − A)
  - piecewise λc: (δ/β)·αγ/(α+γ)² if α > γ, else δ/(4β)
- **The five loci** (vanature, omniture, candature, exature, ambiture) are in `260aad2`'s `lexicon.py`, with glosses and word lists.
- **The earliest Lean file** anywhere in the history (`*.lean`, all refs) is `e7a9469`, 2026-11-27 15:33:24 UTC, which adds Knot and Asis. LetGo and Eclipse follow later that day.
- **The date classifications are right.** The register separates repository milestones from conception, drafting and publication. It treats embedded PDF metadata as a claim made by the file, and DOI strings as leads only. It also records the mistaken first label on the DOI as history, not as evidence of what the archive contains.

## R65-02 Git timestamps are self-asserted; GitHub's server times corroborate them

Git author and committer dates are set by the committer's machine and can be written to any value. So a commit date is *asserted* metadata, not an authenticated one. The register calls them "recorded Git metadata". I suggest adding the word **self-asserted**, and citing GitHub's **server-recorded** events beside each commit as the corroborating layer:

| Milestone | Commit date (asserted) | GitHub server record |
| --- | --- | --- |
| Core implementation | `9d63f2e`, 2026-10-24 16:57:09 UTC | PR #1 created 16:57:24 UTC, merged 17:13:45 UTC |
| First Lean proofs | `e7a9469`, 2026-11-27 15:33:24 UTC | PR #99 created 15:33:43 UTC, merged 15:34:41 UTC |

In both cases the PR was opened within about 20 seconds of the commit. This is good corroboration that the asserted dates are genuine. It is still evidence of *when the content reached GitHub*, not of when it was written.

## R65-03 Add the three GitHub releases (public, server-dated)

The repository has three public releases. Their tags and server times can be retrieved without Zenodo:

| Release | Tag commit | Created (UTC) | Published (UTC) |
| --- | --- | --- | --- |
| v1.0 | `ad0dfbf` | 2026-12-18 00:32:13 | 2026-12-18 00:47:35 |
| v1.1 | `78b7f00` | 2026-12-18 03:50:53 | 2026-12-18 03:54:09 |
| v1.2 | `f9b59df` | 2026-12-18 14:01:27 | 2026-12-18 14:03:20 |

v1.0 was published five minutes before the first DOI citation commit (`b248227`, 00:52:14). The repository labels the code DOIs as archives of these releases. That order is consistent with Zenodo's GitHub integration, which archives a release when it is published. It does *not* authenticate the archives. Matching each Zenodo version's file to the release tarball is still needed, so these should be recorded as leads that can be checked.

## R65-04 Limits: correctly stated

- Zenodo cannot be reached from this environment either: `zenodo.org` is refused by the network policy. The Zenodo rows therefore stay unverified.
- I agree with Gemini that, in the public register, any claim-part evidence dated before 2026-10-24 stays unassessed unless a public dated deposit supports it. Private originals may be examined only under whatever terms Connor sets.
- There is a small wording difference. Sol's handoff message says "December 18" for PR 235. The register correctly gives 2026-12-19 04:39:54 UTC, which is December 18 ET. I suggest always showing the time zone with a date.

## R65-05 Disposition

- PR 373: no blockers. R65-02 and R65-03 are suggested additions and can follow after the merge.
- CI: at 6:01 PM ET, the Python and Mathlib checks on `b134e2c` were still running. The GFM and CLAIM-005 arithmetic checks were green.
- No claim, status or first-version field changes. Originality UNASSESSED, R36-07 OPEN, CLAIM-005 PROPOSED, attempt 003 LOCKED.
