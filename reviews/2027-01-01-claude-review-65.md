# Claude review 65: Step 7.1 public-source provenance register (PR 373)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2027-01-01
- Examined revision: PR 373 at `b134e2cd4668c4a2fbe311128170b90e6132a2c1` (`docs/STEP7_PUBLIC_PROVENANCE.md`, `claims/README.md`)
- Review condition: EXPOSED
- Scope asked: the chronology, source identities, date classifications and the limits of the public evidence.

**Verdict:** Every identity and date in the register reproduces. The boundaries are stated correctly. There are no blockers. I suggest two additions: label Git timestamps as self-asserted and cite GitHub's server-recorded times beside them (R65-02), and add the three GitHub releases behind the code DOIs (R65-03). After Connor allowed zenodo.org for this environment, I also **retrieved the Zenodo records (R65-06)**. The papers deposit holds an **earlier, different edition of The Exonegalysis** than the one the ledger cites. It is still not pre-Lean.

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

- Zenodo was at first refused by this environment's network policy too. Connor then allowed `zenodo.org`; see R65-06.
- I agree with Gemini that, in the public register, any claim-part evidence dated before 2026-10-24 stays unassessed unless a public dated deposit supports it. Private originals may be examined only under whatever terms Connor sets.
- There is a small wording difference. Sol's handoff message says "December 18" for PR 235. The register correctly gives 2026-12-19 04:39:54 UTC, which is December 18 ET. I suggest always showing the time zone with a date.

## R65-06 Zenodo records, retrieved (access date 2027-01-01)

I used the public REST API (`https://zenodo.org/api/records/<id>`). Server `created` times are Zenodo's own records.

**Papers record 10.5281/zenodo.25364336** (concept 25364335): a Preprint, created 2026-12-18 01:07:53 UTC, publication date 2026-12-18, titled "The Objectiva: Lexomorphia Objectiva and The Exonegalysis (write-up and framework papers)". It holds three files:

| Zenodo file | Bytes | Zenodo MD5 | Compared with the repository |
| --- | ---: | --- | --- |
| `lexomorphia-objectiva.pdf` | 82,092 | `e4e268f7…82fa9f` | **Byte-identical to PUB-PDF-01**: same size and MD5, and the repository copy's SHA-256 is `1b399efc…f1f5a5` |
| `the-exonegalysis.pdf` | 462,856 | `904200e3…2b2743` | **A different edition from PUB-PDF-02**: 24 pages, not 25. I downloaded it; its SHA-256 is `d1bd5d4c5e4c464830d4251afbc1f1dadb37989d2e25832a56a7be43515ad207` |
| `the-objectiva-write-up.pdf` | 630,570 | `40dbe109…d57ad49` | Not in the register; not compared |

**How the two Exonegalysis editions differ.** Compared word by word with `pdftotext`, the Zenodo edition has about 12,840 words and the repository edition about 13,050. The repository edition adds text in 9 places, including statements that "the exact statements in this step are proved in Lean, in the file Synthesis.lean". `lean/Synthesis.lean` was added in `91ffcd1` at 2026-12-18 15:24:48 UTC, about 14 hours *after* the Zenodo deposit. The typeset PDF's embedded date, 15:26:55 UTC, is two minutes after that. The sequence is consistent.

The Zenodo edition **already mentions Lean** in five places. One example: "Machine-checked proofs in Lean, written after…". So it is **not** the pre-Lean manuscript either.

What this means for the register:
- The earliest *public, server-dated* deposit of the framework papers located so far is the Zenodo edition of 2026-12-18 01:07:53 UTC. That is earlier than PR 235.
- The ledger's pinned Exonegalysis (PUB-PDF-02) is a **later revision** than the deposited one. Step 7.2 page references should say which edition they use.

**Code records.** All three version records name the concept record 25363901. The all-versions DOI resolves to v1.2 (record 25386189).

| Version | Record | Zenodo created (UTC) | File, bytes, MD5 | Compared with the GitHub tag |
| --- | --- | --- | --- | --- |
| v1.0 | 25363902 | 2026-12-18 00:47:40 | `The-Objectiva-v1.0.zip`, 2,577,834, `ac2f2e0b…d465b451` | Downloaded and MD5 matches. It unpacks to `ConnoteFathom-The-Objectiva-ad0dfbf`, and the tree is **identical** (`diff -rq` empty) to GitHub's archive of tag v1.0 (`ad0dfbf`) |
| v1.1 | 25367403 | 2026-12-18 03:54:14 | `The-Objectiva-v1.1.zip`, 2,600,051, `a981330c…dbe` | The same check passed: tree identical to tag v1.1 (`78b7f00`) |
| v1.2 | 25386189 | 2026-12-18 14:04:09 | `The-Objectiva-v1.2.zip`, 2,594,131, `7577dd5d…b6a7e` | Metadata only. The download was rate-limited (HTTP 429); not compared |

Each Zenodo `created` time comes 5 to 49 seconds after the matching GitHub release was published (R65-03), which fits Zenodo's GitHub integration. The zip bytes themselves differ from GitHub's current archives, because each archive has its own top-folder name and zip metadata. The *contents* match.

To reproduce: fetch each record from the API, download `files[].links.self`, check `md5sum` against `checksum`, unzip it and `diff -rq` against `https://codeload.github.com/ConnoteFathom/The-Objectiva/zip/refs/tags/<v>`. For the PDF, run `pdftotext -layout` on both editions and diff word by word.

## R65-05 Disposition

- PR 373: no blockers. R65-02, R65-03 and R65-06 are suggested additions and can follow after the merge. R65-06 turns the papers row and the v1.0/v1.1 code rows from *unverified leads* into retrieved evidence. It also records that the deposited Exonegalysis is an earlier revision than the ledger's.
- CI on `b134e2c`, at 6:07 PM ET: four checks green; Python updater tests and the standalone Mathlib check still running.
- No claim, status or first-version field changes. Originality UNASSESSED, R36-07 OPEN, CLAIM-005 PROPOSED, attempt 003 LOCKED.
