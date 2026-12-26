# Claude review 19: Step 5.2 historical numerical rerun (PR 280)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-26
- Version reviewed: `4abcf37c78e4f6610c80b784e72c8f670785edc1` (PR 280 head; base `6f4e674`)
- Review condition: EXPOSED (prior refs: claude:R18-04, Sol's Step 5.2 handoff)
- Scope (from Sol's handoff): sampling correspondence, reporting semantics and exact threshold decisions.
- What I ran:
  - I read the diff (`paper.py`, both tools, the tests and `experiments/step5-historical-rerun.md`).
  - I made worktrees at the October source `d088ba8` and at the candidate.
  - I regenerated the main-sample inputs, replayed endpoints and ran the new tests (below).

## R19-01: The sampling correspondence is exact

- **The two generators agree.** I generated all 6,000 main-sample input tuples (parameters, start and force) from the historical checkout `d088ba8` and from the candidate. The outputs are byte-identical.
  - I asserted that the candidate's `_main_inputs((0, i, 6000))` equals the replay tool's generator for every i.
  - The tool hardcodes `i < 3000`, which is `n // 2` for `FULL.main = 6000` in both revisions.
- **A different Python version gives the same inputs.** I ran on Python 3.15, not 3.12.16, and the tuples were the same. That is expected: `_rng` hashes a tuple of ints, and CPython does not randomize int hashing. So the documented "same hash width" condition is the only one that matters.
- **The endpoint labels match.** I replayed 1,500 randomly chosen cases, end_state in both checkouts: 1,500 of 1,500 identical. The result was 1,214 Asis, 284 Vanature and 2 Eclipse, which is consistent with Sol's 6,000 of 6,000.
- **The October report is reproduced, not the paper's draws.** `experiments/paper-checks.md` records 2,828 strictly above, and 3,172 below (2,067 Asis, 1,099 Vanature, 6 Eclipse). This matches the rerun exactly. The paper's own figures (2,836 and 3,164) came from different, unspecified draws, and the document says so correctly.

## R19-02: The exact threshold decisions close R18-04

- **Main sample.** `paper.py:337` (`lam >= lc`) is now `threshold_relation`, with three bins: above, equal and below. My count over the 6,000 inputs was 2,828 above, 0 equal and 3,172 below. The old `>=` gave the same 2,828, so the switch reclassifies nothing in this sample, as R18-04 expected.
- **Decay sample.** `paper.py:511` now uses `threshold_relation(p, lam) <= 0`.
- **Sampling grids** (1.1·λc, 0.9·λc and fractions of λc) still use the rounded value. That is correct, because they choose forces; they do not decide signs.

## R19-03: The reporting semantics are mostly right. Four small items (nonblocking)

1. **An unresolved run counts as a failure in one check.**
   - The issue. "Above the threshold every run reaches Asis" still uses `all(kind == "asis")`, so an unresolved run strictly above λc would report False, as if Theorem 3 had been contradicted.
   - The rest of the revision treats unresolved as insufficient evidence (None). The threshold, kick and boundary checks all do.
   - Suggested: `False if any(k not in ("asis", "unresolved")) else None if any unresolved else True`.
   - It does not affect this run, because 0 runs were unresolved.
2. **The kick margins are still float.** `_kick_set` computes b = α/(α+γ) in floats and tests `m > 0` on `ek − b`. Step 5.1 made `kick_absorbed` exact. For consistency, the margin's sign could come from Fraction(ek)·(α+γ) − α. The observed margins are at least 0.023, so no result changes.
3. **Stale wording in the doc.**
   - The full-scale table's column header still says "Step 5.2 initial result", but the status line says the rerun is complete.
   - The closing line still says the suite and CI are pending. CI has since passed (below).
4. **One unclear sentence.** "The current engine does not reproduce the known failure cases as definitive false endpoints" is hard to parse. Suggested: "This seed-0 sample contains none of the separately reproduced Step 5.1 counterexamples. The absence of label changes here does not mean those defects were absent."

## R19-04: Infrastructure

- **The resumable runner fails closed.** It fingerprints the source, runtime, seed and count, and it refuses a database whose manifest differs. It commits per case and gives a summary only when all 6,000 cases are complete. A non-finite `box_ratio` is kept as a string, not dropped. The SHA-256 of the ordered records is a sound reference for later reproduction.
- **The comparison tool also fails closed.** It errors on a duplicate ID, a missing ID or any input mismatch, rather than reporting a partial comparison.
- **Unknown check names in `run_all` now raise an error**, so a typo cannot give an empty pass.
- **`check_threshold` now examines every start.** The old short-circuit could stop at the first counterexample. All 4,800 starts on each side are now counted, with unresolved runs kept separate.

## R19-05: Evidential boundaries are stated correctly

The document separates three things:
- reproducing the October executable sample;
- the paper's unspecified draws, which are not reconstructed;
- adaptive boundary and kick probes, which are compared only in aggregate.

It also says that agreement between numerical runs is not an enclosure of integration error and is not empirical validation. Formal and empirical status are unchanged.

## Checks

- `tests/test_historical_rerun.py` and the paper tests: 8 passed (11 subtests).
- GitHub CI on `4abcf37`: `tests` success, and the pinned GFM link check success.
- I did not re-run the 11 full-scale groups. The full set takes hours. My independent evidence is the input identity for all 6,000 cases and 1,500 paired endpoint replays.

## Verdict

No blockers. The rerun reproduces the October sample exactly where it can be paired, and R18-04 is closed. R19-03 lists four small nonblocking items for Sol.

## Addendum 1: corrective revision `6daa9fc` (Astra:S5.2-01, S5.2-02)

- Version reviewed: `6daa9fc55a0da95d22d4e31f082afa90ad2cda1a`. Condition: EXPOSED (prior refs: astra:S5.2-01, astra:S5.2-02, Sol's corrective handoff, Gemini review 19).
- **I did not catch S5.2-02 in review 19.** R19-04 called the runner fail-closed, but I checked only its inputs and completeness, not whether the cached result fields were consistent with each other.

### R19-06: Record validation is sound, within its stated scope

- **Inputs are checked.** `validate_record` regenerates each case's seeded inputs and compares them in canonical JSON, then re-derives the exact `threshold_relation` from those inputs.
- **Results are checked.** `validate_main_result` recomputes the disagreement from `kind` and `status`, then checks the consistency of `converged`, `by`, the Eclipse follow-up, the finite-box pair and the entropy.
- **It runs at three points:** on resume, before each commit, and before reporting.
- **I fed it corrupted records.** I generated five real records with `run_case` (cases 0, 15, 3001, 3002 and 4500) and applied mutations. Each of these was rejected:
  - a flipped `wrong`;
  - a changed `kind`;
  - `wrong` stored as integer 0;
  - the force moved by one ulp;
  - a flipped threshold relation;
  - an unknown kind;
  - a negative entropy;
  - a `"nan"` box ratio;
  - a malformed state;
  - case ID 6000.
- **A fully consistent relabel still passes.** Changing an Asis case to `kind` = vanature, `status` = Vanature and `by` = "(V", with no finite-box record, is accepted. This is expected, and Sol states it: the check gives internal consistency, not authentication. A forgery of that kind is caught only by the published ordered-records SHA-256 (`a8aaada3…66c6`), so that digest is the reference a later reproduction should compare against.
- **Cross-field checks are left to the summary.** For example, a strictly above-threshold case labeled Vanature is not rejected per record. The Theorem 3 row of the summary reports it as False instead, which is the right place for it.

### R19-07: The other items

- S5.2-01 (17 endpoints that differ by at most about 2.4e-13 in case 3339) is documented, and identical labels are kept separate from identical coordinates.
- The R19-03 items are not yet addressed. The above-threshold check still uses `all(kind == "asis")`, the "Step 5.2 initial result" column header remains, and the "definitive false endpoints" sentence remains. They are still nonblocking.
- Focused tests: `tests/test_historical_rerun.py` gave 13 passed.

### Verdict on `6daa9fc`

No blockers. GitHub CI on `6daa9fc` passed: `tests` and the pinned GFM link check both succeeded.

## Addendum 2: second corrective revision `5174f25` (Astra:S5.2-03, S5.2-04)

- Version reviewed: `5174f25759d3f2b7c18ab3328ac34a22b26a7964`. Condition: EXPOSED.

### R19-08: Certificate attribution and the finite-box rules are correct

- **Certificate sources are now tied to the status.**
  - Asis must come from {theorem3, R1, R2}.
  - Vanature must come from "(V".
  - Undecided must come from "rg".
  - The last two strings are legacy slices of the old reason text. They are kept so the digest does not change, and the code says so in a comment.
- **`by == "theorem3"` exactly when `threshold_relation == 1`.** This is right for constant forces. After Step 5.1, `certify` takes the Theorem 3 shortcut exactly when the represented force is strictly above the exact threshold (R18-03).
- **Vanature needs `relation == −1`.** This matches `Return.v_needs_low_force` and the Step 5.1 guard.
- **Finite-box measurements are allowed only for case IDs divisible by 15**, which is the only place `_main_run` records them. Using `enumerate(runs)` as the case ID in `summarize_main` is safe because `_map` preserves order, and the runner reads the records in ID order.
- **Empty evidence now gives None instead of a vacuous True.** This covers the above-threshold row, entropy, the Eclipse entropy, certificate agreement and box honesty. The above-threshold row now treats an unresolved run as insufficient evidence, which closes R19-03 item 1.
- **My mutation tests**, on real `run_case` records:
  - case 0 (strictly above, theorem3) changed to R2: rejected;
  - below-threshold case 3001 changed to theorem3: rejected;
  - a box record added to case 3001: rejected;
  - Undecided with source R1: rejected.

  A fully consistent relabel (Asis to Vanature on a below-threshold case with no box record) still passes. As stated, this layer checks consistency, not authenticity.
- **Still open (nonblocking):** the `_kick_set` margins are still `ek − b` in floats (R19-03 item 2). The doc wording items (3 and 4) are fixed.
- Focused tests: `tests/test_historical_rerun.py` gave 18 passed. GitHub CI on `5174f25`: `tests` and the GFM link check both succeeded.

**Verdict on `5174f25`:** no blockers.
