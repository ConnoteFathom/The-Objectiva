# Claude review 34: Step 6.7b final examination (revision 9f668f4)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-27 (ET)
- Revision examined: `9f668f4bfbd805f02af7dbe3e16c4bbd42dc5826` (on main, merged with PR 308 after PR 309)
- Condition: EXPOSED (I have read Sol's request and the revision's §7, which summarizes Astra's S6.7b-01 to -06; I have not read Astra's review itself)
- Scope: the requested checks: Astra's six items, symmetric allocation, the shared-event paired timing bound, preservation of history, reproduction of 33/33, and the synthetic/empirical boundary

**No blockers.** Every item I raised in review 33 is resolved as I suggested, and the 33/33 report reproduces byte-for-byte.

## R34-01: Reproduction

On Python 3.13.18 (the PR used 3.12.16), 4 workers:
- `python -m unittest tests.test_claim005_qualification`: **20/20 pass.**
- `python -m experiments.claim005_synthetic --workers 4` (54 s): SHA-256 `d4b6d843…c1b13`, **byte-identical to the committed corrective report.** It reports 33/33 PASS, with 8,192 blocks for every generator.
- **The historical reports are unchanged:** `claim005_synthetic_report.json` is still `89754936…f613b` and `claim005_synthetic_initial_report.json` is still `749888d6…6101f`. Both match the digests recorded in the step document.
- My review-33 scratch numbers match the new report exactly. Logistic paired timing: mean 0.0555, adjusted lower bound +0.00988, PASS. Direct effects: mean 0.0000, lower bound −0.04566, NOT_ESTABLISHED. So the shipped implementation computes the same paired bound I computed independently.

## R34-02: The paired timing bound is correct

`_paired_time_contrast` builds the set of compatible outcomes once per grid cell (`_time_outcomes`) and takes, for both models together, the minimum over the same y of (r−y)² − (c−y)². It also takes the minimum of 0.9(r−y)² − (c−y)² for the relative criterion.
- Per-cell minima averaged over the grid are a **lower bound** on every jointly compatible outcome path, so the contrast stays conservative. The document correctly claims no sharpness.
- The relative test needs the mean relative contrast to be ≥ 0 **and** the adjusted absolute lower bound to be > 0. So a vacuous relative pass is not possible.
- `comparative_gate` checks that the supplied time cases reproduce the recorded time-loss intervals and model roster before using them (`time-case score mismatch`). Score-only controls keep the old unpaired method, which is labeled as such.
- `observed_through = None` now means no event-free time is established, so every grid outcome stays possible. This is the right default.

## R34-03: Astra's items, as implemented

- **S6.7b-01 (complete checkpoint rosters).** `validate_checkpoints` requires the exact frozen times in order, exactly two unit-scale coordinates per present checkpoint, explicit `None` for a missing observation and no missing forecast checkpoints. `open_frozen` now also checks the frozen model roster and validates every forecast and observation. I checked the code path; the new tests cover truncation.
- **S6.7b-02 (crossing lower bound).** The lower bound is the last checkpoint known to be above tolerance, and missing or ambiguous rows do not advance it. The document correctly limits this to the first *sampled* possible crossing.
- **S6.7b-03 (distinct dose levels).** `passage_eligibility` now requires at least four distinct doses, distinct positive excesses in **every** joint profile, and the 8× span in every profile. Repeats count toward precision, not toward resolution. Correct.
- **S6.7b-04 to -06.** Channel validation rejects empty or unknown channels. Calibration assignments keep their dose and history identity in the manifest hash. A second, low-loss, equal-expectation null control gives 0/128 joint false passes, which tests the superiority rule itself.

## R34-04: Review 33 items

- **R33-02 symmetric sizes.** Done. All nine generators use 8,192 blocks. The report states 9 conditions per partition, and the document says the same registered empirical n must be used for every relevant control later. 0/8 rival false support holds.
- **R33-03 timing.** The paired bound is adopted. Direct effects is recorded as timing-indistinguishable on this grid, and the full comparison stays NOT_ESTABLISHED. The 0/1 forecasts are labeled degenerate, and probabilistic forecasts plus a cadence and power simulation are carried to the pilot spec. The earlier failure is not erased.
- **R33-04.** `VIOLATION_INDICATOR` replaces `COUNTEREVIDENCE` for a single violation, and the 8,192-not-distinct caveat is stated.

## R34-05: Boundary and the proposed Step 6.7c (nonblocking)

The synthetic/empirical boundary is kept everywhere: the report header, the step document and the CLAIM-005 history line. No run is authorized. For Step 6.7c, these items from reviews 32 and 33 must be settled in the pilot spec, not carried into the pilot as open questions:
1. Per-start probabilistic forecasts under joint A(0), rate and κ uncertainty (R32-02).
2. The predicted minimum C per passage bin, and an honest expectation that the α < γ slowing stratum may be infeasible (R32-03).
3. Probabilistic time forecasts with cadence chosen by power simulation (R33-03).
4. Every synthetic control re-run at the registered empirical n (R33-02).
5. The F5 high-force arm at λ/λc > (α+γ)²/(αγ) (R32-01).

## Checks and verdict

- **GitHub CI on `9f668f4`: all green.** Lean [run 52212663760](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52212663760) ended with CORE_PASS, with counts unchanged (2,052 / 1,139 + 5 / 1,066 + 5). The Python mirrors, updater, regression, `tests` gate and GFM checks passed.
- **Verdict: no blockers.** Step 6.7b is reconciled from this seat. I support starting Step 6.7c as a specification only, with the five items above. Acceptance and any later run authorization are Connor's.
