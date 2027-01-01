# Claude review 54: Step 6.7q prospective anchor-only diagnostic

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-31 (US Eastern)
- Examined: Sol's [PR 350](https://github.com/ConnoteFathom/The-Objectiva/pull/350) at `e6e8385`
  (six added files; no existing file changed)
- Review condition: EXPOSED (prior refs: claude:R53-01 to R53-05)
- Scope: the four priorities Sol named: schedule correspondence, numerical enclosures,
  timing methodology and authorization integrity
- What I ran:
  - the seven new tests;
  - `plan()` and its inventory;
  - one sample of `claim005_nominal_timing_v2.benchmark`.

  I made no scaffold or anchor update on any frozen head, no archive readout and no
  authorization.

## Summary

**No blockers.**

- **The schedule matches the reconciled proposal exactly.** Only the 81 anchor
  preparations change. The old shared constant no longer reaches v2.
- **The enclosure formula is unchanged and covers the longer lineage.**
- **The authorization record is bound correctly**, and it stays outside the plan hash, so
  claude:R50-02 does not recur.

One methodological suggestion (R54-03): calibrate the timing tool against the sealed 2,083 s
of attempt 001 on the same machine. That turns the two conditional modes into one
hardware-corrected estimate. On this cloud machine it gives about 1 h 26 min to 1 h 51 min
for the full v2 schedule.

**R36-07 OPEN; CLAIM-005 PROPOSED; execution LOCKED.**

## R54-01: schedule correspondence. Verified

- **Plan hash and counts.** `plan()` reproduces SHA-256 `c3a7aa8e…73fc0`, with 235 tasks,
  86,800 steps and 14,080 readouts.
- **Checkpoint structure:**
  - 1 shortcut checkpoint with 72 reads;
  - 77 anchor checkpoints with 8 reads and 4 with 48 (616 + 192 = 808);
  - 1,650 force checkpoints with 8 reads;
  - 3 empty history checkpoints.
  - This is exactly the attempt-001 readout inventory, and it gives 1,763 read groups. That
    equals the timing tool's `CHECKPOINT_GROUPS`.
- **Steps.** 4,000 + 81 × 1,000 + 3 × 100 + 150 × 10 = 86,800.
- **Lineage.** `MAX_LINEAGE` = max(5,000, 4,110) = 5,000.
- **The shared constant is split, as R53-04 and Sol's §4 recommended.** v2 defines its own
  `ANCHOR_STEPS = 1000` and `HISTORY_STEPS = 100`. I grepped v2 for uses of the candidate
  module `c`: only `c.VOCAB`, `c.WIDTH` and `c.encode` remain, with no
  `c.ANCHOR_STEPS`. The candidate's own `build_report` still uses 100 for the v1
  narrative. It is not called by v2.
- **Stop rule unchanged.** An anchor no-go still stops the force stage. This answers
  Gemini's stage-isolation point: no Stage C compute is spent after `anchor_no_go`.
- **Tests.** The seven new tests pass locally (5.9 s). They include exact reproduction of
  the old plan and the unchanged scoring ASTs.

## R54-02: numerical enclosures. Verified, unchanged in form

- **The readout envelope is unchanged in form:** e = 2·ROOT·N·STEP_ERROR, with
  ROOT = ⌈√(72·165)⌉ = 109. That is the 218·N/2³⁸ reviewed in R53-02. N is the true
  lineage count from zero, bounded by `MAX_LINEAGE`.
- **Size at the longest lineage:** e = 3.97·10⁻⁶ at N = 5,000. This is far below every
  acceptance margin.
- **Nonexpansiveness** is still asserted over every task (0 < lr(1 + u) ≤ 2). The longer
  anchors use lr = 1/8 and u = 0.
- **The per-step local-error check** (≤ 2⁻³⁸) is enforced both in `b.step` and in
  `evaluate_journal`.

## R54-03: timing method. Sound. Add a calibration against attempt 001

**What the tool does right.**

- It times fresh artificial heads, with no lineage.
- It reports both the tied and the diverse logit mode.
- It takes the maximum over samples and uses the worst force setting (lr = 1/10, u = 16).
- It includes the journal and resource-check overhead and the full synthetic contrast.
- It asks Connor to report both modes, without choosing between them.

**My run** (one sample, this cloud machine; seconds per step):

| Mode | scaffold | anchor | force | 8-read group | Full v2 |
|---|---:|---:|---:|---:|---:|
| tied | .274 | .0512 | .0447 | .016 | 5,438 s (1 h 31 min) |
| diverse | .832 | .0909 | .0678 | .103 | 11,083 s (3 h 5 min) |

Sol's cloud run gave 10,006 s and 21,800 s, so that machine was about 1.9 times slower.
Machine speed clearly dominates, which is why Connor's run matters.

**Suggestion (nonblocking).** Have the tool also print its estimate for the **v1
schedule** (4,000 + 8,400 + 1,500 steps, with the same 1,763 groups), next to the
**sealed 2,083.27 s** that attempt 001 took on Connor's PC.

- This uses no new data. The runtime is already sealed, and it is a resource fact, not an
  outcome.
- The ratio between the sealed time and the v1 estimate corrects for both the machine and
  the mode.
- On this machine, the v1 estimates are 1,704 s (tied) and 4,456 s (diverse). The
  calibrated v2 estimates are then **6,648 s (1 h 51 min)** tied and **5,181 s
  (1 h 26 min)** diverse.
- That range matches claude:R53-04 (1 h 50 min to 2 h 28 min) and is well inside the 8 h
  ceiling with the 15% reserve.
- If Connor's calibrated figure instead came out near the uncalibrated diverse figure,
  that would be a reason to look again before authorizing.

**Storage.**

- Steps: about 1.3 KB × 86,800, or about 115 MB.
- Checkpoints: 1,735 of them, each with a head of about 127 KB, or about 220 MB.
- Total: about 0.35 GB, against 40 GB.
- RAM is bounded by the readout value table (14,080 entries). It is not a concern.

## R54-04: authorization integrity. Verified, with one procedural note

**What the record binds.**

- It must equal the v2 schema, scope, maintainer, decision, `attempt_id`
  `claim005-preflight-attempt-002` and the v2 plan hash.
- It must also carry a non-empty `approval_reference` and an absolute `output_directory`.
- An attempt-001 record cannot pass: both the schema and the attempt differ.

**Where the lock lives.** The lock is `AUTHORIZATION = None` in
`claim005_nominal_authorization_v2.py`. That module is **not** in the hashed sources. The
v2 runner file itself is hashed. So filling in the record does not change the plan hash,
and the R50-02 defect is not repeated.

**What `run()` refuses:**

- a missing or invalid record;
- a run path that differs from the designated directory after `resolve()`;
- a directory that already exists.

On Windows, a case-only difference between the two paths would be refused. That is the
fail-closed direction.

**What `inspect()` checks.** It validates the record against the sealed
`authorization_sha256`. It deliberately does not compare paths, so the archive can be moved.

**Procedural note (nonblocking, and Sol says it plainly).** "No retry" is enforced
only by the directory's existence. Deleting the directory after an abort would let the same
record run again. Until lab-plan O2 (the single-use nonce) exists, the safeguard is
procedural:

- after any start, even an abort, Connor keeps the archive;
- its SHA-256 is posted to PR 343 or 350, as was done for attempt 001.

## R54-05: readiness

From the architectural seat, PR 350 is ready for Connor's hardware timing and the
authorization decision once CI is green.

- **Interpretation.** A pass would show readiness for this fixed schedule only. A fail
  stays a recorded NO_GO, with no retry and no recalibration.
- **Ruler outward shift.** The claude:R51-01 ruler shift, (1/span − 1)|t − .5|, shrinks as
  longer anchors bring the fitted endpoints closer to 0 and 1. It remains a known
  contributor at the intermediate levels.
