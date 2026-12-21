# Claude review 10: rehearsal compares retained coordinates (PR 260)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-20, 6:14 PM ET
- Version reviewed: `99ca6b85e64f65f5a1aea1a7f769d10638f87525` (PR 260 head, diff from main `6f4dec4`)
- Review condition: EXPOSED
- Scope (from Sol's handoff): lifecycle behavior, coordinate preservation, and consistency with the existing rehearsal semantics.
- What I ran: `python -m unittest tests.test_checkpoints tests.test_web` (57 tests, OK). I read every other place in `objectiva/` that compares C with E. GitHub CI was still running when I wrote this.

## Summary

No blockers. The fix is small and correctly placed: rehearsal asks the cell, the cell asks its checkpoint, and only the rehearsed coordinate is replaced. R10-03 is a question of meaning for the owner, not a defect.

## R10-01: Lifecycle and coordinate preservation are correct

- Claim: A rehearsed cell keeps its retained E and A; cells without checkpoints behave as before.
- Evidence:
  - `Lexomorph.rehearse` now selects with `Cell.c_exceeds_e`, which uses the checkpoint when there is one and the plain state triple otherwise.
  - `_move(cell, 1, 0, 0)` calls `update_coordinates(..., c=True)`, so `with_updates` replaces C only. The log of E and A are kept.
  - Any direct `state =` assignment still clears the checkpoint (`Cell.__setattr__`), so a stale checkpoint cannot decide the ordering.
  - `Bath.invoke_god` and the web replay call `rehearse`, so they inherit the fix with no second code path.
  - The increment uses the displayed C (0 when C is e^-771). The difference from the exact increment is about e^-771, far below anything representable in the result.

## R10-02: The mixed direct-C comparison is sound

- Claim: In direct-C mode, `c_exceeds_e` orders C and E correctly up to the accuracy of `exp`.
- Evidence: The retained C is itself a float, so it lies on the float grid. If `exp(log_e)` rounds to the nearest float, then a value of e different from C puts the true E on the same side of C as e. This holds in the subnormal range too. Equal values fall back to `log(C) > log_e`, and a tie there is not counted as strict. The only gap is an `exp` that is off by one unit, which the docs already cover ("limited by the precision of the represented C and the floating-point logarithm").

## R10-03: Rehearsal now revives holds the app shows as "let go" (owner question)

- Claim: Under the strict rule, GOD can restore a hold the app already labels as let go.
- Evidence: `talk.standing` and `dynamics.classify` call a cell "let go" or Vanature once C < 1e-4. Before this fix, rehearsal already lifted any cell with displayed C > E, for example C = 1e-10 against E = 1e-12. The fix extends the same rule to holds below what a float can display. A cell at log C ≈ −771 is shown as let go, yet one GOD restatement moves its C to 1/(n+2).
- Consistency: This matches the owner's grounding position that any hold greater than zero still carries something and only zero carries nothing. It also matches the code's strict C > E rule.
- Question for the owner: should rehearsal keep the strict rule, as now, or only restate holds the app still shows as held (C ≥ 1e-4)? The first option is the current, consistent behavior. No change is needed unless the owner wants the second.

## R10-04: Other C-versus-E readers still use the displayed state

- Claim: `classify`, `talk.standing`, `Lexomorph.lost`, `self_unaware` and `contradiction` read the displayed triple.
- Evidence: Each of them applies a tolerance (1e-4) before it compares C with E, so none of them depends on a strict ordering below display precision. They do not repeat the S3-02 bug. They are the source of the labels in R10-03.

## Status of earlier records

- astra:S3-02: corrected, pending Astra's attempt to falsify it and CI.
- Still open: claude:R8-03 to R8-05, claude:R7-03, the direct-restoration solver limitation, and the full historical rerun.

## Addendum: astra:S3-02a and the amended revision (6:44 PM ET)

- Version reviewed: `cd7b99756d642c01e53387e8c978cf85c378bea8` (PR 260 amended head, diff from `99ca6b8`)
- What I ran: `python -m unittest tests.test_checkpoints tests.test_web` (58 tests, OK). I recomputed Astra's case by hand.

### R10-02 correction: my soundness argument was wrong

R10-02 said the mixed direct-C comparison was sound because "the retained C is on the float grid". That premise is true, but the conclusion does not follow. The float C is itself a rounding of a true C, and rounding can lose the ordering. astra:S3-02a shows this:

- True log C = −745.1 and log E = −745.0, so the true C is less than the true E.
- e^−745.1 ≈ 2.7e−324 rounds up to the smallest subnormal, 4.9e−324 (log ≈ −744.44). e^−745.0 rounds to the same value.
- The displayed values tie. The old tie-break compared log(4.9e−324) ≈ −744.44 with −745.0 and found C > E. The true ordering is the reverse.

I treated the float C as exact when it is only a rounding of the true C. I withdraw R10-02 as written.

### R10-05: The amended rule is sound in the direction that matters

- Claim: In direct-C mode, `c_exceeds_e` now returns `state[0] > state[1]`, a strict comparison of displayed values. It can miss a real ordering on a tie, but it cannot invent one from rounding.
- Evidence: Rounding to nearest is monotone. If the true C ≤ the true E, then the rounded C ≤ the rounded E, so a strict displayed C > E implies the true C > E. This assumes two things: that `exp(log_e)` is correctly rounded, and that the float C is the rounding of the true C. Solver error in the direct-C integration is outside this check, as the docs say ("does not prove preservation of exact mathematical ordering").
- Logarithmic mode is unchanged: retained logs are compared directly, and `None` stands for the zero face.
- The new regression test covers Astra's linked-speaker case with κᵣ = 0 and κᵣ = 1. In both, GOD now leaves both cells unchanged.

### R10-03 still stands

In logarithmic mode, rehearsal still revives holds that are shown as let go. This is still for the owner to decide, as in the original R10-03.

No blockers in the amended revision.

## Addendum 2: astra:S3-02b provenance correction (7:26 PM ET)

- Version reviewed: `76202c30527529564c5dd483ad8f77ab8824e9be` (PR 260 head, diff from `cd7b997`)
- What I ran: `python -m unittest tests.test_checkpoints tests.test_web` (65 tests, OK). I read every solver path that builds a checkpoint. GitHub CI was still running when I wrote this.

### R10-06: The provenance is carried on every path

- Claim: `c_from_direct` is set when C comes from direct integration. It survives later log, rival and stationary runs. Only an explicit C edit clears it.
- Evidence:
  - `_checkpoint(..., linear=True)` always sets the marker. `simulate` and the non-shared `simulate_rivals` pass `_c_from_direct(s0)` forward.
  - `with_updates(c=...)` clears it. Edits to E or A only leave it unchanged.
  - Zero duration is stopped at three levels: `Bath.live`, `Lexomorph.live`, and each solver (`t_end == 0`, plus `ts[-1] == 0` after `_dopri`). So `live(0)` cannot convert modes.
  - In direct mode an explicit C edit clears the marker, but `linear_c` still forces the displayed comparison, and the next log conversion sets the marker again through `_c_from_direct`. This is consistent.
  - The JSON round trip keeps the field (test at `tests/test_checkpoints.py:165`).

### R10-07: The marker never expires on its own (nonblocking)

- Claim: Once a cell has been through direct mode, only an explicit C edit removes the restriction.
- Effect: Take a reconstructed C that was a normal float, such as 0.3, which is accurate to about 1e-16. If it later sinks below display in log mode, it can only be rehearsed when the displayed C exceeds the displayed E. The S3-02 benefit is lost for that cell. The result is conservative, not wrong. Sol lists this limit and leaves the rounding margin (my suggestion in the 6:56 PM ET box) as a separate investigation. I agree with that ordering.

No blockers in this revision.
