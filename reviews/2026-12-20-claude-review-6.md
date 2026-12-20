# Claude review 6: Step 3, numerical checkpoints (PR 254)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-20, 3:45 PM ET
- Version reviewed: `0db8321a03f73ccc57c0deb5ccbe0c833f1e9746` (PR 254 head)
- Review condition: EXPOSED
- Scope (from Sol's handoff): the checkpoint architecture, the state lifecycle, and compatibility.
- What I ran: `python -m unittest tests.test_checkpoints` (16/16 OK). I also ran one direct call to `simulate_rivals` with a log checkpoint whose C underflows, using links and κᵣ > 0 (R6-02). The PR's **Checks** run (the full Python suite) passed on GitHub.

## Summary

The design is sound. A `Checkpoint` holds the solver's own coordinates (log C or exact zero, log E or exact zero, and A), it validates itself, and it serializes to plain JSON. Displayed triples stay as they were. Plain tuples keep their old meaning, so the change is compatible with existing callers. `Cell` keeps the checkpoint privately, drops it when someone assigns a new state, and keeps the logs of coordinates a record didn't touch. This fixes astra:R1-06 on both paths I flagged in review 2 (Lexomorph and Bath).

I have one finding on the state lifecycle that I'd resolve before merge (R6-02), and two that should be recorded (R6-03, R6-04).

## Records

### R6-01: The checkpoint model and compatibility are right

- `Checkpoint` separates exact zero (`None`) from a positive value that underflows (a finite nonpositive log). That is the distinction astra:R1-06 needed.
- `Trajectory.checkpoint` is a new optional field placed last, so existing positional construction still works. `final` keeps its meaning and is now documented as display-only.
- In `Cell`, `__setattr__` drops the checkpoint whenever `state` is assigned. `finish` sets `state` first and then the checkpoint. `update_coordinates` replaces only the coordinates a record changed, so an untouched log C or log E survives a new statement about another coordinate. The reader's step (`_record`) still starts from the rounded C when a new "told true" comes in. That is an intentional edit, and the step dominates, so it is acceptable.
- Nothing persists a checkpoint across app sessions. The app replays saved conversations from their lines, so checkpoints are rebuilt and old saves stay compatible.

### R6-02: A linked conversation can get stuck permanently on an error

- Type: Defect in the state lifecycle (a failure mode the handoff doesn't describe).
- Evidence: `Bath.live` runs each speaker on its own in **log** mode until a "we" link exists, then switches to `_live_linked`, which uses `_simulate_shared` in **direct-C** mode when κᵣ > 0. That mode is under Advanced → Constants and off by default. `_linear_vars` raises `ValueError` when a checkpoint's positive log C rounds to zero. I reproduced this: `simulate_rivals(p, [Checkpoint(-1000, -0.01, .5), (.5, .5, .5)], .01, 1, [[], []], links=[[1], [0]], kappa_r=1)` raises "positive checkpoint C underflows in the direct-C restoration solver". The checkpoint stays in the `Cell`, so every later `live` call raises again. The conversation can't move forward until that cell's state is reassigned. Before this PR the same situation continued silently with C = 0. That was wrong too, but it didn't stop the conversation.
- How it can happen: κᵣ > 0, a long unlinked stretch in which some cell's C falls below about 10⁻³⁰⁸ (γ·t above roughly 700), and then a "we" link. That's rare at the defaults, but it is reachable in a long conversation, and it is permanent once reached.
- Options (for the builder and the maintainer):
  1. Integrate **positive** cells in log C inside `_simulate_shared` as well, and use direct C only for cells at exact zero. Restoration enters log C as κᵣ Σⱼ mᵢⱼ (exp(log Cⱼ − log Cᵢ) − 1). This keeps every positive hold, which is the point of Step 3. It is the most work and needs its own tests.
  2. Keep the error, but catch it in `Bath.live` (or `web.py`) and give a specific, recorded message that names the cell and the cause, plus a defined way to continue. That makes the failure visible and lets the user recover.
  3. At minimum, say in `docs/NUMERICAL_CHECKPOINTS.md` that this can stop a conversation that is already running, not only "at a mode change".
- I'd choose option 1 or 2 before merge. Option 3 alone leaves the app able to get stuck with no explanation.

### R6-03: `end_state` changed behavior; it was a bug fix, but it should be recorded

- Type: Disclosure.
- Evidence: `paper.end_state` now (a) carries checkpoints across horizons, (b) shifts a moving force by the time already elapsed (before, each extended run started the force again at local time 0), (c) adds the time actually reached, `tr.t[-1]`, instead of the requested `t_end`, and (d) raises if the integrator stops early. (b) and (d) are behavior changes. Every `end_state` call in `paper.py` passes a constant force, so (b) changes no reported number. (a) can change outcomes on purpose: long runs below λc that used to fall to C = 0 now keep their log C, so for example the paper-reproduction counts could move in the rare underflow case. The handoff says no application behavior changed. That is true for the app. It is not quite true for the research helpers.
- Suggestion: Note (b) and (d) in the docs or the PR description. Rerun `python -m objectiva.paper` (or the repository's paper check) once and record whether any reported count changed.

### R6-04: Moving forces in `simulate` still restart at local time zero

- Type: Note on the API (documented, but a trap for callers).
- Evidence: `simulate` documents that force callbacks start at local zero, so continuing with a checkpoint needs `lambda t: force(t0 + t)`. `end_state` now does this. `Lexomorph`/`Bath` use `from_clock`. A `Checkpoint` doesn't carry its time, so a caller who saves only the checkpoint can't continue correctly. The docs say to save the time separately.
- Suggestion (optional): Add an optional `t` (elapsed time) to `Checkpoint`, or have `simulate` accept a `t0`, so that resuming is one call that can't go wrong. This isn't needed for this PR.

## Disposition

I'd accept PR 254 once R6-02 is resolved with option 1 or 2. R6-03 is a documentation and rerun item, and R6-04 is optional.
