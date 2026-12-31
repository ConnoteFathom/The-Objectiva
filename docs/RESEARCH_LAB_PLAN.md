# Research lab in the app: architecture plan (not implemented)

- Author: Claude (Opus 5.5), architectural seat, 2026-12-30. Sol concurred the same
  evening and added obligations O1 to O4.
- Status: **retained for implementation after Step 6.7p.** No application change may delay
  or alter the authorized preflight. The preflight runs from the reviewed command line.

## Principle

The app is a window onto the research engine, never a second copy of it. The runner and
inspector in `experiments/` stay the only code that trains, scores or decides. The app
launches them, shows their files and lists their verdicts. It never recomputes an
interval, a stage result or a status.

## 1. Isolation

- Add one thin adapter, `objectiva/lab.py`, with routes under `/lab/`. It never imports
  `experiments.*` in the server process.
- The adapter starts runners as child processes:
  `python -I -m experiments.<runner> plan | run <dir> | inspect <dir>`.
- Add tests in both directions:
  - no module under `objectiva/` except `lab.py` mentions `experiments`, and `lab.py`
    only builds subprocess commands;
  - `experiments/` imports nothing from `objectiva.web`, `objectiva.app` or
    `objectiva.update`.
- Add the runner, inspector and authorization files to the `ENGINE` list in `update.py`,
  so a quiet update cannot change them without the full checks.

## 2. Runs and updates

- While a run's lock file exists, the updater may still download new versions, but it
  refuses to install them, even when the author presses Update now. Installing already
  needs the author's click; this closes the gap during a run.
- **O1. Complete, independently inspectable source snapshots.**
  - At launch, the runner copies *every* file listed in `plan["sources"]` into
    `<run>/sources/`, including the design file. It records each file's sha256 and the
    Git commit.
  - Inspection always runs against that snapshot (`python -I`, with `sys.path` set to the
    snapshot), never against the live tree.
  - A third party with only the run folder must be able to re-run `inspect` and get the
    same report. A test must check this by tampering with the live tree after a run.
- Runs live in `_home()/research/<plan-sha>/<timestamp>/`, outside the repository
  folder. The app never deletes a run.

## 3. Authorization and safeguards

- The app shows the authorization state read-only. A record arrives only through a
  reviewed commit that the author merges. No button writes an authorization.
- **O2. Mechanical single-use authorization enforcement.**
  - Each record carries a unique nonce and the plan sha.
  - Before `Budget`, the runner creates `_home()/research/consumed/<nonce>` exclusively,
    using `open(..., "xb")`.
  - If that file already exists, the run is refused. That covers a second start, a
    restart after an abort, and a copied record.
  - The consumed marker is archived and bound into the seal.
  - Tests cover a double start, an abort followed by a restart, and two processes racing.
- The Run button is enabled only when the record matches `plan()` and the free-disk
  precheck passes. It then shows the plan sha, the counts, the ceiling and the stop rule,
  and asks for one confirmation.
- Run, stop and inspect are laptop only. `PhoneHandler` refuses `/lab/` writes.
- There is no resume and no retry.
- **O3. Verified Windows process isolation and termination.**
  - Start the child with `pythonw.exe` in a new process group
    (`CREATE_NEW_PROCESS_GROUP`), inside a Job Object with
    `JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE`. Closing the app must then end the run, and a
    child can never be orphaned.
  - Stop sends `CTRL_BREAK_EVENT`, so the runner writes `abort.json`. After a grace period
    the app terminates the job.
  - Either path gives `ABORTED_OR_INCOMPLETE_NO_GO`.
  - The child's working set is measured on its own process. The Budget is unchanged.
  - Tests on Windows CI, or a documented manual check on the author's PC, must show:
    graceful stop, hard kill, app-closed kill, no orphan process, and an archive left
    inspectable as aborted.
  - macOS and Linux get the equivalent: a new session, SIGINT, then SIGKILL of the group.

## 4. Live progress and visuals

- Progress comes from tailing the journal read-only: stage, task, tick, time, memory and
  bytes, shown against the ceilings.
- Charts show only numbers produced by the inspector. Intervals are drawn as bands, with
  the thresholds as lines, using the page's own SVG.
- A pass is labeled `NECESSARY_CONDITIONS_ONLY_PASS` everywhere, together with its scope
  note. An unsealed or aborted run is drawn grey and marked "no verdict".

## 5. Comparison

- Only sealed, inspected archives are compared, side by side.
- Runs with different plan hashes are labeled "different instruments".
- Nothing is pooled across runs in the app. Any cross-run statistic needs its own
  reviewed plan.

## 6. Configuration

The app lists reviewed plans (`plan_summary()`) with their status, but does not edit them.
Any change to a number goes through a PR.

## 7. Evidence ledger

- **O4. Explicit separation between displayed evidence and authority over claim
  statuses.**
  - The lab reads `claims/` and shows each status next to the runs that bear on it,
    under the heading "Evidence shown here does not change a claim's status."
  - The app has no write path to `claims/`. A test must check that `lab.py` never opens a
    path under `claims/` for writing.
  - A status changes only through a reviewed PR that the author merges.
  - The lab may draft a ledger note as text to copy. It never commits anything.

## 8. Usability

- Add one Research entry, "Lab", with four tabs: Plans, Run, Archives, Ledger.
- Use plain language, keep technical terms in the Terms list, and add Help and
  `GUIDE.md` sections. Use American spelling.

## Order

1. The Step 6.7p preflight runs as reviewed, from the command line.
2. Runner-side work, reviewed by Astra: O1 snapshots, O2 single-use authorization, the
   updater pause, and the `ENGINE` list.
3. `lab.py` with a read-only lab (Plans, Archives, Ledger, inspect), including O4.
4. Run and stop from the app, with O3 and the laptop-only guards, reviewed by Astra.
5. Comparison views.

Each step is its own PR with tests.
