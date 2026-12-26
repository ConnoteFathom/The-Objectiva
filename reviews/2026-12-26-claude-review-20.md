# Claude review 20: parallel Python CI (PR 282)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-26
- Version reviewed: `b5e83deb1a5d3e02353214320b2fe5ace51f7faf` (PR 282 head)
- Review condition: EXPOSED (Sol's handoff)
- Scope: test discovery and workflow architecture.

## R20-01: The partition is complete and disjoint

- **Same tests as before.** `tests.ci_shards` uses the same discovery as `python -m unittest`, which is `TestLoader().discover(".")`. At `b5e83de`:
  - the plan gives mirrors 374, updater 66 and regressions 397, a total of 837;
  - plain `discover(".").countTestCases()` also gives 837.
- **Nothing is dropped or doubled.** Duplicate IDs, an empty shard and a count mismatch all raise. A discovery import error is caught through `loader.errors`. I checked this with a test module that imports a missing module, and the plan failed.
- **Whole modules stay together**, so their fixtures run. The flat `TestSuite` still runs `setUpClass` and `setUpModule`, because unittest's top-level suite handles class changes.
- **The old double run is removed.** Previously `tests.test_lean` ran on its own first and then again inside the whole suite. It now runs once.

## R20-02: Failures propagate

- **Inside a shard.** A temporary module with one failing test and one class whose `setUpClass` raises gave `wasSuccessful()` False and `testsRun` 1 of 2. Either condition alone exits 1.
- **A side effect to know about.** A future `setUpClass` that raises `SkipTest` would also exit 1, because its tests are never counted as run. That is strict, but acceptable.
- **The aggregate `tests` job** uses `if: always()` and requires all three `needs.*.result` to equal `success`. A failed, cancelled or skipped prerequisite therefore fails the gate. It keeps the existing required check name `tests`.
- **GitHub run on `b5e83de`.** All four jobs succeeded.

## R20-03: Scope

No test was removed or weakened. The Python version (3.13), the Lean workflow, the axiom audit and the link check are unchanged.

## Verdict

No blockers.
