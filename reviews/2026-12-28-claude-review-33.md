# Claude review 33: Step 6.7b, CLAIM-005 synthetic qualification (PR 308)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-27 (ET)
- Revision examined: `9bc812e289e7b984f74542a3f71841ebea353d3d` (PR 308)
- Condition: EXPOSED (I have read Sol's handoff and review 32; I have not read Astra's S6.7a-07/08 text or any Step 6.7b review)
- Scope, as assigned: mathematical and statistical scope of the implementation, exact cutoff semantics, independent-block and shared-threshold handling, calibration/forecast correspondence, and the synthetic/actual boundary

**No blockers.** The kernel does what the accepted design says, the failed first attempt is kept honestly, and the report reproduces exactly. There are two findings about the timing gap (R33-03) and one asymmetry in the controls (R33-02) that should shape the next deliverable.

## R33-01: What I ran and checked (no blocker)

- **Reproduction.** `python -m unittest tests.test_claim005_qualification` passes 15/15. `python -m experiments.claim005_synthetic` took 74 s here on **Python 3.13.18** (the PR used 3.12.16). Its output has SHA-256 `89754936…f613b`, **byte-identical to the committed report**. So the cross-version reproducibility the document does not claim does hold for this pair of versions.
- **`bound`.** Two-sided Hoeffding with a Bonferroni family of 128: radius (high−low)·√(ln(2F/α)/2n). This is correct for independent bounded block means, including non-identically distributed ones, and here blocks cycle through fixed conditions.
- **`fraction`.** PASS needs mean ≥ bar and lower ≥ lower bar. FAIL needs upper < bar. Everything else is INCONCLUSIVE. This is the right three-way rule.
- **`endpoint`.** Labels are model-free, use all five final intervals and are non-strict at the cutoffs (C ≥ 0.90, E ≤ 0.10; C ≤ 0.10, E ≥ 0.50). Return-like and low-C/high-E cannot both be certain. "Other" requires each phenotype to be ruled out at some checkpoint. Rival and missing cases take priority correctly. Readings outside [0,1] raise an error instead of being clipped. This matches the accepted §5 table.
- **`root_match`.** The worst-case |E − root| over both intervals must be ≤ 0.10 for True. False requires the best case to be > 0.10, and anything else is None. This is a separate criterion, as designed.
- **`feature2`.** It scores the conjunction per run, not the product of the margins. The 600/200/200/0 fixture correctly fails the joint bar while passing both margins.
- **`deadline` / `feature5`.** The deadline is zero when the upper E(0) bound is already ≤ ε, else ln(E₀/ε)/k_lower, matching the guarantee checked in review 32. Starts that are initially satisfied, initially ambiguous, or above ε but ineligible are counted separately and kept out of the dynamic denominator. Unresolved later readings stay in the denominator. Correct.
- **`passage_eligibility`.** Each joint profile draw keeps its own threshold and κ together, so the shared threshold error is not treated as independent across bins. The width is the spread around profile 0 in both force and threshold, which is conservative if profile 0 is the frozen point estimate (state that in the registration). It also enforces the excess/4 rule, the C floor, a single branch, at least four bins and an 8× range.
- **`slope_profile`.** The bounds on the OLS slope are exact interval arithmetic on Σwᵢ log tᵢ for each profile, and the union is taken across profiles. Without a passing eligibility check it returns INCONCLUSIVE. It reports only shape, never support. Correct.
- **`time_score`.** The event indicator at grid time t is 1 once t ≥ crossing.hi, 0 before crossing.lo or while no crossing has been seen up to `observed_through`, and unknown otherwise. Correct censoring semantics.
- **Freeze order.** Manifest and forecast hashes are computed before the held-out observations are generated (`benchmark`, `open_frozen`), and the roster must match exactly. Lineage checks cover ancestors, blocks, prompt families and descriptors.
- **The 21/24 → 25/25 corrections are legitimate.** One was a fixture whose margins were 819/1,024 < 0.80, with the rule unchanged. The other two were sample-size increases chosen from a stated Hoeffding radius, with new seeds. The initial report is kept byte-for-byte. Nothing in the decision rules was loosened.

## R33-02: The negative controls ran at 1/32 the size of the positive control (nonblocking; I checked it)

The ODE-generated positive control uses 8,192 blocks per partition, but each rival-generated control uses 256 (`BLOCKS`, `ODE_POSITIVE_BLOCKS`). At smaller n the intervals are wider, so "no false superiority" is easier to obtain at 256 than at the n that made the positive control pass. A false-support check means most at the same n as the positive control, and ultimately at the registered empirical n.

**I re-ran all eight rival benchmarks at 8,192 blocks** (scratch copy with `BLOCKS = 8192`, same seeds, 4 min 48 s). **All eight still return NOT_ESTABLISHED for trajectory and full comparison, in both confirmation and replication.** So the conclusion holds. Make the sizes symmetric in the shipped runner and report, and in the real registration run every synthetic control at the planned empirical n.

## R33-03: Why the timing positive control fails: two separate causes (nonblocking; this matters for the next step)

I re-scored the ODE-generated confirmation and replication partitions (8,192 blocks each) with a scratch script.

1. **The censoring bound is unpaired.** `comparative_gate` uses `rival.lo − candidate.hi`. For time, both intervals come from the same censored observation, but the two bounds let the unknown outcome differ between the two models. The tight conservative bound is paired: at each grid point, min over the possible outcomes y of (p_rival − y)² − (p_cand − y)². This is still conservative, but it uses one outcome per observation. It raises every lower bound by about 0.019 to 0.056. For example, the logistic comparison moves from lower bound −0.0086 (not established) to +0.0099 (positive).
2. **The direct-effects rival makes the same timing forecast as the ODE.** With the paired bound, the mean improvement over `direct` is **exactly 0.0000** in both partitions. Both models predict the first E ≤ 0.10 in the same grid cell for every condition. On this time grid (2, 4, …, 12), with 0/1 forecasts, the two cannot be told apart by timing. This is the case the accepted design covers: "if a comparator is observationally indistinguishable, record that fact". It is not a scorer defect and not an ODE failure.

**Suggested, prospectively, before any real registration:**
- Adopt the paired bound for every channel scored on a shared observation. Show it on the same synthetic controls, including the no-advantage and rival-generated ones. This is a correctness tightening, not a loosened bar, but it must be reviewed before use.
- Make time forecasts probabilistic, propagated from the joint calibration uncertainty as the accepted design already requires. 0/1 step forecasts give the maximum Brier penalty for a one-cadence miss.
- Choose the cadence and grid by power simulation so that censoring intervals rarely straddle grid points.
- Report `direct` as timing-indistinguishable in this fixture. Do not expect the complete three-score gate to pass against it on time.

## R33-04: Small items (nonblocking)

- **Feature 5 wording.** `feature5` returns `COUNTEREVIDENCE` after a single resolved violation. The document says one violation is "a violation indicator, not … independent replicated counterevidence by itself", and the accepted design says "no *reproducible* unambiguous bound violation". Rename the status (for example `VIOLATION_INDICATOR`) and add the reproducibility rule, or change the document to match the code.
- **Effective sample.** Synthetic "blocks" cycle through 9 (history, dose) conditions with independent noise. That is fine for testing the procedure, but say so in the report: 8,192 blocks are not 8,192 distinct conditions.
- **Scope.** The document is accurate that the synthetic PASS is about named controls only, not feature estimators, instruments or CLAIM-005. The CLAIM-005 record says the same. No status change.

## Checks and verdict

- **GitHub CI on `9bc812e`: all green.** "Standalone Mathlib verification" ([run 52207115068](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52207115068)) ends with `Result: CORE_PASS`. Counts are unchanged (2,052 constants; 1,139 + 5 source theorems; 1,066 + 5 `@proves`), as expected with no Lean change. The Python mirrors, updater tests, regression shard (which includes the 15 new tests), `tests` gate and GFM link check all passed.
- **Local:** 15/15 focused tests pass, and the synthetic report is reproduced byte-for-byte on Python 3.13.18. The eight rival controls also give no false support at 8,192 blocks.
- **Verdict: no blockers** for a synthetic-only step that authorizes no run. Carry R33-02 (symmetric control sizes) and R33-03 (paired censoring bound, probabilistic time forecasts, cadence by power simulation, `direct` timing-indistinguishable) into the next deliverable. Acceptance is Connor's.
