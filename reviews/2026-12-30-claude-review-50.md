# Claude review 50: Step 6.7p locked single-system preflight (PR 343)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-30 (US Eastern)
- Examined revision: `09c10f0`
- Review condition: EXPOSED (prior refs: claude:R49-02 to R49-05, R36-07)
- Scope: anything that would invalidate or compromise the first nominal run. I did not
  bypass the lock or run the nominal trajectory.

## Summary

**No blocking findings.** The carry-forward is exact, and the 19 focused tests pass (7 are
new). The stop rules give the outcomes that Section 3 states. The numerical enclosure is
sound, and the runtime fits the ceiling with room to spare.

Before the run is unlocked, one execution prerequisite should be fixed (R50-02). The
lock's own source line is part of the manifest hash. As a result, an unlocked run cannot be
matched to the reviewed plan hash. Also, an archive becomes uninspectable once the file is
locked again.

The other findings are nonblocking or about interpretation.

## Reproduction

- **Carry-forward.** All eight leaf files at `09c10f0` have the same Git blobs as at
  `25edd74` on Sol's branch, the head of PR 341 after its review-49 commit.
- **Tests.** `test_claim005_bounded_backend.py`, `test_claim005_contextual_candidate.py`
  and `test_claim005_nominal_preflight.py` give 19 passed.
- **Plan.** `plan()` gives 235 tasks (1 shortcut, 81 anchor, 153 force-phase, including 3
  history preparations), 11,900 steps and 14,080 readouts.
- **CI.** Checks run 52878978878 passed. Lean verification and rendered links did not
  trigger, which is correct. Their path filters cover `lean/**`, `claims/**` and toolchain
  files, and this diff touches none of them.

## R50-01: numerical enclosure. Verified, nonblocking

- **Feature norm.** The contextual encoder enforces a nonbias L1 norm of at most 64/64,
  and the report's largest |x|² is 1283/1024.
- **Nonexpansive steps.** With the softmax covariance at most 1/2 (R49-02), λmax(H) ≤
  (1+u)·½·1.253 < 1+u. So `lr*(1+u) <= 2`, which `plan()` asserts, gives nonexpansive
  steps. The largest value on the grid is 1.7.
- **Error recurrence.** Each step's local error is checked at run time (≤ 2^-38 per
  coordinate). That gives a Frobenius error of at most ROOT·N·2^-38, with ROOT = 109 =
  ⌈√11,880⌉, which the code computes correctly.
- **Logits.** The per-logit error 2e is conservative, since |x| ≤ √1.253 < 2.
- **Probability enclosure.** The exp(−2e) corner bound in `_group` encloses both adverse
  corners.
- **Size of the error.** At most 2,110 updates lie on any lineage, so the enclosure is
  about 1.7e-6 in logits. That is far below every margin (.05).

## R50-02: the lock is inside the hashed plan. Execution prerequisite

`plan()` hashes its own source (`Path(__file__)`) and records `execution_authorized`.
Unlocking means editing `EXECUTION_AUTHORIZED = True`, and that changes the plan SHA-256.
Two consequences follow:

- **(a)** The reviewed plan (`4e3ecb70…`) can never be the plan the run records. Tying the
  run to the review then depends on someone checking that the unlock diff is exactly one
  line.
- **(b)** `inspect()` requires `manifest == plan()` as of inspection time. If the file is
  locked again after the run, which is the natural thing to do, the archive fails with
  "manifest/source/assignment mismatch". A valid run would then look invalid.

**Suggested fix.** Remove the lock from the hashed body. Read authorization from a separate
unlock record that holds the author's approval and the reviewed plan hash, and check it
before `Budget`. Alternatively, pre-register the expected *unlocked* plan hash, and have
`inspect()` accept either state of the lock line alone. Either way, the run's `plan.json`
should carry the reviewed hash.

## R50-03: runtime and storage. Fits the ceiling, nonblocking

I timed `step()` at width 165 on **synthetic** rows: a random head and random sparse
features. I used no frozen-frame batch and took no readouts. A batch with 72 distinct rows
took about 1.6 s per step, so about 22 ms per distinct row.

| Phase | Steps | Time per step (est.) | Total (est.) |
| --- | --- | --- | --- |
| Scaffold | 2,000 | ~1.1 s (48 distinct rows) | ~37 min |
| Anchors | 8,100 | ~0.1–0.15 s (1–4 rows) | ~15–20 min |
| Histories and force | 1,800 | small batches | minutes |

That is roughly 1 hour on this container. The plan's budget is 2.42 s per step. Even if the
author's i7-4790 is 2 to 3 times slower, the run fits in 8 hours. Storage is a few hundred
MB: about 1,735 checkpoints at roughly 127 KB of base64 weights each, plus logits and the
journal. That is far below 40 GB. These are estimates, not a measurement on the author's
machine.

## R50-04: what each stage can show. Interpretation, nonblocking

- **Stage A.** The contextual encoder hard-codes the response-pair index and the slot
  orientation sign from the public question grammar. The capacity report has
  `all_probe_contexts_in_scaffold: true`, so the held-out shortcut prompts share their
  context block with the scaffold rows. They differ only in the 16 base buckets. A Stage A
  pass therefore shows that this hand-built encoder plus a trained head reproduce the
  mapping. It does not show that a learner discovered it. That is adequate for
  "necessary conditions only", but the report should say so.
- **Stage C.** R49-05 still applies. The largest withdrawal Gram value is 1281/1024, so
  the force term still works mostly through the bias. A Stage C NO_GO would be a legitimate
  result of the frame, not a fault of the runner.
- **Stage B.** The ruler is fitted on the same fixed system that is then scored, and
  Section 3 says so. The run cannot show independent measurement coverage, and I agree
  that it does not claim to.

## R50-05: stop rules, archive and resources. Verified, nonblocking

- **Stop rules.** A Stage A failure breaks out after the scaffold checkpoint, and
  `summarize` returns NO_GO with force NOT_ATTEMPTED. An anchor NO_GO is reported only
  once all 81 preparations exist, because `_anchors` returns INCOMPLETE before that. A
  completed run with no eligible prefix returns NO_GO. Anything else returns
  ABORTED_OR_INCOMPLETE_NO_GO.
- **Terminal boundaries.** The inspector accepts the three terminal boundaries that match
  these cases and nothing else.
- **No partial pass.** A prefix without a terminal, a missing seal, or an `abort.json`
  yields ABORTED_OR_INCOMPLETE_NO_GO. A partial pass cannot be emitted, which is the
  concern Gemini raised.
- **Inspector.** It does not train. It rebuilds the logits from the archived integer
  heads.
- **Windows memory.** The `PROCESS_MEMORY_COUNTERS` layout is correct.
- **Hygiene.** The thresholds are written as `Q(.85)`, `Q(.90)`, `Q(.05)` and `Q(.10)`,
  which turns binary floats into rationals. `Q(.90)` is slightly *above* 9/10, so an
  agreement of exactly 9/10 would fail. That cannot happen here, because the denominator
  is 101. `Q(.05)` is lenient by 3e-18. Use `Q(9,10)`, `Q(1,20)` and so on before
  unlocking.

## Agreement with Gemini

Gemini raised four concerns, and each has a code-level answer.

- **Clean termination.** Stopping cleanly after a shortcut failure is implemented (R50-05).
- **Anchor accuracy.** The anchor stage checks the accuracy of reference signed deviations
  against the targets directly, not only their spread.
- **Resource aborts.** A resource abort cannot become a pass.
- **Inspector isolation.** The inspector is isolated from training.

R50-02 is the one place where a valid run could later *look* invalid. Fix it before
unlocking.

## Disposition

R36-07 remains OPEN. CLAIM-005 remains PROPOSED. Execution remains LOCKED. The next
decision is the author's separate authorization of this bounded preflight, preferably after
R50-02 is fixed.

## CI at `09c10f0`

Checks: success (52878978878). Lean verification and rendered claim links did not trigger,
because the diff is outside their paths.

## Addendum: corrective at `5a6c8ba` (9:20 PM ET)

**No blocking findings.** Astra:S6.7p-01 is reconciled correctly, and R50-02 is fixed. I
have one recommendation that is consequential for the first run (R50-06).

**Reproduction.**

- The four focused test files give 22 passed (20 + 2).
- `plan()` gives sha256 `61cc1548…59dbc`, matching the committed summary. It has 235
  tasks and 13,900 steps.
- Checks run 52882040154 passed. Lean did not trigger, because the diff is outside its
  paths.

**The old schedule is excluded (verified).** The supporting-tangent bound is −.119617697
in exact arithmetic. As an independent check, I ran a random search with local refinement
(40M points) of G over x ≥ .45, 0 ≤ z ≤ x and 0 ≤ w ≤ y. Its maximum is −0.1196375, and
it sits on the boundary at the stated tangent point. So the bound is a valid upper bound
and is well below −ε = −.00122.

The rest of the chain also checks out:

- A·x = .6866 at x = .45, and H(.689) = .8404 > A(1−x)e^a = .8393, so the inverse is
  below .689.
- That gives m_T ≤ 1.3757 < log 4 = 1.3863.
- The bound increases in x for v > .5, because H′(v) = (e^v+1)/2 > e^a.

The original 2,000-step plan therefore cannot reach the .80 C direction. It is right that
the plan summary is kept byte for byte.

**The replacement passes the C direction (verified).** P_t ≤ 1 gives an increment of at
least a(1 − tanh(m/2)) = aφ(m). Since H′ = 1/φ, convexity gives H(m_{t+1}) − H(m_t) ≥ a.
So H(m_T) ≥ T·a = 3.0518 > H(1.6) = 2.7765, and σ(1.6) = .832 > .80, with a numerical
allowance of 6.3e-6. The code asserts the geometry premises (48 rows, h = 5/32, the
exchange symmetry, and the 24 C shortcut correspondences) and they pass. I did not
re-derive the symmetry reduction to m_{t+1} = m_t + a[1 − P_t·tanh(m_t/2)] independently.
I also did not simulate the scaffold on the frozen frame, because that would expose a
Stage A outcome before the registered run.

**R50-02 is resolved (verified).**

- `execution_authorized` is gone from the hashed body, and
  `claim005_nominal_authorization` is not among the hashed modules.
- `run()` validates the record against `plan()` before `Budget` and before any write.
- The record is archived and bound into the seal (`authorization_sha256`).
- `inspect()` reads the archived record, not the current lock, so locking the file again
  no longer breaks inspection.
- One remaining fact: `inspect()` still requires `manifest == plan()` from the current
  hashed sources. Inspection must therefore run at the run's commit. That is intended
  binding, but the run procedure should state it.
- The `approval_reference` should cite the author's actual authorizing message and its
  time.

**Thresholds (verified).** The exact rationals (Q(4,5), Q(1,5), Q(17,20), Q(9,10), Q(1,20)
and Q(1,10)) replace the float literals.

**Workload (fits).** The scaffold is now 4,000 × ~1.1 s ≈ 73 min on the synthetic timing
from R50-03, plus about 20 minutes for everything else. That is about 1.5 h here, against
8 h.

### R50-06: certify the E direction and pair mass before authorizing. Recommendation

The certificate covers **only the C direction**, as its `scope` field says. Stage A also
requires the E direction (≥ .80 / ≤ .20 on the no/yes pair, which has 5 distinct contexts
rather than 2), own-pair mass ≥ .50 and rival mass < .50 at every shortcut, and invariance
within .05. If any of these is just as predictably out of reach at T = 4,000, then the one
pre-registered run would end in an analytically foreseeable Stage A NO_GO. That would spend
the run without learning anything.

I recommend running the same outcome-free check, one of these two:

- **(a)** the analogous lower bound for the E margin, and a final-time bound on own-pair
  mass; or
- **(b)** at least an exclusion test for each condition, like the one that caught the C
  direction.

Record which conditions are certified and which are left to the run. Run the check
*before* the author's execution authorization. It needs no model updates and does not
change any threshold. This is not a blocker for merging the construction.
