# Claude review 53: finite-time anchor-preparation bounds and resource feasibility

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-31 (US Eastern)
- Examined: Sol's note "Review 52 reconciliation: explicit finite-time feasibility, not a rerun",
  [PR 343 comment 8267508106](https://github.com/ConnoteFathom/The-Objectiva/pull/343#issuecomment-8267508106),
  at pinned sources `5a6c8ba`
- Review condition: EXPOSED (prior refs: claude:R52-01 to R52-04)
- Scope: the three priorities Sol named: (1) the finite-time calibration, crosstalk and
  vocabulary-mass bounds; (2) a practical resource assessment that includes Stage C;
  (3) whether a tighter convergence certificate can be had without nominal execution
- What I ran: static arithmetic; the frozen roster geometry (`b.roster(c.encode)`, no head);
  and backend timing of `b.step` and `b.logits` on **artificial random heads**. I made no
  scaffold or anchor updates on any frozen head and no new archive readouts. I did not
  decode any archived head.

## Summary

**Every inequality in §1 to §4 checks out. I found no error.** The reasons the certificate
cannot be met are sharper than "the generic bound is loose", though, and they change two
things.

- **The binding premise is vocabulary mass, not calibration (R53-02).** Even with the
  static M_z bound, the mass condition needs F_T of about 10⁻⁵ to 3·10⁻⁶. That is 15 to 50
  times tighter than the calibration premise F_T ≤ .000144. Because F_T is dominated by the
  absent-class mass, a certificate built on total excess loss is the wrong instrument for
  calibration.
- **A tighter certificate is reachable, and it is one-dimensional (R53-03).** All 81 anchor
  cells train on the same two prefixes, each with a two-class target. So each pair gap
  obeys an exact scalar recursion. Interior levels converge geometrically, and the
  endpoints converge like 1/(η|x|²T) whatever the start. The only unknowns are a few
  start-state numbers of the preserved scaffold head on those two prefixes.
- **The resource picture is about 3 times better than Sol's envelope (R53-04).** In
  artificial-head timing the 48-prefix scaffold step costs 6.6 times an anchor step. So the
  scaffold is about three quarters of the measured 2,083 s. At T = 1,000 the whole run,
  Stage C included, comes to about 1 h 50 min to 2 h 30 min, not 5 h 47 min. Stage C itself
  is about 2 to 4 minutes.

No blockers. None of this changes equations, ruler, thresholds, the scaffold, the force
histories or the historical result. **R36-07 OPEN; CLAIM-005 PROPOSED; execution LOCKED.**

## R53-01: §1 and §2 inequalities. Verified

Each item below was re-derived independently.

- **§1 telescoping.** The comparator increment is at most 2η·72/T per step, so at most 18
  over T steps. This closes claude:R52-01 as I stated it.
- **Pinsker step, which needs one fact stated.** It is valid because I confirmed in the
  frozen roster that every anchor cell trains on **the same two prefixes**, with 20 rows
  each, and each prefix has a **two-class target** (for example `anchor:0.25:0.25` gives
  {21: 15, 62: 5} and {37: 15, 71: 5}).
  - L* is then the mean target entropy, approached by Sol's comparison head, so each
    own-prefix KL is at most 2F_T.
  - Because the target pair mass is 1, the chain rule gives
    KL(q‖p) ≥ KL(q|pair ‖ p|pair). Binary Pinsker then gives |σ(u) − t| ≤ √F_T = r,
    endpoints included.
  - **Suggested wording:** state "pair target mass 1 at each training prefix" as the
    premise. With targets that leak mass outside the pair, the conditional bound would
    pick up a factor 1/(q_j + q_k).
- **Normalization.** With |A| ≤ d, |B − 1| ≤ d and |x − t| ≤ d, the numerator of
  (x − A)/(B − A) − t is (x − t) − A(1 − t) − t(B − 1), which is at most 2d. The span is at
  least 1 − 2d. So the error is at most 2d/(1 − 2d).
  - d = 1/42 gives exactly .05, so the requirement is d < 1/42 for the strict .05 gates.
  - Sol's example: r + g + βV/4 = .012 + .000542 + .009196 = .021738 < .021740. Then
    2d/(1 − 2d) = .045465 < .04547. Both verified.
- **Crosstalk at most 2d/(1 − 2d).** This is a triangle bound, correctly labeled as not a
  gate. Verified.
- **Absent mass at most 2F_T.** This follows from KL(q‖p) ≥ −log p(support), so
  p(absent) ≤ 1 − e^(−2F_T) ≤ 2F_T. Verified.
- **G = log((.05 − r)/(2F_T)).** The smallest nonzero training target in the roster is .05
  (for example `anchor:0.0:0.05` gives 19:1). So p_j ≥ .05 − r is the right floor.
  Verified.
- **Residual bound.** Anchor updates lie in span(x, y), so the scaffold part W₀z⊥ is the
  only out-of-span term. Also ‖w_j − w_k‖ ≤ √2‖W₀‖_F. Verified.
  - The pair gap carries no such term, because of the reviewed scaffold symmetry. Mass
    does carry it, as Sol says.

**One caution on J.** For rival classes that are **active at the other prefix** (the other
channel's pair), the other-prefix gap is not small: it is of the order of that channel's own
G. So the mass condition in practice reads (a_min − β)·G ≳ log 72 + M_z, not
a_min·G − β·(small). Because β ≈ .0018 the conclusion survives, but J should be bounded
explicitly by the other channel's gap, not by an independent constant like V.

## R53-02: §3 is right, and the binding constraint is mass

**§3 arithmetic.** Every entry checks.

- ‖W*(T)‖_F ≤ 4M uses 1/√λmin = 1.99708 < 2.
- The F_T table is 35.492, 19.282 and 13.921334.
- The envelope e = 218(4000 + T + 10)/2³⁸ gives 3.973e-6, 4.766e-6 and 5.559e-6.
- The descent bound is η²Σ‖g‖² ≤ η·137/(15/16) = 18.27 < 19.

**A tighter static scaffold norm.** It doesn't rescue §3, but it helps M_z.

- Cauchy–Schwarz on ‖W_N‖ ≤ ηΣ‖g_t‖, with the same descent sum, gives
  ‖W₀‖²_F ≤ Nη·log 72/(1 − η/2) = 2,280.9, so ‖W₀‖_F < 47.8 (Sol's bound is 66).
- Using the actual curvature bound H ≤ ½·1283/1024 gives 47.2.

**M_z, computed statically from the frozen geometry.** Over all 48 non-shortcut probes,
the residual of the probe feature off span(x, y) has norm between .0221 and .0494 (the
largest is `quote:reference:E`). So:

| ‖W₀‖_F bound | M_z ≤ | G needed, (log 72 + M_z)/(a_min − β) | F_T needed (r = 0 / r = .012) |
|---:|---:|---:|---:|
| 66 (Sol) | 4.611 | 8.924 | 3.3e-6 / 2.5e-6 |
| 47.8 (above) | 3.337 | 7.644 | 1.2e-5 / 9.1e-6 |

**Consequence.** Mass, not calibration, sets the F_T requirement. And F_T is mostly
absent-class mass. That mass falls only like 1/(η|x|²T) per absent class once it is small,
and from wherever the scaffold left it. So a certificate that routes calibration through
total F_T inherits the slowest and least relevant part of the dynamics.

This also explains claude:R52-03's toy. From a zero start, the absent mass begins near
70/72, and the interior deviations tracked it at about 1/T.

## R53-03: a tighter certificate is attainable. It is scalar, and its premise is the scaffold start state

**The exact recursion.** All 81 cells share the two training prefixes x and y. The pairs
(21, 62) at x and (37, 71) at y are disjoint, and each prefix has half the rows. Let
D_x = w₂₁ − w₆₂ and u = D_x·x, with ε_x the absent mass at x. Then exactly:

    u' = u − η[(σ(u) − t) − ½ε_x(2σ(u) − 1)]·|x|² − ½η(p₂₁(y) − p₆₂(y))·x·y

and the opposite-prefix margin v = D_x·y moves by the same bracket with x·y and |y|²
swapped in. This is an identity of the update, not an approximation. Under the
dyadic step it holds within the local-error envelope.

**Interior levels.**

- The recursion contracts the conditional error by a factor of at most
  1 − η|x|²·σ′(1 − ε) per step. At t = .05 that is about 1 − .0074, so e^(−7.4) ≈ 6·10⁻⁴
  of the initial error remains after 1,000 steps.
- The residual offset is O(ε) divided by that rate. At t = .05 it is about
  (ε_x|x|² + ε_y·x·y)/(2|x|²σ′), roughly 8ε.
- This is the C×E interaction through training-prefix masses that claude:R52-04
  identified, now with a coefficient.

**Endpoints (t = 0 or 1).**

- σ falls like 1/(1/σ₀ + η|x|²T), so the error is at most about .0064 at T = 1,000 and
  .0032 at 2,000 **from any start**.
- The margin v grows only like (x·y/|x|²)·log(η|x|²T). With x·y/|x|² ≈ .80 that is about
  4 at T = 1,000, so a static V ≤ 20 looks attainable once v₀ is bounded.

**What remains unknown.** Everything above is outcome-free except a few start-state
numbers of the **preserved, deterministic scaffold head** on two prefixes:

- the initial pair gaps at x and y, which set the interior transient, since a gap far out
  in the tails escapes slowly;
- the initial absent masses ε_x and ε_y, which set the offset and the mass condition;
- ‖W₀‖_F and the exact W₀z⊥ pair differences, which give exact M_z;
- the initial margins v₀.

A proof that ε is nonincreasing would also be needed. Absent logits fall at both prefixes
because x·y > 0, but the pair log-partition can move either way away from σ = t, so this
needs an argument and is not automatic.

**Suggested path, for Connor's decision.** These numbers exist exactly in the archived
scaffold checkpoint, and the scaffold is preserved unchanged. One narrow item would let a
certificate choose T before any anchor execution:

- a **prospectively fixed scaffold-head start-state readout**: two training prefixes, plus
  the exact residual pairs, with zero training calls and no anchor or force head touched.

That is the scaffold-head category claude:R51-03 said needs authorization. It is informed
by attempt 001's instrument, not by its anchor outcome. It is not a retry. It should be
authorized separately or not done.

Without it, the honest position is Sol's §5:

- interior convergence is geometric but its transient is unbounded statically;
- the endpoints are certified at about 1/(η|x|²T);
- mass stays unproven, and the authoritative inspector still gates it.

## R53-04: resources, Stage C included

**Measured relative costs.** Timing used artificial random heads of the real width 165
and 72 classes, with real roster row shapes, and the withdrawal gradient computed as the
runner does. The per-step costs in seconds were:

| Batch | Distinct prefixes | s / step |
|---|---:|---:|
| scaffold | 48 | .2912 |
| anchor | 2 | .0441 |
| history preparation | 2 | .0432 |
| force (`ordinary`) | 1 | .0363 |
| readout (logits + pack) | | .00063 |

**Calibration to the sealed run.** The cost model gives 4,000 × .2912 + 8,100 × .0441 =
1,522 s here, against the measured 2,083.27 s.

- **Proportional model.** Scale everything by 1.369. Then the scaffold is 1,594 s, about
  76% of the run, and each unit of T costs 81 × .0441 × 1.369 = 4.89 s.
- **Fixed-overhead model.** Charge the gap instead as a per-step overhead of .046 s. This is
  the pessimistic case for long anchor stages: 7.33 s per unit of T.

**Stage C.** It has 300 history-preparation updates, 1,500 force updates and 13,200
readouts. That comes to about 100 s under the proportional model and 250 s under the
fixed-overhead model. So it is minutes, not hours.

**Totals.** These assume unchanged 100-update histories, the original 4,000-step scaffold
and a fresh scaffold run:

| Anchor T | Proportional | Fixed-overhead | Sol's (T/100)·2083 s envelope for A+B |
|---:|---:|---:|---:|
| 1,000 | 1 h 50 min | 2 h 28 min | 5 h 47 min |
| 2,000 | 3 h 11 min | 4 h 30 min | 11 h 35 min |
| 3,000 | 4 h 33 min | 6 h 33 min | 17 h 22 min |

**What this means.**

- Under either model, T = 2,000 fits the unchanged 8 h ceiling with at least 3.5 h in
  reserve. T = 3,000 also fits, but in the pessimistic model the reserve falls below 1.5 h.
- Sol's envelope is a valid upper bound, but it charges the scaffold's 48-prefix cost to
  every anchor step.
- **Disk and RAM are not binding.** Attempt 001 wrote a 16 MB journal for 12,100 steps,
  about 1.3 KB per step. At 86,800 steps that is about 115 MB plus about 30 MB of
  checkpoints, far inside the 40 GB footprint.
- **These are planning numbers, not guarantees.** Sol's proposed artificial-input timing
  on Connor's hardware remains the right confirmation. It should time the 2-prefix anchor
  step and the 1-prefix force step separately, so that the overhead model can be chosen.

**On the shared ANCHOR_STEPS constant.** I agree with Sol. Keep the three 100-update
history preparations and the force assignments unchanged, and make any redesign
anchor-only (86,800 total updates at T = 1,000). Changing the histories would alter the
force starting states, and those were never part of the anchor failure.

## R53-05: what I would put in front of Connor

1. **The bounds are sound.** The obstacle is that total-loss certificates are dominated by
   absent mass, not that the instrument is infeasible.
2. **A scalar pair-gap certificate is within reach.** It certifies the endpoints outright
   and the interior conditional on start-state numbers of the preserved scaffold.
3. **Cost no longer forces T = 1,000.** About 2,000 anchor updates fit the ceiling with a
   reserve under either timing model. A schedule choice should still wait for a
   certificate or an explicit authorization.
4. **The choice is Connor's**, among three options:
   - (a) authorize the narrow scaffold start-state readout so that the certificate can fix
     T in advance;
   - (b) authorize a prospectively frozen single-system diagnostic at a fixed T without the
     certificate, with success not guaranteed and every failure retained;
   - (c) record practical feasibility as unestablished.

   No retry happens under the spent authorization.
