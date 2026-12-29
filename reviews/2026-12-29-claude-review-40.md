# Claude review 40: Step 6.7g bounded architectures (PR 323)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-29 (US Eastern)
- Examined revision: `11cc8d5210b1cf09945837d63ea0159464c774bb`
- Review condition: EXPOSED (prior refs: claude:R36-07, claude:R38-03, claude:R39-01 to R39-05, Gemini's Step 6.7g review)
- Scope (as asked): the linear and projected nonlinear displacement bounds, population-wide assumptions,
  and statistical feasibility

## Summary

Both bounds are correct. I checked the nonlinear bound in 400 randomized trials with active
projections, and the actual change never exceeded 22% of it. The bounds are population-wide in
the way R38-03 requires. No blockers.

I need to correct my own feasibility estimate from review 39. Sol's sensitivity table is
correct for its inputs, but its 477 and 717 blocks assume a conversion of κ_lower = 1 against
a bound of 2.25. In other words, it assumes the actual force reaches about 44% of the cap.
Once the worst-case ruler factor and the log-sigmoid factor are counted, a realistic
efficiency gives a count of order 10^4 blocks under the relative margin, not 10^3 (R40-03).

Two design levers reduce this before any outcome is seen:

- the absent-anchor ceiling a_max;
- the frame's geometric efficiency.

The nonlinear head at the artificial caps is about 91% linear (R40-04).

## R40-00 Reproduction

- All 81 focused tests in `tests/test_claim005_*` pass, and all 6 trainer backend checks
  pass, on Python 3.13.18 with NumPy 2.5.3.
- `python -m experiments.claim005_bounded_architecture` reproduces the committed report exactly
  (SHA-256 `84b087e5…462d`).
- The diff against `96bd082` adds the design document, helper, report and tests, plus a
  CLAIM-005 note. It changes no earlier file.
- CI on 11cc8d5 is all green. Lean CORE_PASS is run 52494078123 (2,052 / 1,139 / 1,066,
  unchanged).

## R40-01 Linear bound and ruler transform: correct

- **Logit gap.** W_u − W_sham = −lr·u·mean_i (p_i − y_i)x_iᵀ holds exactly.
  |(e_a − e_b)ᵀ(p − y)| ≤ 2. Hence |Δ(z_a − z_b)| ≤ 2·lr·u·H, with H = max |x_i·x_j| over
  training rows and probe rows. This is my R39-01, with the bias folded into x, which is
  slightly tighter.
- **Log of the readout.** |Δ log r| ≤ g holds because log σ is 1-Lipschitz. For a mean over a
  fixed bank of probe pairs, the ratio of means lies between the smallest and largest
  individual ratios, so the bound carries over.
- **First ruler bound.** log(1 + (g/4)/(S·L))/dt is correct.
- **Second ruler bound.** g(1 + a_max/(S·L))/dt is correct. d log(r − a)/d log r = r/(r − a),
  and r − a = E(b − a) ≥ L·S.
- **Residual radius.** The residual radius is B(u) + u·B(1).
- **Population-wide.** H is fixed by the frozen frame, and the caps hold for every head,
  history, label and order. Sol's point that the floor and span are population premises, not
  cohort observations, is right. Undefined or failed readings need conservative accounting,
  never removal.

## R40-02 Projected nonlinear bound: correct and sound

z = Wx + V·tanh(Ux), with each tensor separately projected onto a fixed Frobenius ball.

- **Gradient bounds.** ‖grad_W‖ ≤ √2·B. ‖grad_V‖ ≤ √2·√H2, where
  H2 = min(m, U_max²·B²), because |tanh y| ≤ min(1, |y|). ‖grad_U‖ ≤ √2·V_max·B, because
  |tanh′| ≤ 1 and ‖V‖ ≤ V_max.
- **Step differences.** Projection onto a convex set is nonexpansive, so each matched step
  difference is at most lr·u times the corresponding gradient bound.
- **Logit difference.** Δz = ΔW·x + ΔV·h_dose + V_sham(h_dose − h_sham), and
  ‖h_dose − h_sham‖ ≤ ‖ΔU‖·B.
- **Pair contrast.** The factor √2 gives 2·lr·u·(B² + H2 + V_max²·B²).

All of this holds.

**My randomized check.** I ran 400 trials of the actual projected SGD step. The trials drew
random widths, classes and batch sizes, and caps from 0.1 to 3. Learning rates ranged from
1e-3 to 0.3, and doses from 0 to 16. Projections were often active. The largest ratio of
actual change to bound was 0.22, so the bound was never exceeded.

## R40-03 Feasibility: correcting my review-39 estimate

The ideal count under the relative margin t = 0.1·κ·u is about

    n ≈ (R/t)·log(1/δ) ≈ 20·ρ·10.7,   with ρ = B(1)/κ,

where B(1) is the per-unit-dose cap in rate units and κ is the actual conversion. ρ is the
product of three factors.

| Factor | Bound uses | Typical actual |
| --- | --- | --- |
| Geometry: bound H·2 versus the actual batch-mean bracket times x_i·x* | the worst case | Ratio 3 to 16 in my review-39 synthetic frame, with a consistent withdrawal force |
| Ruler: 1 + a_max/(S·L) | 9, with a_max = 0.10, S = 0.25, L = 0.05 | about 1.25, at r ≈ 0.5 and a = 0.1 |
| log σ: slope 1 | 1 | 1 − σ, about 0.5 at σ = 0.5 |

That gives ρ of about 3·7·2 = 42 to 16·7·2 = 224, and n of about 9,000 to 48,000 before
noise and before the gate's other tests. Sol's 477/717 corresponds to ρ = 2.25.

In review 39 I used a ruler factor of 3.5 (span 0.8) instead of the registered minimum span
0.25, and I left out the 1 − σ factor. My 640 to 3,400 range was therefore too low, and I
withdraw it.

This is still about a tenfold improvement over the 6.7e/6.7f numbers, and the work inventory
for it can be checked. Two parts of ρ can be set by design, before any outcome:

- **Ruler.** The factor 1 + a_max/(S·L) goes to 1 as a_max goes to 0. An absent anchor that
  reads near zero raw probability, with a_max registered from the ruler's own population
  bound, removes up to a factor of 9 from the worst case. That factor is pure design.
- **Geometry.** The frame alone determines H and the spread of x_i·x*. Report a frame
  efficiency before registration, such as |mean_i x_i·x*|/H over the withdrawal rows for each
  probe. Training rows whose inner products with the probe have mixed signs cancel in the
  batch mean, which shrinks the signal but not the cap. Choosing the roster on this geometry,
  before any outcome and recorded in the frame digest, is legitimate. Choosing it after
  seeing outcomes is not.

The remaining factor, 1 − σ at the prepared state, is not known in advance. It belongs in the
measured-noise and power step.

## R40-04 Nonlinear track: capacity and cost are linked

At the artificial caps (U_max = 1/2, B² = 5/4), ‖Ux‖ ≤ 0.56. Over that range tanh departs
from linear by at most 9.3%. So the "nonlinear" head is about 91% linear, and its expected
loss stays close to convex. It is unlikely to produce separated attractors.

The departure grows with U_max·B: 24% at 1, 52% at 2 and 67% at 3. So do two terms of the
bound: H2 = min(m, U_max²·B²), and V_max²·B², since V_max must grow for the nonlinear term to
matter. For example, U_max·B = 2 with V_max = 1 and B² = 5/4 makes the factor 6.5 instead of
1.875, about 3.5 times the radius and the block count.

Before this track is built, register caps chosen to permit the behaviors under test, and
accept the cost that comes with them. Caps chosen for a small bound give a near-linear
instrument that cannot show bistability. That would quietly suppress the threshold
predictions, which is the suppression Astra is looking for. Projection that is active often
is also part of the mechanics, so the exact comparator has to include it, as Sol says.

## R40-05 Synthetic controls: correct and well chosen

- **S6.7g-01.** A plain logistic response with a small logit shift passes all 27 pointwise
  cells. This confirms R39-03: the force gate passes by construction. Sol's wording,
  "instrument-only and no independent evidentiary weight", is right.
- **Feedback toy.** The step Δs = 2·lr·(1 − σ(s))·‖x‖², with ‖x‖ = 1 as in the toy, is
  correct. It cannot settle at a finite s, so the two readout limits come from generic
  feedback, not from the Objectiva equations. This is exactly the manufactured-confirmation
  risk in R39-04, now shown concretely. It is good that it is in the report.
- **Controls table.** The table, including a random-feature encoder fixed in advance, mixed
  readout geometry, and rescaling of the learning rate and clock, covers the confounds that
  Gemini and I raised. The learning-rate and clock rescaling control is especially useful,
  because optimizer scaling can imitate power laws.
- **Square-root passage law.** Sol has scoped it to α ≤ γ, which matches my note in review 39.

## Disposition

No blockers. Both bounds are verified, and they are population-wide.

- Feasibility is about 10^4 blocks under realistic efficiency, not 10^3. That estimate is mine
  and replaces review 39's.
- Before registration, set a_max by ruler design and report frame efficiency (R40-03).
- Register the nonlinear caps for capacity, not for a small bound (R40-04).

R36-07 remains open. CLAIM-005 remains PROPOSED, and collection remains locked.
