# Step 6.7x — Prospective final synthetic feasibility screen

**Frozen before new trajectories or comparative outcomes.** The plan JSON
is the executable configuration. The author accepted the reconciled protocol
following the independent reviews of PR #364; PRs #365 and #364 are merged.
Do not change the plan after outcomes. No empirical execution, acceptance
criterion, population, sample, score, architecture, or canonical claim status
is adopted. R36-07 OPEN; CLAIM-005 PROPOSED; attempt 003 LOCKED; both NO_GO
records and original criteria stand.

## 1. Search and design-only gates

Use the two off-grid autonomous source laws from 6.7w and a common finite
grid of four initial C/E/A states, two pulse durations, and two relative
first-pulse amplitudes from the JSON. The base force is
delta*(1-A0)*(1-E0)/beta, balancing the initial E derivative. The reference
branch has zero pulse amplitudes. The alternative branch has a fixed
positive first amplitude (fraction of base), followed by two free amplitudes
for the four-pulse matched mode or three for the five-pulse control modes,
and a final amplitude enforcing zero total amplitude. Pulse shape is the
previous sin-squared pulse. Initial guesses for free amplitudes are zero.
Apply the existing pivoted solve to a central-difference Jacobian and a
bounded improving backtrack (14 Newton iterations, 12 backtracks; relative
amplitude cap .9; source integration 32 steps/pulse). Search only observable
preparation endpoint C/E and, for the control modes, the specified integral
null. Record all 96 attempts (2 worlds x 3 modes x 16 grid points), including
failure reasons. No release contrast, latent truth, fit, or score enters
matching or selection.

Audit fixed schedules at 64 and 128 steps/pulse without rematching.
Require C/E endpoint mismatch and control null at most 5e-6 at both
resolutions. Require every sampled C and E in [.102,.898] during preparation
and subsequent common-base-force release through .5 units, as a point
grid guard for the declared [.1,.9] interior. This is not a certified
continuous enclosure; domain failure is retained. Release gate tests
only membership, not comparative contrast. The common base release and
shorter clocks (.1,.25,.5) are deliberately an interior-focused artificial
challenge, not a change to prior experimental endpoints.

For eta=1, report the signed weighted paired integrals of E,
(E-C)+ and min(C,E), their identity residual, unweighted E and C contrasts,
branch hinge-on time fractions and sign crossing, and the common-rate
input-gap absolute value D_eta. Require |D_eta| >= 1e-4 and either a
difference of at least .1 in hinge-on time fractions with a sign crossing
in at least one branch, or both branches hinge-on throughout with weighted
C contrast >=1e-4 in magnitude. The former is the hinge-activation route;
the latter is the interior-history route. The strict active gate is an
illustrative, sufficient screen, not a claim that other patterns cannot
discriminate. All failed necessary-for-this-screen conditions are reported.

Control A requires null **unweighted E integral** (the 6.7k reciprocal A
intent) and nonzero weighted sharp contrast >=1e-4; control B requires
null **weighted sharp integral** and nonzero weighted external contrast
>=1e-4. Both also require endpoint/domain/active tests and equal cumulative
force. No unmatched historical schedule is a substitute. This implements
reciprocal control properties at the declared common eta; separately fitted
rivals are not claimed to satisfy the same kernel identity.

Select by input-grid order only, after all preparation and domain gates;
matched calibration first two successful attempts among initial-state
indices 0 and 1, matched holdout first two among indices 2 and 3; each
control first successful attempt across its own grid. Keep the assigned
six row names even if absent. Never move calibration rows into holdout,
change initial-state partition, replace failed rows or expand the grid.
If either source lacks either calibration row, do not fit that source.
If both calibration rows exist, fit every family and report all assigned
held-out rows, including failures; no incomplete group gets an aggregate.
An incomplete required roster in either source is sufficient to close
INADEQUATE_DISCRIMINATION_FOR_THIS_SCREEN. It is not a theorem of infeasibility
for every interior design. Skip downstream comparison only for absent
inputs; record explicit NOT_EVALUABLE dispositions.

## 2. Forecasting, cadence and error budget

Dense and sparse observations sample the same autonomous source paths at
32 and 1 reading per pulse, respectively, with the same initial C/E/A0,
force and timing metadata for all families at that cadence. Source-only
hidden coordinates and release truth are never provided to fit. All
families forecast paired C/E increments at .1,.25,.5 using the common
base force. Include 6.7w history families and nested endpoint safeguard,
strict four-reading terminal sharp/external and simple relaxation
(gain zero, independent rate), and uncertainty-aware interval-terminal
versions of all three. Independent observable-history and drift
alternatives remain. No penalty, no family selection from holdout.

The uncertainty-aware terminal estimator uses the last observation
interval, from the exact identity
log(C1/C0) = alpha integral A(1-C) - gamma integral E.
Bound C/E continuously over that interval using both endpoint intervals
and conservative cube derivative bounds |C'| <= alpha/4+gamma,
|E'| <= beta*maximum_force+delta/4. Intersect with the cube; use a
constant intersection bound widened by half the interval times the
Lipschitz bound (every time is within half the interval of an endpoint;
use the union envelope of the two widened endpoint intervals).
Bound the positive integral of (1-C) and the integral of E by these
envelopes. If the denominator may vanish, use [0,1] as an uninformative
physical interval rather than pretend observability. Since |A'| <= 4
for the source/rival rate box, the weighted A average differs from the
terminal A by at most 4*dt. Divide interval numerators by positive
denominator interval using all endpoint combinations, widen by 4*dt
and intersect with [0,1]. Empty intersection refuses; otherwise use its
midpoint as a declared interval-based predictor, not a clipped finite
difference. Keep strict estimate/refusal and interval endpoints/width
alongside it. This bound is for a genuine cube-valued rate-bounded latent
trajectory with known coupling and force cap, conditional on input bounds;
it is not an enclosure of numerical integration error. With sparse
dt>=.15, the widening alone exceeds .25 of the A range; require observed
interval half-width >=.25 on each sparse branch for the closure gate.
Still give strict/other competitors the same sparse inputs, never delete
terminal information. For artificial Gaussian logit noise, interval bounds
condition on perturbations no larger than 3 sigma in logit space; record
violations, never assert Gaussian noise is bounded.

All families use common normalized coordinate search (two independent
generic starts, eight rounds; trials scale with parameter count). Preserve
both start endpoints and select by calibration loss only. Dual endpoint
transplants are calibration-only. Record optimizer sensitivity as the
maximum held-out forecast difference of the two calibrated starts (not
a global optimizer certificate), and refinement as max selected coarse to
fine forecast drift plus source drift; no selection on holdout. Include
strict-versus-interval terminal forecast drift when both valid in the
error budget, without treating failure as evidence. Separate raw
matched-only, reciprocal-only and complete roster MSE with all rows retained.
A history advantage over unavailable alternatives is not evidence.

## 3. Frozen closure rule

Only POTENTIALLY_FEASIBLE if **all** of the following hold in both source
worlds on the declared sparse cadence:

1. Complete audited design roster and valid sparse interval-width gate;
   all selected history, opposite law, independent observable competitors
   and uncertainty-aware terminal/relaxation and nested forecasts complete
   (strict refusals retained; no superiority claim from refusal).
2. Source history model has strictly lower RMSE than each nonnested
   alternative (opposite law, affine, accumulator, observable history,
   drift, zero, and interval terminal sharp/external/relaxation plus any
   complete strict variants) on **each** matched, reciprocal and complete
   held-out group; the nested family is disclosed, not required to lose.
3. Each matched and reciprocal group has at least one frozen held-out
   coordinate on which the smallest absolute separation from those rivals
   exceeds 3 times the combined diagnostic error envelope, AND the
   optimistic Bonferroni-adjusted single-coordinate 80% known-SD normal
   power calculation is <=300 pairs at s=.003 using the residual gap after
   subtracting 3 times the error envelope. Also report s=.001,.01.
   The envelope sums the maximum two-start optimizer sensitivity,
   coarse-to-fine model and source refinement, and complete strict/
   interval terminal forecast differences in the relevant row. Add the
   maximum full-history/interval rival forecast shift under seeded
   logit-scale stress (16 draws each at 0,1e-4,1e-3), and require at least
   15/16 complete draws per tested family/row at each level. This is
   deliberately conservative point sensitivity, not a rigorous global
   numerical or statistical bound. Alpha .05 with Bonferroni over all
   24 held-out coordinates per world (two-world closure requires both).
   Candidate coordinates are diagnostic, not registered primary outcomes.
   Show dense results alongside sparse. If any requirement fails, state
   INADEQUATE_DISCRIMINATION_FOR_THIS_SCREEN, including reason(s). No
   threshold, search budget, cadence, or roster may be relaxed.

Even a positive synthetic screen only recommends independently reviewing
a candidate instrument and separately authorizing a variance investigation.
No empirical learner, power estimate, A/A pilot, or attempted execution is
authorized. Failure closes the examined synthetic design branch rather than
proving absence of history or changing the mathematics.
