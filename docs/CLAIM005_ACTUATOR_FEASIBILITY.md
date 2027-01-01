# Step 6.7s — actuator arithmetic and first-update measurement budget

**Construction only. Execution remains LOCKED. R36-07 OPEN; CLAIM-005 PROPOSED.**
Dependency: Step 6.7r, PR 354, revision 67ad418. Review 56 motivates this
construction. Neither the previous NO_GO records nor the original scorer,
thresholds, histories, network, preparation schedules, or ledger are changed.
No archive-derived numbers or heads are included in this submission.

## 1. Dyadic local update

The candidate actuator is applied to the represented head *after* the matched
ordinary update. The caller must provide a fixed, independently specified
anchor and exposure and the single registered training-prefix vector. This
primitive cannot identify the provenance of those arguments: a future
reviewed runner must enforce it, never read scored banks for intervention,
and retain complete failure accounting.

The rank-one update is the one in Step 6.7r. With integer features Y/64 and
integer weights W/2^40, its exact coordinate movement is

    d_j = 64 Y_j delta / (2 sum_j Y_j^2).

The primitive bounds the input sigmoid using the alternating exponential
series on [-1,0], dyadic outward cuts at 2^-80, and repeated squaring. Its
supported pair-logit magnitude is at most 32. For a certified interior
probability above the anchor, delta is monotone in the original gap because
T'(s) lies in [0,1]; evaluate the two bounding probabilities accordingly.
Before logit evaluation, enclose the target probabilities outward in dyadics,
then apply the positive logarithm series. Round the midpoint of each signed
coordinate movement to the nearest integer weight increment. The same
integer increment is applied with opposite signs to the designated pair rows,
preserving their coordinatewise sum and leaving all other rows identical.

The returned coordinate error is the max distance from each rounded movement
to both endpoints of its exact enclosure. Refuse if this exceeds 2^-38,
if a domain check fails, or if a signed int64 row would overflow. No clipping
of failed inputs or adjustment of exposure is allowed. The one-operation
Frobenius error is bounded by sqrt(2 * width) times the coordinate error;
the older, more conservative sqrt(classes * width) coefficient also suffices.

Both the ordinary step (when nonexpansive) and the exact fixed-anchor actuator
are nonexpansive. Count them as **separate** operations in any lineage error
budget. The old ten-update combined-CE lineage cannot be reused as though
each actuator tick contained only one operation. The fixed anchor is part of
the exact algorithm, not a randomly changing value at each tick. If a future
design interprets its uncertainty as algorithmic uncertainty rather than a
fixed command parameter, that requires an additional error term.

## 2. Measurement-width budget, not an alternative scorer

Let L[h,u](a) denote analytical center log(raw-a) values at the first
post-update clock, for *every* admissible shared absent anchor a. Suppose
external evidence establishes

    |(L[h,0]-L[h,u])/dt - k u| <= eps[h] k u,
    |log(raw[h,u]-a)-L[h,u]| <= r[h,u]

for every endpoint included in the original measurement hull, and supplies a
further rate-unit excess E >= 0 bounding each computed summary's outward
error beyond the mathematical hull. All radii must include measurement
enclosure, numerical coverage and bank/reference disagreement where
applicable. The bank spread is not a standard deviation, and its contribution
must not be dropped even if each bank responds proportionally.

For a summary with coefficients d[h,u] on positive-dose contrasts, set

    q[h,0] = sum_u d[h,u]
    q[h,u] = -d[h,u] (u > 0)
    B(d) = sum_{h,u>0} |d[h,u]| eps[h] k u
           + sum_{h,u>=0} |q[h,u]| r[h,u]/dt + E.

The ideal center is k sum d[h,u] u. This gives an absolute error bound by the
triangle inequality, keeping repeated sham terms combined as in the actual
contrast. For the pool the ideal center is k. For residuals and pairwise
unit differences it is zero. Unit and pool lower bounds must be positive.
Use the existing 10% of the lower pool and the 0.05 absolute residual cap.
All supplied doses and histories must be accounted for. Failed premises or
a failed sufficient test are NOT an impossibility finding.

A synthetic test uses identical small center errors for three histories.
Small hulls admit the mathematical budget; large hulls do not, even though
the same point transfer error is used. The u=1 and u=.3 fixtures check the
shared-sham coefficient cancellation explicitly. These are arithmetic
controls, not qualification results. Review 56's stronger counterexample
(actual scorer failure despite excellent individual transfer) remains a
mandatory independent control on any final runner.

This helper is **not** an interval implementation of the registered scorer.
It gives an inequality on the mathematical support plus a supplied bound on
the scorer's additional excess. A separate helper bounds the Step 6.7f
tight_ruler's extra outward excess without evaluating a trajectory. For
combined coefficient l1 norm J and certified raw offset floor l, half-cell
anchor width h gives Taylor allowance J (h/l + h^2/(2 l^2)). The exact
rational log series adds at most J (n+1) times the maximal 32-term atanh
tail width, where n is the number of halvings needed to reduce 1/l to at
most one. Divide by the actual represented dt and add a conservative final
binary64 outward allowance. The previous independent enclosure can only
tighten the intersection. The helper restricts output magnitude and does
not authenticate its input floor. No change to the scorer is proposed.

## 3. What remains before an operational decision

- Certify the fixed independent anchor, prospective command rate, denominator
  mass and strict activation floor for the complete assigned schedule, not
  merely the first update or the fitted reference population.
- Prove or bound transfer/mismatch, hull radii and the numerical excess on the
  complete relevant roster. Keep failures, including those at larger doses.
  Do not select a rate or prefix using new probe outcomes.
- Preserve the complete full-vocabulary softmax. Conditional direct-C
  equality is built in, but C pair mass and rival mass can move.
- Establish the actual cost of separate ordinary/actuator operations and
  archive/scoring needs within the existing ceiling.
- Require the exact same-actuator plus ordinary-learning comparator and
  retain the previously specified hidden-state and smooth-feedback rivals.
  Apply the same information and fitting rules to each. No direct E
  attenuation, exact conditional C invariance, or successful transfer is
  independent evidence for CLAIM-005. For this frozen head, weak or null
  emergent C coupling is a genuine prospective possibility. Joint
  trajectory, history, recovery and boundary predictions remain admissible
  only where distinguishable from the matched mechanics; a tie or the
  mechanics winning is a legitimate result. If a deterministic mechanical
  comparator already completely predicts the trained-head evolution under
  the information allowed, this apparatus may be useful for measurement
  qualification without offering independent theory-confirming leverage.

No collector, full schedule, authorization record or third attempt is built
here. The aim is to decide if a defensible operational plan exists, not to
guarantee a pass.
