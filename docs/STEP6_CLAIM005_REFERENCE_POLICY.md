# Step 6.7m — Signed reference-only candidate and alternative ruler

**Status:** authorized for construction and independent examination by
Connor M. Craven, December 29, 2026. Neither this policy nor the
alternative ruler is adopted. No collection, sample registration, or
empirical verdict is authorized. CLAIM-005 remains PROPOSED.

## 1. Obligation and scope

[Astra:S6.7l-03 and Claude:R46-02/03](STEP6_CLAIM005_MEASUREMENT.md#6-review-46-corrective-reconciliation)
identify a structural qualification barrier when independently sampled
reference anchors must lie wholly inward of their own uncertain mean
anchors. On equally sized fit and verification cohorts, the stated
Hoeffding procedure bounds the probability by at most approximately
3.54% at illustrative alpha .01, under the common-population assumptions. This is not an empirical
qualification rate. Increasing the two cohorts proportionally does
not remove that bound.

The author authorized a separate signed reference-only candidate. An
instrument should demonstrate accuracy regardless of the sign of a
reference error. The governing equations, calibration estimand, strict
trajectory unit and floor conditions, and registered margins are not
changed. No existing verifier or force function is replaced.

## 2. Signed reference scores

Over the simultaneous raw-coordinate and shared anchor rectangle let
the diagnostic score be (r-a)/(b-a), with minimum span 0.25 as before.
For any intended reference level t, report the signed deviation from
t, without clipping. A score below zero or above one is not a state
coordinate, is not a force measurement, and is never used in a log.
Each argument separately has a derivative of fixed sign (or zero)
with the others fixed, since the denominator is strictly positive.
Thus the complete rectangular range is attained at corners. Compute
these rationally and round outward, including the subsequent
deviation and comparison intervals.

The only proposed policy change concerns independent anchor
verification, including the bank-versus-reference checks on those
anchors. The archived full logits, designated response pair,
unconditional pair/rival mass, independent held-out shortcuts,
reference deviations and every assigned cell/role remain required.

| Check | Preexisting criterion preserved |
| --- | --- |
| Complete ruler separation | Lower span at least .25 |
| Reference accuracy | Entire signed deviation within ±.05 at every assigned level |
| Worst balanced binary accuracy, per independent block | Mean at least .85, adjusted lower bound strictly above .80 |
| Bank agreement | Fraction at least .90 within .05 |
| Intermediate bank-reference deviation | Maximum at most .05 |
| Pair and rival mass | Pair lower bound at least .50; rival upper bound strictly below .50 |
| Shortcut context, marker and response-mapping controls | Original .80/.20 directional and .05 invariance criteria |
| Force trajectories | Original strict unit-domain and positive floor, no signed exception |

The difference of independently enclosed scores is conservative even
when a common ruler produces correlated values. This construction
does not claim the tightest interval. One independent archive block
is one unit; no probe cell or bank is counted as an independent draw.
An invalid ruler or mass/deviation failure retains the complete roster;
the fixture gate cannot pass by deleting a failed reading.

The archive-facing candidate reconstructs fit and verification archives
against the frozen plan, binds their digests and recomputes raw and
signed intervals rather than accepting caller-supplied summaries.
Returned status remains POINT_ONLY or INCONCLUSIVE. A fixture gate
is only a diagnostic, not permission to qualify an instrument.
The original verify_instrument, bank_bounds and force pipeline remain
untouched. No empirical measurement coverage is claimed from
represented-logit enclosures alone.

## 3. Reproducible artificial results

The [synthetic report](../experiments/claim005_reference_policy_report.json)
uses anchors [.099,.101] and [.899,.901]. For exact represented raw
.10 and .90, the signed deviations are about [-.001253,.00125] and
[-.00125,.001253]. Raw .04 and .96 fail the unchanged .05 margin in
opposite directions. The complete 101-cell by four-role by
two-channel roster (808 rows) is retained. The old force-domain path
is INCONCLUSIVE on the boundary example. Repeated copies of an
artificial block summary test the arithmetic of the legacy accuracy
gate; 128 such copies are not independent observations or a sample
recommendation. Full archive replay with an unqualified ruler
retains all cells and cannot pass the fixture gate.

## 4. Variance-adaptive ruler candidate (R46-03)

The existing eight-event Hoeffding ruler is preserved. A separate,
unadopted empirical-Bernstein alternative for the same independent
block endpoint means uses the bounded-data theorem underlying the
existing force design. The lower endpoint mean bounds the true mean
from below; the upper endpoint mean bounds it from above. With
complete fixed independent [0,1] endpoint samples, the sample
variance uses n-1, with conservative x=log(32/alpha) for eight
endpoint events. The radius is

    sqrt(2 V x/n) + 7 x/(3(n-1)).

Rational arithmetic and outward log/square-root enclosures protect
the numerical calculation. Dependence between four anchors and their
interval endpoints within each block does not require independence.
The [0,1] restriction applies to population mean raw probability
bounds, never to an individual signed difference. The alternative
uses the same underlying population estimand; it must not be chosen
after inspecting verification or confirmation performance.

At illustrative n=10,000, alpha=.01, artificial alternating raw
values with SD approximately .01 give a Hoeffding radius .018282
and a conservative alternative radius .002285. These are fixed
artificial values and not evidence of achievable empirical precision,
variance, sample size, or power. The more conservative log factor
compared to a minimal one-sided family is intentional. The candidate
is not invoked by the archive reference verifier. Either ruler
requires independent review and a prospective joint alpha allocation
with the verification and force procedures; no such allocation is
adopted here.

## 5. Disposition under the accelerated completion protocol

| Obligation | Disposition |
| --- | --- |
| Astra:S6.7l-01/02 | Separate Step 6.7l corrective submission |
| Astra:S6.7l-03 / R46-02 | Reviewed-policy construction candidate; adoption not asserted |
| R46-03 | Unadopted variance-adaptive ruler candidate |
| R46-04 | Continuous-dose validity refinement, not a precision gain |
| R36-07 | OPEN: actual population support, numeric-backend certification, measurement coverage, joint power and cost |
| Empirical registration and execution | Unauthorized |

Next examine the candidate against the unchanged margins and the
common-population probability argument; then reconcile the ruler,
population generation, numeric backend and cost as one qualification
feasibility package. Do not expand optional Ambiture investigations
before these ledger prerequisites are resolved.

Step 6.7n separately examines shared-ruler cancellation and the joint
resource budget; the original candidate and report remain reproducible.
See [joint feasibility](STEP6_CLAIM005_JOINT_FEASIBILITY.md).
