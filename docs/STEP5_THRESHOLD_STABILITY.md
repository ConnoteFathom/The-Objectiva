# Step 5.1 — Threshold stability and strict force comparison

Scope: Astra:R1-07 (Vanature stability near the critical force), plus the
same threshold-rounding issue in Algorithm 1's strict global-return shortcut.
No governing equations, Lean proofs, claim statuses, or empirical interpretations
are changed. The historical experiment rerun is separate.

## Reproductions and correction

For parameters (3, 1, 1, 4, 1), the exact critical force is 3/4.
At the binary64 value immediately below 3/4, rounding the upper Vanature
root to E = 3/4 makes the old transverse growth calculation return zero,
and the old stability flag is false. The real transverse rate for the
represented inputs is strictly negative. The corrected calculation gives:

| Force | Transverse rate (approximate) | Strict linear stability test |
| --- | --- | --- |
| nextafter(0.75, 0) | -2.2204460492503128e-16 | stable |
| 0.75 | 0 | undecided |
| nextafter(0.75, 1) | 2.2204460492503136e-16 | unstable |

The exact discriminant of the face equilibria, 1 - 4 beta lam/delta,
determines their existence and collision. The smaller root uses a
rationalized expression. The transverse eigenvalue uses an algebraically
rationalized difference where cancellation would otherwise hide its sign.
The E,A-block trace is negative; its determinant has the sign of the
signed root gap for positive E. The small block eigenvalue is calculated
as determinant divided by the larger-magnitude eigenvalue. The local flag
uses the signs before floating-point output rounding. A zero eigenvalue
with no positive eigenvalue is undecided by the strict linear test, not
a nonlinear stability classification. The other equilibrium classes
continue using their existing numerical procedures.

A second reproduction uses parameters
(9.768156408692516, 8.687225345379074, 8.642830899463286,
1.5659829459089694, 6.405358552433886), initial state (0.01, 0.9, 0.1), and
force 0x1.6fcc80645d223p-5 (binary64 hexadecimal). This is the float just
above the old rounded lambda_c, but strictly below the exact threshold.
The old certify(..., n_max=0) returned Asis at time zero through Theorem 3.
The corrected call returns Undecided; an adjacent force strictly above the
exact threshold retains the immediate Asis shortcut. Constant schedules
and bare constant values are both tested.

## Scope and numerical limits

Exact rational arithmetic here applies to finite represented inputs and to
the threshold and face-sign comparisons, not to unknown physical parameter
values. Displayed equilibrium coordinates, rates and eigenvalues remain
approximations. The code does not enclose integration error, prove all
floating-point regions or schedule bounds, or classify nonlinear critical
stability. Extremely small positive rates may still round to displayed
zero. The existing rounded lambda_c remains available for display and
historical sample-grid generation; it must not be used as an exact sign
oracle. The CLI now uses the exact threshold relation in its label.
Historical output tables and other research-helper comparisons are not
reclassified here; they remain subject to the separate rerun and review.

Tests include adjacent floats in both coupling regimes and at equal
coupling, rounded discriminant collisions, small-root cancellation,
1,800 seeded rational-oracle comparisons, and the strict return shortcut.

## Corrective review amendment — Astra:S5.1-01 and S5.1-02

The initial correction exposed a separate defect in the older region tests.
For (6, 5, 5, 1331, 1), the exact threshold is 66. With the initial
state (1e-18, 0.5454545454545455, 0.4545454545454545) at force 66,
the first candidate issued Vanature at t = 0. The floating-point V witness
rounded both sides of its force inequality to 330. Exact evaluation of the
supplied point instead gives a negative difference of about 9.15e-15.
For (4, 1, 3, 49, 1), (1e-18, 0.5714285714285715, 0.4285714285714285)
at force 12, the same defect occurs in the baseline and first candidate.
Both exact equality trajectories must return under Lasting.home_at_lc
(alpha > gamma and 0 < C initially).

R1, R2, and V now evaluate all their products, complements and inequalities
with exact rational arithmetic on the finite supplied numbers, preserving
strict and weak inequality directions. The n = 0 witness uses the
original initial state rather than its log/exp round trip. As a separate
necessary-condition check (Return.v_needs_low_force), the fast certifier
will not issue V unless the upper comparison force is strictly subcritical.
Both reproductions now return Undecided with a zero-step budget (constant
value or Constant schedule). This is not an alternate mathematical outcome:
the strict-shortcut certificate remains deliberately conservative at equality.
The existing interval-based certifier is unchanged. Exact witness arithmetic
does not make the fast certifier's numerically propagated enclosures rigorous;
it does not enclose log/exp, accumulated integration, or force-schedule error.

The let-go-rest helper now uses the same exact discriminant and transverse
sign as the upper face. Positive force and positive discriminant guarantee
the exact upper root lies strictly between 1/2 and 1. No decision uses its
rounded coordinates. At the float below 0.75 for (3, 1, 1, 4, 1),
the helper returns the stable upper face; at force 44 for (11, 1, 4, 225, 1),
it refuses the zero-transverse-rate rest. Both equilibrium display paths
use the complementary root for A, avoiding cancellation at tiny force.
These coordinates remain approximate, and downstream finite-time
destination checks are not certified by this change.

The six additional regression tests cover both false certificates, both
let-go discrepancies and the fold, exact and adjacent region boundaries,
false positive R1/R2 witnesses and seeded rational-oracle comparisons for
all three predicates. Claude's discriminant identity is documented in the
code. His remaining rounded research-helper comparisons (R18-04) stay
with the separately authorized historical rerun, not this amendment.

## Second review amendment — Claude:R18-08 and R18-09

CI at revision 6165ea6 failed on the R2 edge fixture in
`tests.test_lean.Return.test_r2_edge`. The represented point from the
seeded fixture could lie outside the weak force inequality even though
its rounded products compared equal. The exact decision was correct.
The fixture now computes the rational edge
A = 1 - beta*lam/(delta*(1-E)) and rounds it toward the interior
(if needed, one nextafter toward positive infinity). Tests retain all
original assertions, describe the random starts as at or just inside
the edge, and add a truly representable equality point. No test is skipped
or weakened and no `@proves` correspondence changes.

The related nonblocking finding, R18-09, is also corrected:
`kick_absorbed` compares E_kick*(alpha+gamma) < alpha exactly for represented
inputs, rather than comparing against a rounded quotient. For alpha =
4.847939637636678, gamma = 6.03010635329034 and E_kick =
0.44566272671398593, the old predicate returned True despite the exact
strict inequality being false. A regression retains that case,
exact equality and adjacent floats, and 3,000 seeded near-boundary
rational comparisons. The predicate remains a sufficient-condition check,
not a numerical integration certificate or a converse of the theorem.
