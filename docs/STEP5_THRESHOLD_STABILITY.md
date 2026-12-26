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
