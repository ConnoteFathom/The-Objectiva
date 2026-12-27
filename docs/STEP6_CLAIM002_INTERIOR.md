# Step 6.5c — Two strictly interior starts, different limits

Review condition: EXPOSED. This is a supplementary consequence of the
four accepted assertions of CLAIM-002, not a new status promotion.
Astra:S6.5b-01 proposed and independently compiled this mathematical
extension in the review of PR #296 at
`613a963a5124d442fcc9f62ee1ca00a0cbe16373`. The author authorized
construction after PRs #297 (reviews) and #296 (promotion) merged.
Accepted baseline: `219b7c71547301bdb413ab423be8b34b8325884a`.

## Construction

For positive rates and a constant force strictly between zero and the
critical force, the accepted local stability theorems supply positive
radii r_A and r_V for Asis (1,0,1) and upper Vanature (0,v,1-v), where

    1/2 < v < 1
    delta*v*(1-v) = beta*lambda.

Every real root of the equilibrium equation is <= v. Choose a single
positive number

    p = min(1/4, r_A/6, r_V/2).

Then p < 1/2, and the two starts

    X_A = (1-p,p,1-p)
    X_V = (p,v,1-v)

are strictly inside the cube: every coordinate lies in (0,1). Neither
start is the corresponding equilibrium. Their L1 distances from their
respective limits are 3p < r_A and p < r_V. Both starts therefore admit
forward paths, and every such path satisfies the previously proved local
exponential estimate with its own positive constants M,s.

The private product-space convergence lemma applies Return.eventually_below
to each coordinate error, then combines the three limits.
The public declaration Claim002Interior.interior_pair establishes
both existences and both universally quantified limits, using the same
positive p, parameters and force for the two starts. This works on both
coupling branches, including equal coupling, and at every strictly
subcritical force, even arbitrarily close to the threshold.

The former witness, Claim002.subcritical_distinct_outcomes, paired
the Asis rest itself with a nearby Vanature-bound start. It is correct
but weaker. The new witness does not require either trajectory to start
at a rest. The stronger theorem changes only the supplementary witness.

## Evidence boundaries

This is a local-stability consequence; it does not describe the shape,
size, boundaries or exhaustive coverage of basins. It does not require
identical initial E and A, nor establish that varying C alone suffices.
It gives no positive lower bound on p uniform over parameters or forces.
No result at critical equality is inferred.

See CLAIM-001 and cube invariance: a path from either positive-C start
has positive internal activation at every finite forward time. Along the
Vanature-bound path it nevertheless tends to zero. The existing
non-erasure result is separate, and not a statement about a person.

- Formal: the four published ledger assertions have been accepted with
  full repository CI and independent review. This additional theorem
  requires its own verification and review.
- Empirical: unestablished.
- Canonical inclusion: undecided for the extension.
- Originality: unassessed.

The new module imports Claim002 and Return, and nothing imports the new module. Return supplies the eventual exponential-bound estimate directly, maintaining a genuine proof-map link to the joined results without changing the existing connectivity check.
The accepted Lean modules, their statements, numerical engine, and
existing environment-exception names are unchanged. The new root has an
explicit empty exception list. Fresh local Lean 4.37.0 / pinned Mathlib
compilation of nine unchanged dependencies and the new module passed.
The actual environment reconciled two owned theorem constants (one public,
one private), both using only the permitted three axioms; no environment-only
exceptions were generated. Static LINKS_ONLY_PASS resolves all 89 ledger
links. The new mirror exercises exact interior-radius inequalities very
near both critical boundaries and selected moderate numerical cases.
The initial focused suite caught the one-level connectivity issue; after
the proof correction, the focused suite ran 71 tests (69 passed, two
expected renderer skips). A full local suite was launched before the
proof-map correction and is still in progress at submission; the
corrected source was retested separately. Fresh complete repository CI
is mandatory before accepting the addendum.
The shared half-line and critical-force notation refactors remain
separate, behavior-neutral maintenance candidates.
