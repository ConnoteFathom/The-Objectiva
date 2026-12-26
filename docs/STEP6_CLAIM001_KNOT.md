# Step 6.4 addendum — isolated claim module and finite-time knots

Review condition: EXPOSED. Separate candidate; no additional claim promotion.
The Step 6.4 mathematical theorem was accepted at 4188a334242c2192fc498bb8b25799c68e559e5d
with Lean CORE_PASS run 52020262668, and the maintainer authorized this follow-up.
The review records (#291) and the promotion (#290) are merged; base
revision: `a9c15bb9042642db56de2ac23cbbe7f87f2ea730`.

## Dependency correction (Claude:R24-03)

The original `Threshold` module is restored byte-for-byte to its pre-Step-6.4
Git blob `2a773a49e2ea0b32fd539e337dd3d6ee72e1fcd5`. The leaf module `Claim001`
imports only Return, PathExists and Logic. The three public proofs and
ForwardPath move into the Claim001 namespace, preserving their mathematical
statements. Consumers of the prior qualified names must import Claim001 and
use the new names. No compatibility import is inserted into Threshold.
A private named instance witness `real_continuous_smul` supplies the derivative
predicate's existing ContinuousSMul instance rather than leaving an
anonymous compiler-generated auxiliary theorem. The new module is registered
with zero environment-only exceptions. All 503 previously reviewed names
are unchanged, and the old artifact does not cover the new module.

The current claim-to-declaration links, tags, tested source inventory and
proof map are migrated together. Fresh CI and independent review are required
before acceptance; the prior claim evidence remains historical rather than
a substitute for revalidation. The duplicated half-line extension proof is
unchanged (Claude:R24-04; a separate optional maintenance refactor).

## Astra:S6.4-01 — a knot at every finite time, not in the limiting densities

For all five rates equal to one, constant force two, and start (1,1,1),
the full forward path exists. The constant profile 1 is normalized on
any probability space. Cube bounds give -2E ≤ E′ ≤ -E, so E is strictly
positive at every finite time, yet E → 0. Finite-time positivity of C
and the scalar external-decay theorem give C > 0 and (C,E,A) → (1,0,1).
At every finite time the strict-positive internal and external supports
are both the whole profile support, and Logic.kop gives both. The
limiting densities (1,0) instead evaluate to true-only. Hence
taking the Boolean verdict and taking the density limit need not commute.

This is an existence counterexample to finite-time disappearance of knots,
not a claim that all resolving trajectories retain knots, nor a theorem
about graded verdicts. The exact pointwise representative matters.
The compiled result is mathematical; the sampled Python mirror is not
an error enclosure or a proof. It neither validates human or AI cognition
nor assesses originality. No governing equations, engine decisions,
canonical definitions or empirical status change.

## Verification

Local pinned-toolchain compilation of Return, PathExists, Logic and Claim001,
plus actual Claim001 environment enumeration, is a focused check rather than
repository-wide CI. The ordinary independent examination and fresh CI gates
remain mandatory.

The focused suite (claim mirrors, coverage, verifier, proof map and renderer
fixtures) ran 63 tests: 61 passed, two expected renderer integration skips.
The new module reconciled six constants, including four public theorems,
one private theorem and one definition, with no environment-only
exceptions. All six use only the permitted axioms.
