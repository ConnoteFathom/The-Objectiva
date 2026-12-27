# Step 6.6a — Sharpness of the critical force

Supplementary candidate Astra:S6.6-01. The maintainer accepted the strict
CLAIM-003 promotion on 2026-12-27 ET (review records PR #301, promotion
PR #300). Accepted base: `0ac7342453025e8e1e26f48fb74461713654e08a`.
The approved source revision `122cf286f05643cc8a096fcbfac76fe8c99a8e89`
passed [Lean CORE_PASS](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52166579277),
[Python CI](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52166579235),
and [rendered links](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52166579296).
No accepted Lean declaration is changed. This addendum is not a new claim
promotion.

## Proposition

Fix positive α, β, γ, δ, η. Let G be the set of positive constant
forces λ for which every positive-C cube start admits a
`Claim002.ForwardPath` and every such path starting there converges
to Asis (1,0,1).

The set contains no nonpositive force by definition. It quantifies over
every admissible initial state, requires existence, and quantifies over
every forward trajectory from that state. It does not assume uniqueness.

Using the accepted strict CLAIM-003 and CLAIM-002 results:

- At each positive strictly subcritical force there is a positive-C cube
  start with an actual non-returning forward trajectory. The witness
  remains in the cube at every forward time by Return.walls_halfline.
- Every force strictly above the named critical force belongs to G.

Thus, writing λc for Claim003.critical_force,

    (λc, ∞) ⊆ G ⊆ [λc, ∞).

The first inclusion shows G is nonempty. The second gives a lower bound.
If b > λc, the midpoint m = (λc+b)/2 belongs to G but is less than b.
Hence b cannot be a lower bound. It follows that

    λc = inf G.

Claim003Sharp.critical_force_sharp asserts both IsGLB and the named
real infimum equality. The use of a nonempty bounded-below set is explicit.
The proof does not claim that the infimum belongs to G or is a minimum.

## Equality and scope

The strict force inclusions leave membership at equality undecided by
this proof. The equality cases in the accepted Claim003 module keep
their distinct assumptions, including the full-derivative qualification
for α>γ. There is no general equality classification, no universal
basin geometry, and no assertion about force in a real person or AI.
The numerical value is in the model's chosen force units; βλ is the
actual product in the governing equations.

The new leaf imports Claim003, Claim002 and Return. The first two
supply the strict force conclusions, and Return supplies the actual
forward cube invariance of the counterexample. Accepted mathematical
sources and the numerical engine remain untouched. The existing
environment-only names remain unchanged; the candidate adds only a root
key for the new module.

## Evidence and acceptance

All eleven transitive local Lean source dependencies matched the
accepted GitHub blobs and were freshly compiled under the pinned
Lean 4.37.0 toolchain and available Mathlib cache. The new module
compiled and its actual kernel environment reconciled: four owned
constants (three public theorems and one definition), no new
environment-only exceptions, and only the three permitted axioms
in their dependencies. The focused tests (including coverage and
proof map) passed 13/13; the renderer tests passed 6/6, with 99
rendered links reconciled. The full local suite was started before
submission; completion and fresh repository-wide CI are separate.

The two Python mirrors check exact Fraction inequalities (including
near-boundary starts and the midpoint witness) and selected finite
numerical trajectories. They do not independently prove universal
convergence, determine equality membership, or enclose integration error.

This supplementary result requires a fresh Lean and environment/axiom
audit, full Python CI, rendered-link checks, independent correspondence
review, and a separate maintainer acceptance. Formal claim status,
empirical applicability, originality, and canonical paper adoption
remain separate. CLAIM-005 remains PROPOSED.
