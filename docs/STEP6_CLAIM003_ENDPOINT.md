# Step 6.6b — Exact endpoint membership

Supplementary candidate Astra:S6.6a-01. The maintainer accepted Step 6.6a
after PRs #303 and #302 merged at accepted baseline
`2e252e89e14b016d22772ce87223566253123474`.
The reviewed sharpness revision `0e98b1be887f5e2c84d388efc7671c9643871f91`
passed [Lean CORE_PASS](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52180403545),
[Python CI](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52180403532),
and [rendered links](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52180403527).
This is a separate supplement, not another claim promotion.

## Mathematical statement

Fix positive α, β, γ, δ, η. Use exactly the guaranteed-return set G
defined in Claim003Sharp: positive constant forces for which every
positive-C cube start admits a Claim002.ForwardPath and every such
path from that start converges to Asis. The accepted inclusions are
(λc,∞) ⊆ G ⊆ [λc,∞).

| Regime or example | Exact guaranteed-return set | Endpoint |
| --- | --- | --- |
| All positive parameters with α>γ | [λc,∞) | Least member, so the infimum is attained |
| (α,β,γ,δ,η)=(1,1,3,4,1) | (1,∞) | Excluded |
| (α,β,γ,δ,η)=(8,1,8,4,1) | (1,∞) | Excluded |

The second and third rows are single parameter points, not a universal
classification for α≤γ. That general classification remains open.

## Half-line correspondence

Claim003.critical_return_high uses full-derivative paths. It cannot
by itself show membership in G, whose solution class deliberately
allows a right derivative at zero. The new leaf uses the accepted
left-linear gluing argument from Claim002 (specialized to constant
force) to extend each coordinate of an arbitrary half-line path to
a full-derivative representative. For t<0 the extension is the
value at zero plus the prescribed derivative there times t; no
negative-time dynamics claims are made. At all t≥0 the coordinates
agree exactly and the full derivative exists, including at zero.

The accepted critical-return theorem applies to the representative
and its limit transfers back by eventual equality. Conversely any
full-derivative path is a half-line path, so existence transfers and
the original counterexamples exclude membership. For the equal-coupling
example choose the non-returning member of the reflected family
at s=0; Return.critical_q_bounds verifies its positive-C cube start.
The two strict ray inclusions then prove the closed/open equalities.

The high_closed theorem also explicitly proves IsLeast, in addition
to the closed ray identity. The open examples have no least member:
for any λ>1 the midpoint (1+λ)/2 is another member strictly below λ.
No equality membership for other α≤γ parameter choices is inferred.

## Scope and evidence

The new leaf Claim003Endpoint leaves accepted Claim003, Claim003Sharp,
Claim002 and Return sources and their evidence untouched. Its copied
private helper avoids changing any accepted module for a shared
half-line refactor. This narrow reuse does not implement Claude:R26-05.
The root, proof map, source theorem and annotation inventories, and
ledger link inventory are registered. No governing equations or
numerical engine changes, and the environment reconciliation confirms zero new environment-only exceptions.

All twelve transitive local Lean dependencies matched accepted GitHub
blobs and were freshly compiled under Lean 4.37.0 and the available
pinned Mathlib cache. The new module compiled and actual environment
reconciliation passed: seven owned constants (three public and four
private theorems), only the three permitted axioms, and no new
environment-only exceptions. Focused tests (including coverage and
proof map) passed 13/13, renderer tests 6/6, and 102 rendered ledger
links reconciled. The full local suite was started before submission;
its completion and fresh repository-wide CI remain separate.

The Python mirrors check exact rational threshold comparisons, a
scalar extension example with discontinuous original negative-time
values, and finite numerical examples of the three regimes. Those
runs do not prove exact limits, universal membership or integration
error enclosure.

Fresh repository-wide CI, independent review and maintainer
acceptance are required for the supplement. CLAIM-003 remains
FORMALLY VERIFIED, empirical applicability undetermined, originality
unassessed, and canonical paper inclusion separate. CLAIM-005 remains
PROPOSED.
