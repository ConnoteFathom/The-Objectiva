# Step 6.6 — CLAIM-003: exact critical force

Promotion candidate only; maintainer acceptance follows fresh CI and
independent review. Base: accepted main
`75a94791aee450a1afeaf36507295727858e668b`. This adds a leaf module;
no accepted Lean source, governing equation, numerical engine, or existing
environment-only theorem exception is changed.

## Exact mathematical scope

For positive α, β, γ, δ, η, name the threshold in a new definition
`Claim003.critical_force`:

    λc = (δ/β) αγ/(α+γ)²  if α>γ;
    λc = δ/(4β)           if α≤γ.

The proof of its bounds invokes Bridge.lambda_c_le_quarter.
At equality the largest root of δv(1−v)=βλc is α/(α+γ) when
α>γ, or 1/2 otherwise. The transverse coefficient α(1−v)−γv
vanishes in the former case. A distinct upper root with negative
transverse coefficient exists exactly at positive strictly subcritical
constant force. The converse follows from monotonicity of v(1−v)
on the upper branch, not from rounded comparisons.

`Claim003.claim003_critical_force` combines the exact force bound,
root/sign equivalence, Asis local exponential stability at every
positive constant force, existence and every-path return above λc
for positive-C cube starts, and existence of an upper Vanature rest
with relative local exponential stability below λc. Each trajectory
conclusion has an existence component. The exact same half-line class
as accepted CLAIM-002 is used. Local stability is relative to the cube,
not a global basin classification. Rates and neighborhoods can depend
on parameters and deteriorate near the boundary.

## Equality is deliberately outside the strict claim

| Regime | Separate declaration and scope |
| --- | --- |
| α>γ | critical_return_high: for positive-C cube starts, existence and every-path return **at equality** in the full-derivative forward class used by Lasting.home_at_lc. |
| α<γ | critical_lower_example: the accepted CLAIM-006 start at (1,1,3,4,1), force 1, is non-returning with the same upper bound and limit as before. No general non-return claim for α<γ. |
| α=γ | critical_equal_pair: the accepted reflected families at (8,1,8,4,1) and force 1 attain distinct limits Asis and (0,1/2,1/2). Existence for every s≥0. No general normal form or general equality classification. |

These separate compositions relate the older results to the same named
threshold. The upper-root equality calculation alone is not a stability
theorem. The equality supplements use Threshold.IsPath, the accepted
full-derivative class, rather than asserting a new conversion to the
one-sided half-line class. None is necessary for the strict promotion.

## Evidence and independence

- The ten transitive Lean source dependencies were compared byte-for-byte
  by Git blob identity against accepted main and freshly compiled using
  Lean 4.37.0 and the available pinned Mathlib cache.
- The new module compiled locally. Its actual environment audit detected
  an automatically generated numeral-instance witness on the first
  version. It was replaced by a named private theorem; no exception was
  added. The corrected module compiled and reconciled with an empty
  environment-only inventory (seven public and four private theorems,
  one definition).
- The three new Python mirrors exercise exact rational threshold and
  upper-root conditions across regimes (including differences of
  10^-40), plus selected numerical illustrations. This is not an
  integration-error enclosure or a second mathematical proof.
- The repository's root, source and annotation checks, proof map,
  ledger link inventory, and independent renderer check remain in
  force. Full local testing and fresh repository-wide CI are separate
  from the single-module local verification.

## Four lanes

- Formal: proposed VERIFIED, strictly within the ledger's assumptions
  and conditional on fresh repository CI, independent examination, and
  the author's acceptance.
- Empirical: no promotion; CLAIM-005 remains PROPOSED. The threshold
  formula is within the model, not a measured human or AI threshold.
- Canonical paper inclusion: separate maintainer decision.
- Originality: unassessed. Correctness is not novelty.

No authorization to revise the equations or begin empirical construction
is inferred. The deferred shared half-line refactor is not part of this
change. The leaf definition prevents revalidation churn in accepted
claims; their inline threshold expressions match the new definition
definitionally, as its use in the compiled composition demonstrates.
