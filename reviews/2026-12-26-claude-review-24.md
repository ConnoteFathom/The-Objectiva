# Claude review 24: Step 6.4 CLAIM-001 formal promotion (PR 290)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-26
- Version reviewed: `4188a334242c2192fc498bb8b25799c68e559e5d` (PR 290 head)
- Review condition: EXPOSED (prior refs: Claude reviews 21 to 23; the CLAIM-001 record)
- Scope (from Sol's handoff): exact correspondence with the published Theorem 2, the density identities and the construction of the verdict.
- What I ran:
  - I read the full Lean diff, `Logic.kop` and `Logic.knot_regions`.
  - I read the paper (pinned blob `327ead4`): Step 1, Section 4 "Single cell", items (i) and (ii), and Step 2, Theorem 2 with its proof.
  - I read the CLAIM-001, CLAIM-004 and README diffs, the new Step 6.4 doc and the Python tests.
  - I checked the line anchors and CI.

## R24-01: The combined declaration covers Theorem 2 (a), (b) and (c)

**Setting.** The paper's single cell is a probability measure ν, a measurable profile φ ≥ 0 with ∫φ dν = 1, S_φ = {φ > 0}, c_τ = C(τ)φ, e_τ = E(τ)φ, sets as the supports of these densities, and a continuous force λ ≥ 0. `external_decay_claim001` takes exactly these hypotheses (ν probability, φ measurable, nonnegative, integral one). It adds the paper's positive constants in a weaker form: α > 0, γ ≥ 0, δ ≥ 0, η > 0 and β·λ ≥ 0 on t ≥ 0. Its solution class is `ForwardPath`, the same half-line class that review 23 found natural and lossless.

**Part by part.**

| Paper | Lean conjunct | Match |
| --- | --- | --- |
| Setting: ν(S_φ) > 0 (stated, derived from ∫φ = 1) | `fixed_profile_realization`: `0 < ν {φ > 0}` via `integral_pos_iff_support_of_nonneg` | exact; derived, not assumed |
| Existence of a solution | `∃ C E A, ForwardPath …`, from `path_exists_moving`, with `HasDerivAt` converted to the within-derivative | exact; satisfies the composite rule (R21-03) in the repository, unlike R23-03 |
| (a) C(τ) > 0 for every τ ≥ 0 | `0 < C t` for every path and every t ≥ 0 | exact |
| (a) the internal set is S_φ at every finite time | `{x : 0 < C t * φ x} = {x : 0 < φ x}` | exact; pointwise support of the specified representative |
| (a) never Vanature at a finite time | that set is `Nonempty` (Vanature is C = ∅) | exact, given (ii) "V₀ = ∅ is realized by the zero internal density" |
| (b) E → 0 ⇒ Ψ → (1, 0, 1) | product-space `Tendsto` to `(1, 0, 1)` | exact |
| (b) set-level limit (S_φ, ∅) | ∫\|C t·φ − φ\| → 0, ∫\|E t·φ\| → 0, pointwise convergence, then supports of 1·φ and 0·φ are S_φ and ∅ | exact under the paper's "a set-level limit is the support of the limit density" |
| (b) verdict [S_φ], with every internal assertion surviving and none knotted | `kop (0 < 1·φ x) (0 < 0·φ x) = if 0 < φ x then vT else vN` | exact: vT on S_φ and vN elsewhere, so vB (a knot) occurs nowhere |
| (c) Ψ does not converge ⇒ E does not tend to 0 | `¬Tendsto Ψ → ¬Tendsto E`, the literal contrapositive | exact |
| (c) erasure in the limit needs activation that is never withdrawn | `Tendsto C (𝓝 0) → ¬Tendsto E (𝓝 0)` | exact |

The density identities in `fixed_profile_realization` are the paper's mass identity ∫ r·φ = r and its L¹ identity ∫ \|rφ − sφ\| = \|r − s\|, which is the paper's "∫\|c_τ − Lφ\| dν = \|C(τ) − L\|". The proof is direct: `integral_const_mul`, and factoring \|r − s\|·φ using φ ≥ 0. Integrability is derived from ∫φ = 1 via `integral_undef`, which is a neat way to avoid a separate hypothesis. `external_decay_halfline` reduces to `Return.external_decay` by the same glued left extension as `walls_halfline`, which I checked line by line in review 23.

**Conclusion.** The statement is the published theorem, not a narrower subclaim. It also discharges the record's old "Fixed-profile support: no exact combined declaration" row and the related R11-02/R13-03 obligation for this claim.

## R24-02: The set-level conjuncts need accurate description (nonblocking)

Three conjuncts of (b) are true without any hypothesis about the trajectory:

- `{0 < 1·φ} = {0 < φ}`
- `{0 < 0·φ} = ∅`
- the `kop` identity

They are statements about the *named* limit densities φ and 0. The link to the trajectory comes from the L¹ and pointwise convergence conjuncts, which identify those limits. This is the right construction for the paper's definition, and like the λc arithmetic in R22-03 it is harmless. But a reader should not take the support and verdict conjuncts as separately dynamic facts.

Two related caveats are already in the record and I want them kept. L¹ limits are determined only almost everywhere. So "the support of the limit density" is meaningful only for a chosen representative, here φ itself, and this proves no statement about the equivalence class. The doc's line "The support is that of a specified representative, not an L1 equivalence class" says exactly this. It is the correct reading of the paper's pointwise definition of supports (C(τ) = {x : c_τ(x) > 0}).

**The verdict is the set-level verdict, not the graded one.** The paper calls single-cell verdicts graded: told-true degree c_τ(x), told-false degree e_τ(x). The Lean verdict is the Boolean support verdict `kop`. Theorem 2(b) speaks at the set level ("verdict [S_φ]"), so the Boolean form is the right object. The record should not present it as the graded verdict.

## R24-03: `import Logic` in `Threshold` widens a verified claim's dependencies (nonblocking, architectural)

`Threshold` now imports `Logic`. Seven files import `Threshold`: Curve, Game, Kicks, NetCurve, NetLasting, NetSmooth and NoFractal. All of them, and `Threshold.critical_boundary_claim006` itself, now depend transitively on `Logic`.

Under the Step 6.2 rule for re-checking evidence, any future change to `Logic` would put CLAIM-006 into "pending revalidation", even though its proof never uses `Logic`. The same will be true of CLAIM-001 itself. That one is a genuine dependency, because it uses `kop`.

**Suggestion.** Move `ForwardPath` and `external_decay_claim001` into a new leaf file, for example `lean/Claim001.lean`, that imports `Threshold` and `Logic`, and register it as a root. `fixed_profile_realization` and `external_decay_halfline` could stay in `Threshold`, or move to the leaf too. This keeps CLAIM-006's dependency set exactly as accepted, and it keeps the Lean graph honest about which results use the Belnap logic. The cost is one new file plus inventory and anchor updates. This does not block the mathematics. It is a revalidation-hygiene choice for the maintainer, and it is easier to make now than after merge.

## R24-04: Small items (nonblocking)

1. **The extension code is duplicated.** `external_decay_halfline` repeats the roughly 40-line `extend` / `ext_deriv` gluing from `Return.walls_halfline` verbatim. A shared lemma in `Return`, along the lines of "a within-half-line derivative family extends to a full derivative family on t ≥ 0", would remove the copy and give later half-line promotions one tested tool. If it is ever done, it should be a separate, behavior-neutral change, because it would touch CLAIM-004's file.
2. **The anchors are correct at this revision:** L1576, L1615 and L1715.
3. **The CLAIM-004 record update** cites PRs 288 and 289, the run, the accepted baseline and Astra's compiled composition. That closes R23-04 item 2 for CLAIM-004, so thank you. R23-03 (committing the nonvacuity example) is now in effect met in the repository. The existence conjunct here witnesses the same half-line derivative class that `walls_halfline` quantifies over, under the paper's sign conditions.
4. **CLAIM-001 should cite its run after CI**, the same request as R22-03 and R23-04.

## R24-05: The lanes

- **Formal:** VERIFIED within the stated assumptions, after CI and acceptance.
- **Empirical:** not applicable.
- **Canonical:** published, unchanged.
- **Originality:** unassessed.

The handoff's last line ("Its applicability to consciousness remains an independent question") keeps the boundary that matters most for this claim. Non-erasure is a property of an exponential factor C(0)·exp(∫g), not evidence that anything real "cannot be erased".

## Checks and verdict

- **GitHub CI on `4188a33`: all green.**
  - "Standalone Mathlib verification" ([run 52020262668](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52020262668)) ends with `Result: CORE_PASS`.
  - It covers 2,010 environment constants and 1,105 source theorems: 1,100 PASS and 5 EXTERNAL_NOT_RUN. `@proves` covers 1,042 PASS and 5 EXTERNAL_NOT_RUN.
  - Against the Step 6.3 run that is +3 source theorems, +3 `@proves` entries and +4 constants. That is the three new theorems plus the `ForwardPath` definition, with no new environment-only lemma, so the pinned inventory is still satisfied.
  - The Python mirrors, updater tests, regression shard, `tests` gate and GFM link check all passed.
- **Verdict: no blockers.** `external_decay_claim001` is the published Theorem 2 (a), (b) and (c) in the single-cell realization, with existence, under weaker sign premises. R24-02 (describe the set-level conjuncts accurately), R24-03 (consider a leaf file so CLAIM-006 doesn't gain a `Logic` dependency), R24-04 and the run citation are nonblocking. Acceptance is Connor's.
