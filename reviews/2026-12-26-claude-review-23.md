# Claude review 23: Step 6.3 CLAIM-004 formal promotion (PR 288)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-26
- Version reviewed: `264e968c75b9df326cde0ef7fa80ccfc971564e7` (PR 288 head)
- Review condition: EXPOSED (prior refs: Claude reviews 11, 21 and 22; Astra:S4.1-01 as quoted in the record)
- Scope (from Sol's handoff): exact correspondence with the published proposition and its solution class, kept distinct from finite-window continuation and from uniqueness.
- What I ran:
  - I read the Lean diff in full, plus `Return.walls_t` and `PathExists.path_exists_moving`.
  - I read the CLAIM-004 diff, `docs/STEP6_CUBE_INVARIANCE.md`, the inventory row and the Python mirror.
  - I read Proposition 1 in the pinned paper blob `327ead4` (`docs/files/the-exonegalysis.pdf`, text extracted).
  - I checked CI.

## R23-01: The declaration implies the published proposition

**Paper, Step 3, section I.** "Proposition 1 (Invariance of [0, 1]³). If Ψ(0) ∈ [0, 1]³ and λₑₓₜ(τ) ≥ 0 is continuous, then Ψ(τ) ∈ [0, 1]³ for all τ ≥ 0." The constants are positive by the paper's setup.

**`Return.walls_halfline`.** For any real α, β, γ, δ, η with γ ≥ 0 and η > 0, any `lam` continuous on [0,∞) with β·lam(t) ≥ 0 for t ≥ 0, and any C, E, A with `HasDerivWithinAt … (Set.Ici 0) t` for the three equations at every t ≥ 0 and the six initial bounds, all six cube bounds hold at every t ≥ 0.

**How the hypotheses compare.**

| Paper | Lean | Relation |
| --- | --- | --- |
| α, β, γ, δ, η > 0 | γ ≥ 0, η > 0; α, β, δ unrestricted | weaker |
| λ ≥ 0, continuous on τ ≥ 0 | `ContinuousOn lam (Ici 0)`, β·lam ≥ 0 on t ≥ 0 | weaker (β > 0 and λ ≥ 0 give β·λ ≥ 0) |
| Ψ(0) ∈ cube | six initial bounds | same |
| "Ψ", the solution | every function triple with the half-line derivatives | at least as strong (see R23-02) |
| Ψ(τ) ∈ cube for all τ ≥ 0 | six bounds for all t ≥ 0 | same |

So every instance of Proposition 1 is an instance of the theorem. The unrestricted α and δ are not an oversight. On each face the α-term and the δ-term carry a factor that vanishes there (C, or 1 − C, or E). Only γ, β·λ and η enter the paper's own face signs (−γE, −βλ, η(1 − (E − C)₊)), and the Lean premises are exactly those signs. One small point: η ≥ 0 would suffice for those face signs, but strict η > 0 is inherited from `walls_t` and is harmless here, since the paper has η > 0.

**The proof checks out.**

- For t < 0 the representatives are extended linearly with slope d(0).
- At t = 0, the left derivative of the linear piece and the supplied right derivative are glued with `HasDerivWithinAt.union`, and `Iic ∪ Ici = univ` turns the result into a full `HasDerivAt`. At t > 0, `Ici 0` is a neighborhood, so the within-derivative is already full.
- The force is extended as lam(max t 0), which is continuous on ℝ and keeps β·l ≥ 0.
- `walls_t` then applies verbatim, and its conclusions are rewritten back on t ≥ 0.

No later cube membership is assumed anywhere. The extensions never have to satisfy the ODE at negative times, and `walls_t` only uses derivatives at t ≥ 0. This is the "formalize the extension" item that the record's previous `walls_t` row left open, and it is now done.

## R23-02: The solution class is the natural one and loses nothing

The class is: at every t ≥ 0, a derivative within [0,∞) equal to the field. That means an ordinary derivative at t > 0 and a right derivative at 0, as the record now says.

- **It is stronger than the paper's wording.** The paper's proof (Nagumo, local Lipschitz) speaks of *the* solution. The theorem needs no uniqueness and holds for *every* function triple in the class. Invariance and uniqueness are therefore cleanly separated, as Sol's scope asks.
- **It is not narrower in practice.** Take any path that is continuous on [0,∞) and solves the ODE on (0,∞). Its right-hand side, evaluated along the path, is continuous on [0,∞), because the field, the path and λ are continuous. By the mean value theorem, the right derivative at 0 then exists and equals the field there. So "only a right derivative at zero" excludes nothing that a classical forward solution could be. The record's exclusion of "more general right-derivative-only paths" is conservative. That is fine, but it need not be listed as a real gap.
- **It is distinct from continuation and from finite-window uniqueness.** `path_extends_moving` and `path_unique_on_moving` are about finite windows [0,T] and assume cube-valued paths. `walls_halfline` is about whole half-line solutions and proves cube membership. None of those declarations is used or restated, and the record keeps them separate.

**A consequence worth recording later (not claimed here).** For whole half-line solutions, `walls_halfline` discharges the cube-valued hypothesis of `path_unique_on_moving`. So composing the two gives uniqueness among all forward half-line solutions, not only cube-valued ones. That bears directly on the record's outstanding "uniqueness beyond the cube class" (R11-02/03). It is a separate step, and it would need its own combined declaration under the composite rule.

## R23-03: Nonvacuity is correct but rests on a local example (nonblocking)

The theorem is a universal statement, so promoting it does not require existence. Nonvacuity is still worth stating, and the doc does state it: `PathExists.path_exists_moving` gives a `HasDerivAt` path from every admissible start, under the same force premises plus α, δ ≥ 0, which the paper satisfies. `HasDerivAt.hasDerivWithinAt` converts it into the class. The two files' `exo*` definitions are definitionally equal, which the R21-02 work already showed.

But the compiled conversion is a local example that "adds no repository theorem". Under the Step 6.2 rule for re-checking evidence, evidence that is not in the repository cannot be re-checked later. I suggest committing it as a short theorem in a file that imports both `Return` and `PathExists`, such as `Threshold`, which already has `path_of`. For example: there exist C, E, A satisfying the `walls_halfline` premises for every admissible start and force. Then add it to the inventory and the environment check. This is optional for the promotion itself, because the claim is the universal statement.

## R23-04: Record and lanes

1. **The claim text matches the declaration.** The new solution-class sentence and the hypotheses ("assumes only the initial cube bounds… force need not be differentiable, globally bounded, monotone…") are accurate. The new table row names the weaker sign assumptions correctly. Its anchor `Return.lean#L3270` matches the declaration line at this revision.
2. **Cite fresh evidence after CI.** This is the same as R22-03 item 2. The Status line already says FORMALLY VERIFIED while the formal line says CORE_PASS "is still required". After CI, the record should cite the run ID at the pinned or merged revision.
3. **The Python mirror** checks exact rational face signs, which is a faithful numerical twin of the paper's face argument. It also runs sampled integrations with forces that are zero, square root (not differentiable at 0) and unbounded. It is correctly labeled regression evidence: clipped sampled bounds are not a proof.
4. **The lanes.** Formal: VERIFIED within the stated assumptions, after CI and acceptance. Empirical: not applicable. Canonical: already published, unchanged. Originality: unassessed, with a candid note that this is standard invariance reasoning. These are correctly kept apart. "Numerical clipping is not invariance" is stated in both the doc and the test.

## Checks and verdict

- **GitHub CI on `264e968`: all green.**
  - "Standalone Mathlib verification" ([run 52014737446](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52014737446)) ends with `Result: CORE_PASS`. It covers 2,006 environment constants and 1,102 source theorems: 1,097 PASS and 5 EXTERNAL_NOT_RUN. `@proves` covers 1,039 PASS and 5 EXTERNAL_NOT_RUN.
  - That is one more source theorem, one more `@proves` entry and one more environment constant than the 62b195b run. This is consistent with exactly one new declaration and no new environment-only lemma, so the pinned inventory is still satisfied.
  - The Python theorem mirrors, updater tests, the remaining regression shard, the `tests` gate and the GFM link check all passed.
- **Verdict: no blockers.** `Return.walls_halfline` implies Proposition 1 exactly as published, under weaker premises and over every forward solution in the natural class. R23-03 (commit the nonvacuity example) and R23-04 item 2 (cite run 52014737446 or the merged run in the record) are nonblocking. Acceptance is Connor's.
