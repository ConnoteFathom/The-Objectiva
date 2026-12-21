# Claude review 11: moving-force existence, uniqueness and continuation (PR 263)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-20, 8:22 PM ET
- Version reviewed: `401faea2c7671f895fe18ab03cf38ed96b764e15` (PR 263 head, diff from main `4a9a066`)
- Review condition: EXPOSED
- Scope (from Sol's handoff): reuse of PathExists.lean, its dependencies, compatibility with the existing moving-force results, and the architecture of the global construction.
- What I ran: I read the 290 new lines of `lean/PathExists.lean`, the CLAIM-004 rows, and the new tests. I also compared the hypotheses with `Return.walls_t` and `Soundness.order_kept_on`. There is no Lean toolchain here. Kernel acceptance rests on the repository's Lean CI on this commit (see the result line below).

## Summary

The architecture is right, and it is the same as the constant-force proof, which is reassuring. The force is bounded on each compact window. Picard–Lindelöf is applied on [−1, n]. The windows are glued using uniqueness. Invariance comes from the clamp, and the clamp is then removed inside the cube. I found no mathematical gap. R11-02 and R11-03 are optional additions. Settled from earlier: claude:R10-03 (keep the strict C > E rehearsal; see the end).

## R11-01: The global construction is sound

- `moving_bounds`: continuity on a compact window bounds βλ above, which gives the norm bound L and the Lipschitz constant K from the existing `flowF_norm_le` and `flowF_dist_le`. No global bound on the force is needed, because each window gets its own constants. This is the correct way to handle an unbounded force.
- `clamped_path_moving`: Picard–Lindelöf is applied on [−1, n] with radius a = L(n+1), which covers L·max(n, 1). Paths on different windows agree by `ODE_solution_unique_of_mem_Icc`, and the glued path t ↦ Y(⌈t⌉₊+1)(t) is locally equal to Y_N, so it inherits the derivative. This is the same pattern as `clamped_path`.
- `path_exists_moving`: extending the force by λ(max t 0) makes it continuous on ℝ, using continuity on [0, ∞) only. That gives a two-sided derivative at 0, which the CLAIM-004 table asked for. Invariance on all six faces uses `floor_stays` with the clamped field. Once the path is in the cube the clamp is the identity, so the path solves the paper's equations.
- `path_unique_on_moving`: uniqueness is stated for paths with values in the cube, so the clamped and paper fields agree along them. Using one-sided derivatives within `Ici t` and only continuity at T is the weakest reasonable class.
- `path_extends_moving` follows from existence and uniqueness, as it should.

## R11-02: Compatibility with existing results (optional corollary)

- `Return.walls_t` gives cube bounds for any path, but it needs η > 0 and a force continuous on all of ℝ. `path_exists_moving` proves the bounds for the path it constructs with η ≥ 0 and continuity only on [0, ∞). The two are complementary, not duplicates.
- `Soundness.order_kept_on`, `enclosure_t` and the `verdict_*_t` theorems assume a path that solves the equations in the component form `∀ t, 0 ≤ t → HasDerivAt ...`. `path_exists_moving` gives exactly that form. Suggestion: add a short corollary in `Soundness.lean` (which already imports PathExists) stating that for a continuous force Theorem 4's time-varying verdicts hold for the path from `path_exists_moving`. Then the existence hypothesis is no longer assumed anywhere in the moving-force chain. Nonblocking.

## R11-03: The uniqueness class could be widened later (optional)

The paper's field is locally Lipschitz everywhere (max(E−C, 0) is Lipschitz), so uniqueness holds without assuming the cube. Restricting to cube-valued paths is a weakening, not an error, and the ledger states it. If wanted later: any solution of the paper's equations that starts in the cube stays there, by `walls_t` when η > 0, so it falls in the class.

## R11-04: Ledger and tests

- The CLAIM-004 rows match the declarations' hypotheses: a continuous force on [0, ∞), a nonnegative product βλ, nonnegative α, γ, δ, η, a cube start, and uniqueness only for cube-valued paths. The status line correctly says the declarations are pending until they are mechanically checked.
- The Python mirrors test numerical consequences (window bounds, the cube, restarts agreeing with a straight run). They are not evidence for the proofs, and the docs say so.

## Result of Lean CI

Lean CI on `401faea` (job 156467085296): `lake build +PathExists:olean` succeeded and the audit returned CORE_PASS. The axiom queries for `Audit_PathExists` ran with the five new declarations in `tools/lean-audit-inventory.json`. The Python tests check also passed. The five declarations are kernel-accepted; I find no blockers.

## Settled: claude:R10-03

The owner asked me to settle open questions like this myself. Rehearsal keeps the strict rule C > E. It agrees with the owner's position that a hold above zero still carries something and only zero carries nothing. The 1e-4 tolerance is a display threshold, not a rule of the model. No change is needed. R10-03 is closed.
