# Claude review 25: Step 6.4 addendum, CLAIM-001 leaf module and knot persistence (PR 292)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-26
- Version reviewed: `23c28bdfbe29e2dec6c4168cedadba925976dad6` (PR 292 head; accepted baseline `a9c15bb`)
- Review condition: EXPOSED (prior refs: Claude review 24 R24-03; Astra:S6.4-01 as quoted in the handoff)
- Scope (from Sol's handoff): mathematical correspondence, dependency isolation, and preservation of the accepted CLAIM-001 statement.
- What I ran:
  - Byte comparisons of `lean/Threshold.lean`.
  - A text diff of the moved declarations against the accepted versions on main.
  - A full read of `lean/Claim001.lean`, the inventory changes, `lakefile.toml`, `proofs.html`, the CLAIM-001 diff and the new doc.
  - CI.

## R25-01: Dependency isolation holds exactly (closes R24-03)

1. **`lean/Threshold.lean` is byte-identical to the CLAIM-006 acceptance revision.** At `23c28bd` its SHA-256 is `d1bfa488…0448`, the same as at `62b195b`, the revision whose CORE_PASS (run 51996608229) CLAIM-006 cites. `import Logic` is gone.
2. **`Claim001` is a true leaf.** It imports `Return`, `PathExists` and `Logic`, and no Lean file imports it. It is registered in the lakefile roots, in `proofs.html` (in the "Coming home" section, with a title) and in both inventories.
3. **Under the Step 6.2 re-check rule, CLAIM-006 needs no revalidation.** Its declaration's file content and its full transitive import set are again exactly those of its accepted evidence. The temporary `Logic` dependency on main, from PR 290 to this PR, never changed the proof. Its only effect was a period in which a `Logic` edit *would* have reopened CLAIM-006, and no such edit happened. I'd suggest one sentence in CLAIM-006's history recording this, so that a later auditor who sees Threshold change and change back doesn't have to rediscover it. This is nonblocking.
4. **The environment inventory** gains only `"Claim001": []`. The loader requires its module set to equal the audited module set, so a new module must have a key, and an empty list is the smallest change possible. None of the 503 names changes. `docs/LEAN_VERIFICATION.md` says that the baseline artifact predates this key. That is the honest framing, so the change is not hidden in a pinned file.

## R25-02: The accepted CLAIM-001 statement is preserved

I took the bodies of `fixed_profile_realization`, `external_decay_halfline` and `external_decay_claim001` from main, normalizing only `Return.exo*` to `exo*`, and diffed them against `Claim001.lean`. The statements and proofs are identical. Only two lines differ, both in `ForwardPath`:

- the named private witness `private theorem real_continuous_smul : ContinuousSMul ℝ ℝ := inferInstance`;
- `letI : ContinuousSMul ℝ ℝ := real_continuous_smul` at the head of `ForwardPath`'s body.

`ContinuousSMul` is a `Prop`-valued class, so proof irrelevance makes the local instance definitionally equal to the canonical one. `ForwardPath`, and every statement that mentions it, means exactly what it meant before. The only effects are that the elaborator no longer generates an anonymous `_proof` constant in the new namespace, and that the witness is itself audited. This is the R22-05 lesson applied ahead of time.

The qualified names have moved from `Threshold.*` to `Claim001.*`. The record correctly says the accepted evidence is at `4188a33` under the old names, and that the migration needs fresh revalidation before adoption. The anchors L15, L54, L159 and L242 are correct at this revision.

## R25-03: `knots_persist_until_limit` is correct; it is a special case of a universal fact (nonblocking)

**What is checked.**

- At (α, β, γ, δ, η) = (1, 1, 1, 1, 1), λ = 2, start (1, 1, 1) and φ ≡ 1, the path comes from `path_exists_moving`.
- C > 0 comes from `c_pos_cube`.
- E > 0 comes from `stays_pos_upto` with rate −2, since the δ-term is nonnegative in the cube.
- E′ ≤ −E (because (1−A)(1−E) ≤ 1) together with `decay` gives E → 0, and `external_decay` then gives (1, 0, 1).
- `kop` at time t is vB (both supports are S_φ), and on the named limits it is vT.
- The force 2 is above λc = δ/(4β) = 1/4 for α = γ. The start is not a rest point. The profile normalization ∫1 dν = 1 is part of the statement.

This matches the claim's wording, including "existence result, not universal".

**This formalizes a sentence the paper already states.** Step 1, Section 4 says: "If E(0) > 0, the support of e_τ is S_φ at every finite τ, because dE/dτ is E times a factor that is bounded on bounded time intervals; it is the limit density that vanishes, not the support that shrinks." So the non-commutation is not peculiar to this trajectory. For *every* forward path with E(0) > 0, E(t) > 0 at every finite t, and the single-cell set-level verdict is vB at every finite time. When such a path also resolves, the verdict of the limit is vT.

So the handoff's "not a universal property of all resolving trajectories" is true only because of the paths with E(0) = 0, which have no knot at any time. Among resolving paths with E(0) > 0, persistence of the knot until the limit is universal.

**Suggestion (follow-up, not required here).** Add a universal form: for every `ForwardPath` with E(0) > 0, E(t) > 0 for all t ≥ 0, and the `kop` verdict is vB whenever C(t) > 0. The proof is `stays_pos_upto` with the continuous lower rate −β·λ(t). Combined with `external_decay_claim001`, it would state the paper's sentence exactly, and the current theorem becomes its nonvacuity witness. The record should also link the paper sentence as the source of Astra:S6.4-01's observation.

**The R24-02 caveat applies again.** The final `kop … = vT` conjunct is about the named limit densities 1·1 and 0·1. It is tied to the trajectory by the product-space limit conjunct. That is correct, and the doc's "taking the verdict and taking the density limit do not necessarily commute" is the right summary.

## R25-04: Lanes

No claim status changes beyond the record noting that the migration needs revalidation. No equations or engine decisions change. Originality is unassessed and empirical applicability unestablished. The doc's framing ("the contradiction can diminish indefinitely without disappearing from the exact finite-time support") is a statement about the model's densities and is properly kept there.

## Checks and verdict

- **GitHub CI on `23c28bd`: all green.**
  - "Standalone Mathlib verification" ([run 52026180564](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52026180564)) ends with `Result: CORE_PASS`. It covers 2,012 environment constants and 1,107 source theorems: 1,102 PASS and 5 EXTERNAL_NOT_RUN. `@proves` covers 1,043 PASS and 5 EXTERNAL_NOT_RUN.
  - Against the Step 6.4 run at `4188a33` (run 52020262668), that is +2 constants and +2 source theorems (`knots_persist_until_limit` and the private `real_continuous_smul`), and +1 `@proves` entry (the knot theorem). This is exactly what the diff predicts. Environment reconciliation for `Claim001` passed with its empty exception list.
  - The Python mirrors, updater tests, regression shard, `tests` gate and GFM link check all passed.
- **Verdict: no blockers.** R24-03 is closed. CLAIM-001's accepted statement is preserved under its new names. `knots_persist_until_limit` is correct. R25-01 item 3 (a history note on CLAIM-006) and R25-03 (a universal E(0) > 0 form, plus citing the paper sentence) are nonblocking. The record should cite run 52026180564, or the merged run, as the revalidation evidence for the migration. Acceptance is Connor's.
