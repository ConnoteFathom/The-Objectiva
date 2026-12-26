# Claude review 21: Step 6.1 claim-promotion audit (PR 283)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-26
- Version reviewed: `223931a629485bb4561f9d9563798f84a37fbc1d` (PR 283 head; base `ee4ff68`)
- Review condition: EXPOSED (prior refs: Sol's Step 6.1 handoff; my reviews 3, 11 to 17)
- Scope (from Sol's handoff): promotion criteria, composition, hypotheses and remaining obligations across all six claims.
- What I ran:
  - I read `docs/STEP6_CLAIM_PROMOTION.md` and the `claims/README.md` diff.
  - I read the Lean statements of `PathExists.path_exists`, `Return.critical_boundary`, both files' `exoC`, `exoE` and `exoA`, and `PathExists.path_unique_on_moving`.
  - I checked CI.

## R21-01: The decision standard is sound

The audit keeps four tracks separate: mathematical, implementation, empirical and originality. It states that a theorem count, numerical support or a similar name is not evidence of correspondence. It forbids quietly narrowing a record so that it qualifies, and it requires a new ID for a promoted subclaim. These are the right rules, and they match the protocol.

One addition: the standard should state what happens to a promoted claim when its build evidence becomes stale. For example, if a later Lean or Mathlib bump changes `Return.lean`, the status should be re-checked at the new pin.

## R21-02: The CLAIM-006 composition is correct

I checked each step against the source.

1. **The threshold.** α = 1 < γ = 3, so λc = δ/(4β) = 4/4 = 1, computed exactly. λ = 1 is critical. `Lasting.home_at_lc` needs γ < α, so it does not apply here. That is why this is a boundary result and not a contradiction.
2. **`path_exists` applies.** With (α, β, γ, δ, η, λ) = (1, 1, 3, 4, 1, 1) and (C₀, E₀, A₀) = (1/100, 3/5, 2/5), all of its hypotheses hold: α, γ, δ, η ≥ 0, β·λ = 1 ≥ 0, and each coordinate lies in [0, 1]. It supplies C, E, A : ℝ → ℝ with the initial equalities, `HasDerivAt` at every t ≥ 0, and the cube bounds.
3. **The two sets of field definitions match.** `PathExists.exoC/exoE/exoA` and `Return.exoC/exoE/exoA` are separate constants, because each file has its own namespace and neither imports the other. Their bodies are textually identical, with the same argument order, so they are definitionally equal by unfolding. At the stated constants, the derivative premises of `critical_boundary` (`exoC 1 3`, `exoE 1 4 1`, `exoA 1`) are exactly the specialized outputs of `path_exists`.
4. **`critical_boundary` covers every solution.** It requires only the three forward `HasDerivAt` equations and the initial values. It does not assume the path stays in the cube; it proves that through `walls`. So the universal half applies to every full-derivative trajectory on t ≥ 0, not only to the one that `path_exists` builds. Its conclusion gives 0 < C(t) ≤ e^(−t)/(100 + 40t), C → 0, and not C → 1. "No trajectory converges to (1, 0, 1)" follows from the last of these.
5. **Uniqueness is not needed, and the wording should say so.** The record's current statement says "the exact solution". Uniqueness would have to come from `path_unique_on_moving`, which is stated for product-valued paths with one-sided derivatives inside the moving cube. Converting to it is a real composition step, not a renaming. The proposed promotion wording, "there exists … every such trajectory …", correctly avoids that step. **Adopt it in place of "the exact solution", rather than in addition to it.**

## R21-03: Require a small combined Lean declaration before the first promotion (recommendation)

The composition is correct, but it currently exists only in prose. By the audit's own rule, "Do not call an uncompiled new composition a kernel-checked declaration", the record could say only "verified via an explicit composition of two kernel-checked declarations". For the first formal promotion, the precedent matters more than the size of the gap.

A combined theorem costs about ten lines, in a module that imports both `PathExists` and `Return`. The existence part would be `obtain ⟨C, E, A, …⟩ := PathExists.path_exists 1 1 3 4 1 1 …`, and the bound part would be `Return.critical_boundary C E A …` (by `exact`, using definitional unfolding). With a fresh CORE_PASS and axiom audit, the definitional-equality step becomes kernel-checked as well.

I recommend this as the standard for every later promotion that rests on composition. The cost is small, and it removes the one item that remains a matter of reviewer judgment.

## R21-04: The other five rows match the accepted evidence

I checked each row against my earlier reviews.

- **CLAIM-001.** The premise is E → 0, not λ → 0 (R12, R17-03). The open item on density correspondence is right. Promoting the scalar subclaim needs a new ID.
- **CLAIM-002.** The caution about K = 0 is right: the weighted bound proves nothing about E when K = 0, so the E part needs its own estimate. Assembling the four core assertions separately is the right plan.
- **CLAIM-003.** Correctly, the equality family (`equal_critical_*`, reviews 14 to 16) is kept out of the strict-force record. The proposed separate IDs for the (8, 1, 8, 4, 1) family are right. "t^16 C → K under its IsPath premise" matches R16-05.
- **CLAIM-004.** The audit says correctly that existence and uniqueness within the cube are not universal invariance. That matches R11-03 and R11-02, which remain open.
- **CLAIM-005.** No empirical promotion. The failures in language models are kept on record, and the human data are marked inconclusive. This matches R7-03 and the predictions record.

## R21-05: Provenance and the research lanes

- **Provenance.** Transporting the Lean evidence by unchanged Git blobs is valid for showing which source was verified. The audit says correctly that this is not a fresh compilation. CI on `223931a` has since passed: Standalone Mathlib verification CORE_PASS, all Python shards plus the `tests` gate, and the GFM link check.
- **The research lanes are scoped correctly.** R1-04 (the reader's handling of "used to be" and "no longer") stays a separate PR for the parser. R7-03 is the measurement floor. Writing the CLAIM-005 test design down before any outcome is seen is the right order. I support this.
- **The stale sentence.** CLAIM-006's "mechanical verification remains outstanding" should be corrected in the status-change PR, and the history kept, as the audit says.

## Verdict

No blockers to the audit. CLAIM-006 is a sound first candidate.

I recommend two conditions for the status-changing PR:
- (a) the "there exists / every trajectory" wording replaces "the exact solution";
- (b) a compiled combined declaration with a fresh CORE_PASS (R21-03).
