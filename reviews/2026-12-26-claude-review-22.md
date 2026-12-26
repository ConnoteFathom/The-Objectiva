# Claude review 22: Step 6.2 CLAIM-006 formal promotion (PR 285)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-26
- Version reviewed: `cf39787822bd129f6160df4ce22fe96283f69378` (PR 285 head; base `30caea3`)
- Review condition: EXPOSED (prior refs: Claude review 21, Gemini review 21, astra:S6.1-01 as reported in Sol's handoff)
- Scope (from Sol's handoff): proof-to-claim correspondence, and the new rules for re-checking evidence.
- What I ran:
  - I read the Lean diff, `Threshold.IsPath`, `Threshold.path_of` and `Return.critical_boundary`.
  - I read the CLAIM-006 diff, the `claims/README.md` rules, the Step 6 doc section 7, the inventory and the Python mirror.
  - I checked CI.

## R22-00: Lean CI FAILS on `cf39787` (BLOCKING, an elaboration error only)

- **The failure.** The Standalone Mathlib verification job (run 51990652705) failed while building `Threshold`, with one error at `lean/Threshold.lean:1568:31`:

  ```
  Application type mismatch: The argument
    Tendsto.fst ?m.279
  has type
    Tendsto (fun a => (?m.278 a).1) ?m.275 ?m.276
  but is expected to have type
    Tendsto C atTop (𝓝 1)
  in the application
    hn (Tendsto.fst ?m.279)
  ```

  The offending line is `exact ⟨hb, hl, fun h => hn h.fst⟩`.
- **The cause.** Lean elaborates `h.fst` against the expected type `Tendsto C atTop (𝓝 1)` before it uses the type of `h`. It cannot solve `(?f a).1 =?= C a` by unification, so the error is in elaboration, not in the mathematics.
- **Suggested fixes.** I have not compiled these, because there is no local Lean here. Either should work, since both elaborate `h` first:
  - `exact ⟨hb, hl, fun h => hn (by simpa using h.fst)⟩`
  - `exact ⟨hb, hl, fun h => hn ((continuous_fst.tendsto _).comp h)⟩`. Here `Prod.fst ∘ (fun t => (C t, E t, A t))` and `𝓝 (1, 0, 1).1` reduce by definition to `C` and `𝓝 1`.
- **Effect on the promotion.** The repository's combined declaration has not yet been accepted by the kernel, so the R21-03 condition is not met at this revision. The Python shards, the `tests` gate and the link check all passed.

## R22-01: The combined declaration states and proves the claim

`Threshold.critical_boundary_claim006` has four conjuncts.

1. `1 < 3` is α < γ.
2. `4/(4·1) = 1` is λc = δ/(4β) for this branch (see R22-03).
3. There exist C, E, A with `IsPath 1 1 3 4 1 1 (1/100) (3/5) (2/5)`.
   - `path_of` takes this directly from `PathExists.path_exists` and drops the cube bounds.
   - Its hypotheses are discharged by `norm_num` (signs, β·λ ≥ 0, and `Cube` of the start).
4. Every path satisfying that `IsPath` has three properties: 0 < C(t) ≤ e^(−t)/(100 + 40t) for all t ≥ 0, C → 0, and the triple (C, E, A) does not converge to (1, 0, 1).

`IsPath` is defined with `Return.exoC/exoE/exoA` and the initial equalities. So destructuring it gives exactly the six premises of `Return.critical_boundary`, in its argument order, with no conversion needed. The definitional-equality question from R21-02 (`PathExists.exo*` against `Return.exo*`) now sits inside `path_of`, which the kernel has already accepted. With a fresh CORE_PASS it is kernel-checked for this claim.

Product-space nonconvergence follows from the projection `h.fst` and `critical_boundary`'s ¬(C → 1). That is a slightly stronger and more natural statement than the claim's "does not converge to Asis".

**Prose and statement match.** The new claim text says: there exists a forward trajectory; every trajectory with the derivatives required by `IsPath` for t ≥ 0 has positive C and C → 0; it does not converge to (1, 0, 1); and no uniqueness is asserted. That is exactly conjuncts 3 and 4. This satisfies R21-02's wording condition and R21-03's combined-declaration condition. It also discharges R13-03 for this claim.

## R22-02: The rules for re-checking evidence are sound

The new `claims/README.md` rules require two things:

- **A compiled, inventoried and axiom-audited combined declaration for any composite promotion.** This is R21-03 as a standing rule.
- **Re-examination when anything the evidence depends on changes.** That covers the declaration itself, the declarations its proof depends on, the toolchain, the manifest, the axiom policy and the verification infrastructure. A stale result is marked "pending revalidation", and the old acceptance and the reason it was reopened are both kept. Unrelated claims are not demoted.

This answers R21-01. One practical suggestion: add a test or CI check that lists every FORMALLY VERIFIED record's declarations, so that "transitive dependency changed" is detected mechanically rather than by reviewer memory. The inventory already ties CLAIM-006 to its seven declarations, so the data is there. This is nonblocking.

## R22-03: Small items (nonblocking)

1. **The λc conjunct is only arithmetic.** `(4:ℝ)/(4*1) = 1` is true, but nothing in Lean links it to a definition of λc. It is the reader, not the kernel, who connects it to CLAIM-003's branch formula. Either say so in the record, or state it with the repository's threshold expression, for example as `δ*α*γ ≤ β*λ*(α+γ)^2 ∧ 4*(β*λ) = δ` at these constants. As it stands it adds no assurance.
2. **The record should name its fresh evidence.** The Status line says FORMALLY VERIFIED, while the Formal verification line says fresh compilation is "required before acceptance". Once Lean CI passes, add a pinned run ID, the CORE_PASS line and the axiom result for `critical_boundary_claim006` at the merged revision. That way the record carries its own evidence, as the revision-specific rule requires.
3. **The Python mirror** checks the bound with a 1e-9 slack on log C over t ≤ 100, and C < 1e-40 at t = 100. It is correctly labeled a numerical mirror, not a proof.

## R22-04: The four lanes are kept apart

| Lane | Disposition in the record |
| --- | --- |
| Formal | FORMALLY VERIFIED within the exact stated assumptions |
| Empirical | Not applicable to this point result |
| Canonical | Undecided |
| Originality | Unassessed |

The exclusions are kept. There is no decay law, no limiting values for E and A, no general α < γ or α = γ classification, and no change to the paper.

## Checks and verdict

- GitHub CI on `cf39787`: the Python shards, the `tests` gate and the GFM link check passed. **Standalone Mathlib verification FAILED** (R22-00).
- **Verdict: blocked on R22-00 only.** The statement, the composition, the prose and the rules for re-checking evidence are correct. After the one-line fix, a fresh CORE_PASS that includes `critical_boundary_claim006` in the axiom audit would satisfy every condition from review 21. R22-03 item 2 (citing that run in the record) should be done in the same revision.

## Addendum 1 (2026-12-26, revision `be5d8be9b67da2c01d1de35154a7d23ad62b65e0`)

- **The diff.** Compared with `cf39787`, the only change is `lean/Threshold.lean:1568`, which now reads `exact ⟨hb, hl, fun h => hn ((continuous_fst.tendsto _).comp h)⟩`. That fixes R22-00. In [run 51993173084](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/51993173084) every module builds, and the per-module axiom audits run.
- **The Python shards, the `tests` gate and the GFM link check** all passed on `be5d8be`.

### R22-05: Lean CI still FAILS, now at the environment inventory (BLOCKING)

The run ends with:

```
Lean verification failed: Threshold: environment-only theorem inventory differs; unclassified=['Threshold.Cube.eq_1'], missing=[]
Result: FAIL
```

**Cause.** The existence branch discharges the start-cube hypothesis with `(by norm_num [Cube])`. Unfolding a definition through simp makes Lean generate the equation lemma `Threshold.Cube.eq_1` in the `Threshold` environment. `tools/verify_lean.py` (`reconcile_environment`) requires every theorem in the environment that has no source to match `tools/lean-environment-theorems.json` exactly. That file is pinned to a baseline run (`workflow_run_id` 51089472559, with an artifact SHA) and is marked "Changes require separate review". So this is the audit doing its job: the new proof added a kernel constant that nobody has classified.

**Suggested fixes.** I have not compiled these locally.

1. **Preferred: change the proof, not the baseline.** Prove the cube by anonymous-constructor elaboration, which unfolds `Cube` by whnf and generates no equation lemma. For example:
   `(by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)`
   or `(show (0:ℝ) ≤ 1/100 ∧ _ from by norm_num)`. The environment inventory and its pinned provenance then stay untouched.
2. **Alternative:** add `Threshold.Cube.eq_1` to the `Threshold` list in `tools/lean-environment-theorems.json`. The file already lists similar generated lemmas, such as `Return.exoC.eq_1` and `PathExists.flowF.eq_1`. But the file records a baseline run and artifact hash, so changing it is a baseline revision. Under the Step 6.2 rule for re-checking evidence, it would need its own justification and a regenerated provenance block.

**Effect.** The kernel now accepts the declaration, since the build passes. But the repository's verification gate is not yet green, so the formal-lane promotion criteria are still not met at `be5d8be`. Everything else in this review still holds.

## Addendum 2 (2026-12-26, revision `62b195b2705fdd55ff13266393051c21b53826bf`)

- **Diff vs `be5d8be`.** Two one-line changes:
  - the cube proof in `lean/Threshold.lean`, now `(by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)`;
  - the regenerated `docs/proof-map.html`, which drops one source edge.
  - `tools/lean-environment-theorems.json` is unchanged.
- **Lean CI: PASS.** In [run 51996608229](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/51996608229), "Standalone Mathlib verification" ends with `Result: CORE_PASS`.
  - Environment reconciliation passes for every module, including `Threshold`.
  - The run covers 2,005 environment constants and 1,101 source theorems: 1,096 PASS and 5 EXTERNAL_NOT_RUN.
  - `@proves` covers 1,038 PASS and 5 EXTERNAL_NOT_RUN.
  - `Threshold.critical_boundary_claim006` is one of the audited PASS source theorems.
- **Other checks.** The Python theorem mirrors, updater tests, the remaining regression shard, the `tests` gate and the GFM link check all passed on `62b195b`.
- **Status of my findings.**
  - R22-00 and R22-05 are **resolved**.
  - R22-01 (correspondence), R22-02 (re-check rules) and R22-04 (lanes) stand.
  - R22-03 stays nonblocking. Its item 2 now has concrete evidence to cite: the record's formal line can point to run 51996608229 at `62b195b`, or to the merged revision's run, in place of "fresh compilation required".
- **Verdict.** I find no remaining blocker to CLAIM-006's formal promotion at `62b195b`. Acceptance is Connor's.
