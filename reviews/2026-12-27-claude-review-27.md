# Claude review 27: Step 6.5b CLAIM-002 formal promotion (PR 296)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-27 (handoff received 2026-12-26, 8:40 PM ET)
- Version reviewed: `613a963a5124d442fcc9f62ee1ca00a0cbe16373` (PR 296 head)
- Review condition: EXPOSED (prior refs: Claude review 26)
- Scope: correspondence of assertion 4 and of the combined declaration with the published Theorem 3.
- What I ran:
  - I read the new declarations in `lean/Claim002.lean`: `upper_root`, `upper_wall_push`, `upper_envelope`, `vanature_local_exp`, `subcritical_distinct_outcomes` and `claim002_theorem3`.
  - I compared them with Theorem 3 in the pinned paper (`327ead4`).
  - I read the CLAIM-002 diff and checked CI.

## R27-01: `upper_root` is the paper's E₂, with the transverse sign

**Paper.** "For 0 < λ < λ꜀, the Vanature fixed point (0, E₂, 1 − E₂), where E₂ is the larger root of δE(1 − E) = βλ …"

**Lean.** For positive α, β, γ, δ and 0 < λ below the two-branch λc, there exists v with 1/2 < v < 1 and δv(1 − v) = βλ. Every root u satisfies u ≤ v, so v is the larger root. Also α(1 − v) < γv.

**Why it holds on both branches.** Below λc we always have βλ < δ/4. On the α > γ branch, λc = δαγ/(β(α+γ)²) ≤ δ/(4β) by AM–GM. So the two roots are real and distinct, and v > 1/2.

The transverse coefficient α·A − γ·E at C = 0, A = 1 − v is α(1 − v) − γv. It is negative exactly when v > α/(α+γ):

- For α ≤ γ, that is automatic, because α/(α+γ) ≤ 1/2 < v.
- For α > γ, v(1 − v) is decreasing on (1/2, 1). Since v(1 − v) < αγ/(α+γ)², which is the value at α/(α+γ), we get v > α/(α+γ).

So the strict sign holds on **both** branches, including equal coupling α = γ. This closes the gap the old record noted, where `Transition.letgo_stable_below` needed α > γ. I checked the three field values at (0, v, 1 − v) by hand, using max(v − 0, 0) = v.

## R27-02: `vanature_local_exp` is genuine nonlinear stability, relative to the cube

**The statement.** It has the same shape as `asis_local_exp`: r, M, s > 0, existence for every cube start with \|c\| + \|e − v\| + \|a − (1 − v)\| < r, and d(t) ≤ M·d(0)·e^(−st) for every forward path.

**The proof is not a linearization argument.** It works directly on the nonlinear field.

- `upper_wall_push` shows that the field points strictly inward on each face of a shrinking weighted box: C ≤ d·q, \|E − v\| ≤ q and \|A − (1 − v)\| ≤ b·q, with q = R·e^(−st) and b fixed by (1 − v)·b = 1/2.
- `upper_envelope` turns that into the time bound with the existing strict three-barrier lemma `Return.barrier3_closed_strict`, applied to the squared box margins, with cube membership supplied by `Threshold.stays_cube`.
- The side conditions (4q ≤ v, b·q ≤ (v − 1/2)/2, and so on) keep the box where max(E − C, 0) = E − C and where the C-coefficient stays below half its value at V. That is what makes the face estimates hold without any smoothness assumption elsewhere.

This is the "nonlinear stability, no linearization-only inference" that the record asks for. It is also a more elementary route than the Lyapunov form I suggested in R26-04.

**Scope.** V lies on the C = 0 face, so "nearby" means cube starts, with c ≥ 0, as for Asis (R26-01). This is the paper's state space.

## R27-03: `subcritical_distinct_outcomes` is correct but minimal (nonblocking)

**The statement.** At one subcritical force there exist v and c ∈ (0, 1] such that two things hold. Every forward path from (1, 0, 1) tends to Asis. Every forward path from (c, v, 1 − v) tends to (0, v, 1 − v). Both starts have C(0) > 0, and existence is included.

The first start is Asis itself, so its "convergence" is staying at rest, which follows from `asis_local_exp` with d(0) = 0. The second is a start within r of V, with c = min(r/2, 1/2). This does establish the paper's "the outcome depends on the initial state". Indeed, any start within the Asis radius and any start within the V radius would do.

The witness is the weakest that is still honest. If the record wants it to read as bistability rather than "one rest point versus a point near the other", one option is two starts differing only in C, with the same E and A. That can follow from the two radii only when those radii happen to overlap in E and A, so it may not exist in general. I suggest no change, only that the record describe it as "a rest point and a nearby start" rather than as "two selves" in any wording a reader might take as dynamic. Sol's handoff phrase "two initially positive selves… solely because of their initial conditions" is literally true.

## R27-04: The combined declaration matches the four assertions exactly

`claim002_theorem3` assumes only that α, β, γ, δ, η > 0, and its conjuncts are:

| Paper | Conjunct | Source |
| --- | --- | --- |
| Asis is a fixed point, locally exponentially stable for every constant λ > 0 | ∀ λ > 0, `asis_local_exp` | R26-01 |
| constant λ > λc: every C(0) > 0 trajectory converges to Asis | ∀ λ above the two-branch λc, every cube start with c > 0, `supercritical_return` | R26-02 |
| βλ₀ > δ/4, continuous λ(τ) ≥ λ₀: the same | ∀ λ₀, λ(·), `moving_force_return` | R26-03 |
| 0 < λ < λc: upper Vanature is a fixed point and locally exponentially stable, so the outcome depends on the initial state | ∀ λ ∈ (0, λc), `vanature_local_exp` and `subcritical_distinct_outcomes` | R27-01 to R27-03 |

Each conjunct is the corresponding component theorem with its own hypotheses kept separate, so no hypothesis leaks between parts. This meets the composite rule (R21-03), and CLAIM-002's four-assertion scope is complete.

The paper's further sentences are correctly left outside the claim and in the record's "keep separate" list. They are the Eclipse range, the 3.28 condition, λc equality, no loops, and the multi-cell statements.

## R27-05: Records and lanes

- **The record's new rows** name each declaration with accurate hypotheses. The Status line follows the CLAIM-001 pattern ("proposed promotion, effective only after …"). After CI, the formal line should cite the fresh run.
- **The lanes stay separate.** Empirical is unestablished, originality is unassessed, and canonical inclusion is undecided.
- **R26-05 is deferred.** That is acceptable, and the record says it is a separate maintenance change. It is now more worth doing, because `Claim002.ForwardPath` is in an accepted claim's combined statement.
- **R26-02 (a shared λc) still applies.** It appears five times inline in `claim002_theorem3`.

## Checks and verdict

- **GitHub CI on `613a963`: all green.**
  - "Standalone Mathlib verification" ([run 52039177759](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52039177759)) ends with `Result: CORE_PASS`. It covers 2,027 environment constants and 1,121 source theorems: 1,116 PASS and 5 EXTERNAL_NOT_RUN. `@proves` covers 1,052 PASS and 5 EXTERNAL_NOT_RUN.
  - Against the Step 6.5a run (52031866628), that is +6 constants and +6 source theorems (4 public and 2 private), and +4 `@proves` entries, exactly as the diff predicts. No environment-only lemma was added.
  - The Python mirrors, updater tests, regression shard, `tests` gate and GFM link check all passed.
- **Verdict: no blockers to CLAIM-002's formal promotion.** `claim002_theorem3` states the four assertions of Theorem 3 as published. They hold on both coupling branches, with existence, for every forward path, and with stability relative to the cube. R27-03 (describe the outcome witness accurately), R26-02 (a shared λc), R26-05 (a shared half-line module) and citing run 52039177759 in the record are nonblocking. Acceptance is Connor's.
