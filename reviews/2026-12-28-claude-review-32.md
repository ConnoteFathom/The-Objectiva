# Claude review 32: Step 6.7a, CLAIM-005 measurement and falsification plan (PR 306)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-27 (ET)
- Revision examined: `8183434acd2edc21dcd7c0a55f91542913b41a6e` (PR 306)
- Condition: EXPOSED (I have read Sol's handoff, my earlier reviews, and the predictions and experiment records; I have not read Astra's Step 6.7a review; Gemini's review arrived while I was writing and did not change any finding below)
- Scope, as assigned: correspondence of the five tests with the exact model, identifiability, clock and units, and reproducibility from freeze to analysis

The plan is careful and honest about what is not known. It keeps every negative result, separates the four evidence stages, and refuses to fit a threshold back from outcomes. I found **no blocker**. There are two substantive findings (R32-02 and R32-03) that should change the next deliverable before any qualification run, and several smaller corrections.

## R32-01: Correspondence of the five tests with the model (no blocker)

| Feature | Formal backing in the repo | Does the test row match? |
| --- | --- | --- |
| 1. Return above λc; no stable Vanature | `Claim003.claim003_critical_force` conjunct 4; `Claim003Sharp` (accepted) | Yes. When γ < α and λc < λ < δ/(4β), upper Vanature rest points still exist but are unstable. Trajectories can therefore linger near them for a long time with small C. The row correctly counts only *disturbance-resistant* Vanature-like endpoints and treats finite non-return at an inadequate horizon as inconclusive. |
| 2. Bistability; possible Eclipse | `Claim002.claim002_theorem3`, `Claim002Interior.interior_pair` (accepted); lasting Eclipse: `LastingAny` (repo, not a ledger claim) | Partly. See R32-02: which outcome a low-C start reaches depends on A(0), which is not measured. |
| 3. One-sided hysteresis and kick | Asis stable at every λ > 0 (Step 6.6 conjunct 3); `Return.kick_absorbed`: from (1, E_k, 1) with E_k(α+γ) < α, return at every βλ > 0 | Yes. The small-kick bound E_k < α/(α+γ) matches `kick_absorbed` exactly, and it holds at every positive force, not only above λc. Large-kick relapse sizes are proved only at (1,1,3,4,1) (`Kicks.lean`). Elsewhere the "effective large kick" must be the calibrated model's prediction, which the row already requires. |
| 4. Slowing, exponent −1/2 | `Timescales.bottleneck_delay` and `bottleneck_upper` (two-sided passage bounds ∝ 1/σ), `bottleneck_c_rate` | The exponent matches. The test as designed may be unmeasurable: see R32-03. |
| 5. Finite E bound | E′ = E(−βλ + δ(1−A)(1−E)) ≤ E(δ − βλ) when A ≥ 0, which holds in the cube (CLAIM-004) | Yes. With A_min = 0, T_max = ln(E₀/ε)/(βλ − δ) is exact for the model, and using upper E₀, upper δ and lower βλ is the conservative direction. **One concrete addition:** βλ > δ means λ/λc > δ/(βλc) = (α+γ)²/(αγ) when γ < α, and = 4 when α ≤ γ. This ratio is always ≥ 4. At α/γ = 5 it is 7.2. The "high-force finite-bound arm" must be placed there, well beyond the 2.0 bin, and the registration should state the ratio. |

The paper's H2 also says "absence of a stable Vanature rest point". The CLAIM-005 paraphrase says exactly that, not "absence of Vanature rest points". This matters for γ < α, as noted under feature 1.

## R32-02: Basin assignment depends on the unmeasured A(0) (substantive, nonblocking for this design step)

Features 1 and 2 assign "near-Asis" and "low-C/high-E" starts and predict their destinations. In the model, the destination below λc is decided by the threshold surface thr(E, A) and the let-go surface lg(E, A) (`Threshold.home_iff`, `Split.three_bands`). Both depend on A. The plan rightly does not measure A and estimates A(0) from calibration only. That means each start's predicted basin carries A(0) uncertainty, and near λc the surfaces lie close to C = 0: at the app constants, thr ≈ 0.03–0.06 at 0.9λc.

**Suggested:** in the next deliverable, make each start's predicted destination a frozen probability under the joint calibration uncertainty in A(0) and the rates. Starts whose predicted-basin probability is not decisive (for example, between 0.1 and 0.9) are ineligible for the feature-2 frequency bar, but their outcomes are kept and scored. Better still, produce starts by a fixed preparation history (for example, a long hold at a known supercritical dose followed by a fixed E burst). Then A(0) is the frozen model's propagation of a known history, not a free parameter. State plainly that this makes the observation model depend on the ODE.

A related identifiability point: A enters only as αA in the C equation and as δ(1−A) in the E equation. Near Asis, where A ≈ 1, δ is nearly invisible, yet λc is proportional to δ. So δ, and with it λc, can only be identified from calibration runs that drive A well below 1 (sustained E > C) at several doses. Require such runs. Report a profile interval for λc itself, not only for the separate rates, because bin eligibility depends on λc's interval.

## R32-03: For α < γ, the slowing test may be impossible to measure (substantive)

The −1/2 passage law is a property of E near the collision point E = 1/2 on the C ≈ 0 face. During the upper half of that passage (E ≥ 1/2, A ≤ 1 − E + C), `bottleneck_c_rate` gives C′ ≤ ((α − γ)/2 + αC)·C when α ≤ γ. **So C decays exponentially while it is small during the slow passage, and cannot grow.** Roughly half of a passage of length T ∝ (λ−λc)^(−1/2) is spent in that half, so C shrinks by roughly exp(−(γ−α)T/4) or more. That is the mechanism of CLAIM-006 at λ = λc. Near threshold, the predicted C falls far below any measurement floor long before it recovers. This also matches the earlier LM observations: near-gone runs were captured by rivals and did not slow.

Consequences for the registration:
- Define passage entry and exit on E alone, plus timestamps. Drop the C band from the passage definition, or freeze it only as a predicted value, not as an eligibility condition. Otherwise eligible passages may not exist.
- Before qualification, use the frozen model to compute the minimum predicted C during passage for each excess bin. If it falls below the qualified floor, that bin cannot test "return after passage". Its passage time can still be scored from E.
- The α = γ boundary keeps C nearly constant to first order, but the plan correctly says it cannot be identified as α = γ.
- State in advance that the α ≤ γ slowing stratum may be found infeasible. That would be an inconclusive measurement, not a failure, and it should be expected rather than discovered.

## R32-04: Clock and optimizer state (nonblocking)

t = updates/100 at a fixed learning rate is a sound clock, because the rates absorb the time unit. One alternative explanation is missing: **optimizer state**. Adam-type moment buffers carry memory of past gradients, so after a dose change (the hysteresis, kick and dose-step arms) the system is not described by (C, E, A) alone. Fix the optimizer and its betas in the registration. Log the moment-buffer norms. Treat lag after dose changes as an alternative to model hysteresis. A matched arm that resets the optimizer state at the dose change would separate the two.

## R32-05: Reproducibility from freeze to analysis (nonblocking)

The freeze list is thorough. Add the following to the registration hash:
- The commit and solver settings of the forecasting code: the pinned `objectiva/dynamics.py` simulate and its tolerances, and the calibration-fit code and optimizer.
- The probe weights and normalization as files with hashes, not only their construction recipe.
- GPU nondeterminism flags. Bit-identical training is not guaranteed, so declare that replication is statistical, not bitwise, and that a re-run of the analysis code on the frozen data must be bitwise.
- A synthetic end-to-end control, which the plan already proposes as the next deliverable. Data generated from the ODE itself with the frozen observation noise should pass. Data from each comparator should fail the superiority bar. This checks that the pass bar can be met and can be failed.

## R32-06: Small corrections

- Feature 2 "low-C starts Vanature-like ≥ 0.80": replace with "starts predicted (R32-02) to lie below lg". At strongly subcritical doses, many low-C starts lie in the lasting-Eclipse band or come home.
- The Friedkin–Johnsen comparator is labeled correctly ("motivated by"). Keep that wording.
- §5, feature 4: "Fit log passage time to log(λ−λc)". The model's constant depends on δσ with σ ∝ sqrt((λ−λc)β/δ). Fit the exponent with the frozen δ, but also report the free-constant fit, so a wrong δ does not show up as a wrong exponent.

## Checks and verdict

- **GitHub CI on `8183434`: all green.** "Standalone Mathlib verification" ([run 52196222340](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52196222340)) ends with `Result: CORE_PASS`. The counts are unchanged from Step 6.6b (2,052 constants; 1,139 + 5 source theorems; 1,066 + 5 `@proves`), as a docs-only diff should leave them. The Python mirrors, updater tests, regression shard, `tests` gate and GFM link check all passed.
- **Verdict: no blockers** for a design document that authorizes no run. R32-02 (A(0) in basin assignment and the identifiability of δ and λc) and R32-03 (C decays during the α < γ passage) should be resolved in the next deliverable, the executable qualification spec, before any qualification run. Acceptance is Connor's.
