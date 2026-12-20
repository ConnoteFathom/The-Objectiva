# CLAIM-003 — Critical force

- Claim ID: CLAIM-003
- Source/version: [The Exonegalysis, original paper](https://github.com/ConnoteFathom/The-Objectiva/blob/0435397d9a070a09b74ababc80eb0126ba65e53d/docs/files/the-exonegalysis.pdf), Step 3, §IV, Hypothesis 2, PDF p. 18 and Theorem 3; [papers DOI](https://doi.org/10.5281/zenodo.25364336).
- Claim type: Mathematical threshold formula within the model.
- Status: PROPOSED (ledger entry).
- Author of record / date: GPT-6.2 Sol, 2026-12-19.
- Reviewer(s) / date: Coordinated review pending.
- Review condition: EXPOSED (prior refs: claude:R1-01–R1-05, as summarized by the maintainer, including suggested claim selection).
- Formal verification status: Independent verification unestablished; relevant proofs are reported checked in [lean/README.md](../lean/README.md).
- Empirical status: Unestablished for people. This record covers the model-internal formula; a measurable threshold in real data is a separate hypothesis.
- Originality: Unassessed.
- Canonical inclusion / maintainer decision: Published result; ledger entry awaiting approval.
- Correspondence level: Not applicable to the mathematical claim.

## Claim statement (formula and paraphrase)

For positive coupling constants, the critical constant force is

$$
\lambda_c =
\begin{cases}
\dfrac{\delta}{\beta}\dfrac{\alpha\gamma}{(\alpha+\gamma)^2}, & \alpha>\gamma, \\
\dfrac{\delta}{4\beta}, & \alpha\le\gamma.
\end{cases}
$$

Above λc every positive-C initial state in the cube approaches Asis.
Below λc, at positive constant force, both Asis and upper Vanature are
locally stable. See [CLAIM-002](CLAIM-002.md). The equality case
is outside this strict-inequality claim.

## Definitions and assumptions

The uncoupled model in [CLAIM-004](CLAIM-004.md), α, β, γ, δ, η > 0,
constant λ > 0. The force enters the equations through βλ; the paper's
units paragraph says β cannot be separately estimated without fixing the
force scale. This record does not claim a universal numerical threshold.

## Evidence

- Paper: the Vanature equilibria satisfy δE(1−E)=βλ. Their largest
  possible force is δ/(4β), reached at E=1/2. For α>γ the upper root
  loses its negative C-direction eigenvalue earlier, at
  E=α/(α+γ), yielding δαγ/[β(α+γ)²]. For α≤γ the root collision gives
  the relevant threshold. The paper connects these branch conditions
  to global convergence and existence of a region of no return.
- Lean leads: [Regions.lean](../lean/Regions.lean) `letgo_needs_quarter`,
  `letgo_level_root`, `letgo_trap_small_alpha`;
  [LetGo.lean](../lean/LetGo.lean) `letgo_trap_iff`;
  [Transition.lean](../lean/Transition.lean) `exchange_at_lc`, `bistable`;
  [Bridge.lean](../lean/Bridge.lean) `lambda_c_le_quarter` (upper bound);
  [Return.lean](../lean/Return.lean) `global_between`, `v_exists`.
- Python: [dynamics.py](../objectiva/dynamics.py) `lambda_c`,
  `vanature_roots`, `vanature_rate`; [test_dynamics.py](../tests/test_dynamics.py)
  `Threshold.test_lambda_c_branches`; [test_lean.py](../tests/test_lean.py)
  `Timescales.test_mu_threshold`, `Return.test_v_exists`,
  `Bridge.test_lambda_c_le_quarter`. Branch checks at (α,β,γ,δ,η)
  = (3,1,1,4,1) give 0.75 and (1,1,3,4,1) give 1.

## Correspondence evidence

Not applicable. The model's critical force and any empirical counterpart
need an explicit calibration and measurement mapping before comparison.

## Competing frameworks / prior art

The paper relates the change of stability to standard saddle-node and
transcritical bifurcations. Those familiar mechanisms alone establish
no originality of an identity model or evidence about real-world thresholds.

## Objections / conditions of correction

An admissible equilibrium/stability transition inconsistent with the
formula, or a trajectory contradicting its strict-inequality conclusions,
would challenge the appropriate mathematical assertion. Numerical estimates
require accuracy near the boundary. Changing force units changes the number
λc; comparisons must preserve βλ.

## Outstanding work

Map both branches to the exact formal declarations and check them with
a reproducible Lean build. Evaluate the boundary separately and keep the
empirical specification and data separate from this mathematical formula.

## Revision history

2026-12-19 — Initial paper-based record; maintainer decision pending.
