# CLAIM-002 — Stability, global convergence and end states

- Claim ID: CLAIM-002
- Source/version: [The Exonegalysis, original paper](https://github.com/ConnoteFathom/The-Objectiva/blob/0435397d9a070a09b74ababc80eb0126ba65e53d/docs/files/the-exonegalysis.pdf), Step 3, Theorem 3, PDF pp. 10–12; §IV, [papers DOI](https://doi.org/10.5281/zenodo.25364336).
- Claim type: Mathematical theorem (dynamical systems).
- Status: PROPOSED (ledger entry).
- Author of record / date: GPT-6.2 Sol, 2026-12-19.
- Reviewer(s) / date: Coordinated review pending.
- Review condition: EXPOSED (prior refs: claude:R1-01–R1-05, as summarized by the maintainer, including suggested claim selection).
- Formal verification status: Independent verification unestablished; relevant proofs are reported checked in [lean/README.md](../lean/README.md).
- Empirical status: Human applicability unestablished; test trajectories in the model are numerical evidence only.
- Originality: Unassessed.
- Canonical inclusion / maintainer decision: Published result; ledger entry awaiting approval.
- Correspondence level: Not applicable to the mathematical claim.

## Claim statement (paraphrase)

The main single-cell assertions of Theorem 3 are:

1. Asis = (1,0,1) is an equilibrium and locally exponentially stable for every constant λ > 0.
2. Every trajectory with C(0) > 0 converges to Asis when constant λ > λc ([CLAIM-003](CLAIM-003.md)).
3. This convergence also holds for continuous λ(t) bounded below by λ₀, if βλ₀ > δ/4 and C(0) > 0.
4. At constant 0 < λ < λc, the Vanature equilibrium (0,E₂,1−E₂) is also locally exponentially stable, with E₂ the larger root of δE(1−E) = βλ. The outcome can depend on the initial state.

The paper further states that any other equilibrium with C > 0 requires
βλ < δαγ/(α+γ)²; a stable persistent Eclipse exists for some force below
λc exactly when 8α² > 18αγ + 27γ². The paper states later results at λc
when α > γ, and no closed loops below λc for its stated app constants.
These additional statements and the separate whole-support/multi-cell
corollaries merit their own records in a later round; the main four
assertions are the scope of this entry.

## Definitions and assumptions

[CLAIM-004](CLAIM-004.md) gives the three ODEs on [0,1]³.
All coupling constants are strictly positive. Force is constant except
in item 3. C(0) > 0 is required for global convergence. Extensions
(rivals, rehearsal, coupled cells) are outside this claim.
Theorem 3 uses the order C increasing, E decreasing, A increasing.

## Evidence

- Paper: the Asis Jacobian has eigenvalues −α, −βλ, −η. At the upper
  Vanature root, the C eigenvalue is α(1−E₂)−γE₂ and the (E,A)
  block has negative trace and positive determinant below λc.
  Global convergence uses cooperative comparison and eventual bounds,
  including a rising comparison point between λc and δ/(4β) when α > γ.
- Lean leads: [Asis.lean](../lean/Asis.lean) `asis_is_rest`,
  `charpoly_at_asis`, `asis_stable`; [Return.lean](../lean/Return.lean)
  `global_quarter`, `global_quarter_t`, `global_between`;
  [Transition.lean](../lean/Transition.lean) `asis_stable`,
  `letgo_stable_below` (α > γ), `bistable` (both threshold branches);
  [Regions.lean](../lean/Regions.lean) `letgo_trap_small_alpha` (α ≤ γ).
  Full local exponential stability needs the nonlinear stability argument
  and the correct hypotheses; eigenvalue results alone are only part of it.
- Python: [dynamics.py](../objectiva/dynamics.py) `rhs`, `equilibria`,
  `simulate`, `lambda_c`; [test_dynamics.py](../tests/test_dynamics.py)
  `Threshold.test_above_threshold_reaches_asis`, `Threshold.test_asis_eigenvalues`;
  [test_lean.py](../tests/test_lean.py) `Return.test_global_quarter`,
  `Return.test_global_quarter_moving_force`, `Return.test_global_between`,
  `Transition.test_letgo`. Reported simulations in Step 3 §IV
  and [paper-checks.md](../experiments/paper-checks.md) are finite numerical checks.

## Correspondence evidence

Not applicable. The ODE's stability is defined in its own mathematical state space.

## Competing frameworks / prior art

The paper uses established cooperative dynamical systems and comparison
theory (H. L. Smith, Monotone Dynamical Systems, 1995), plus local linear
stability analysis. Comparative novelty of these specific equations is unassessed.

## Objections / conditions of correction

An admissible exact counterexample to a global convergence assertion or a
nonnegative stability eigenvalue under the stated strict hypotheses would
require examination. A transient state observed at a finite time is not
itself an asymptotic counterexample. The paper does not prove convergence
of every subcritical trajectory for general constants; it must not be
extrapolated to that assertion.

## Outstanding work

Build and audit the cited declarations. Map each case of local stability,
including α ≤ γ, and the moving-force bound to exact formal hypotheses.
Separate and audit the further results on persistent Eclipse, critical-force
equality, and general subcritical behavior.

## Revision history

2026-12-19 — Initial paper-based record; maintainer decision pending.
