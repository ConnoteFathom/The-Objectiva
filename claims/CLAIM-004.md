# CLAIM-004 — Invariance of the unit cube

- Claim ID: CLAIM-004
- Source/version: [The Exonegalysis, original paper](https://github.com/ConnoteFathom/The-Objectiva/blob/0435397d9a070a09b74ababc80eb0126ba65e53d/docs/files/the-exonegalysis.pdf), Step 3, §I, Proposition 1, PDF p. 9; [papers DOI](https://doi.org/10.5281/zenodo.25364336).
- Claim type: Mathematical proposition (forward invariance).
- Status: PROPOSED (ledger entry).
- Author of record / date: GPT-6.2 Sol, 2026-12-19.
- Reviewer(s) / date: Coordinated review pending.
- Review condition: EXPOSED (prior refs: claude:R1-01–R1-05, as summarized by the maintainer, including suggested claim selection).
- Formal verification status: Independent verification unestablished; relevant proofs are reported checked in [lean/README.md](../lean/README.md).
- Empirical status: Not applicable to the purely mathematical proposition; measuring real inputs requires a separate claim.
- Originality: Unassessed.
- Canonical inclusion / maintainer decision: Published result; ledger entry awaiting approval.
- Correspondence level: Not applicable to the mathematical claim.

## Claim statement (paraphrase)

Every trajectory of the stated scalar system starting in [0,1]³
remains in that cube for all future time when λ(t) is continuous
and nonnegative.

## Definitions and assumptions

For one uncoupled cell, let Ψ(t)=(C(t),E(t),A(t)), with normalized
internal activation C, external activation E, and coherence A.
The paper stipulates

$$
\begin{aligned}
\dot C &= \alpha AC(1-C)-\gamma EC,\\
\dot E &= -\beta\lambda(t)E+\delta(1-A)(1-E)E,\\
\dot A &= \eta[1-\max(E-C,0)-A].
\end{aligned}
$$

All five coupling constants are positive, λ(t) is continuous and
nonnegative for t≥0, and Ψ(0)∈[0,1]³. No rival, rehearsal or other
coupling terms are used. Invariance concerns exact solutions.

## Evidence

- The paper uses inward/tangent boundary conditions and local Lipschitz
  continuity (Nagumo's theorem). On the lower and upper faces of C,
  the rates are 0 and −γE; on E, 0 and −βλ(t); on A,
  η[1−max(E−C,0)]≥0 and −η max(E−C,0)≤0 respectively.
- Lean leads: [Return.lean](../lean/Return.lean) `walls_t` states the
  cube bounds for a continuous nonnegative force along paths solving the
  ODE; `walls` and `walls2` cover constant-force bounds.
  [PathExists.lean](../lean/PathExists.lean) `path_exists` gives a
  global solution in the cube for constant force. Distinguish the
  existence theorem from invariance for paths already assumed to solve the ODE.
- Python: [dynamics.py](../objectiva/dynamics.py) `rhs`, `simulate`;
  [test_dynamics.py](../tests/test_dynamics.py)
  `Threshold.test_invariance_of_cube`;
  [test_lean.py](../tests/test_lean.py) `Return.test_global_quarter_moving_force`,
  `PathExists.test_paths_exist`. The sampled trajectories check bounds
  within the tested numerical implementation.

## Correspondence evidence

Not applicable. Normalized variables confined to the cube are a stipulated
mathematical domain, not evidence that a real person's identity has three
measurable bounded coordinates.

## Competing frameworks / prior art

Positive invariance via inward/tangent fields is standard ODE theory;
the paper invokes Nagumo's theorem. The equation choice and its
application are distinct questions of novelty and adequacy.

## Objections / conditions of correction

An exact solution satisfying the assumptions that leaves the cube would
refute this proposition. A numerical overshoot alone would instead call
for examination of method, step size and error. Negative or discontinuous
forces and extra coupling terms are outside the stated proposition.

## Outstanding work

Rebuild the formal results at the pinned version; audit the path-level
assumptions and the existence argument for general continuous force.
Check numerical handling of the boundary separately.

## Revision history

2026-12-19 — Initial paper-based record; maintainer decision pending.
