# CLAIM-001 — Non-erasure and resolution under external decay

- Claim ID: CLAIM-001
- Source/version: [The Exonegalysis, original paper](https://github.com/ConnoteFathom/The-Objectiva/blob/0435397d9a070a09b74ababc80eb0126ba65e53d/docs/files/the-exonegalysis.pdf), Step 2, Theorem 2, PDF pp. 7–8; Steps 1 §4 and 3 §I; [papers DOI](https://doi.org/10.5281/zenodo.25364336).
- Claim type: Mathematical theorem (ODE and scalar-to-density interpretation).
- Status: PROPOSED (ledger entry).
- Author of record / date: GPT-6.2 Sol, 2026-12-19.
- Reviewer(s) / date: Coordinated review pending.
- Review condition: EXPOSED (prior refs: claude:R1-01–R1-05, as summarized by the maintainer, including suggested claim selection).
- Formal verification status: Independent verification unestablished; relevant proofs are reported checked in [lean/README.md](../lean/README.md).
- Empirical status: Human applicability unestablished; the claim is a mathematical implication about stipulated dynamics.
- Originality: Unassessed.
- Canonical inclusion / maintainer decision: Published result; ledger entry awaiting approval.
- Correspondence level: Not applicable to the mathematical claim.

## Claim statement (paraphrase)

In the scalar realization, if C(0) > 0:

- (a) At every finite time t ≥ 0, C(t) > 0. With the specified fixed density profile, the internal support stays Sφ, so finite-time Vanature does not occur.
- (b) If E(t) → 0, then (C(t), E(t), A(t)) → (1, 0, 1), called Asis. In the density realization the limiting external density is zero and the internal support remains Sφ, with the asserted verdict [Sφ].
- (c) Failure to converge to Asis implies E(t) does not tend to zero; in particular this is required if C(t) → 0.

## Definitions and assumptions

One uncoupled cell; positive α, β, γ, δ, η; initial state in [0,1]³;
continuous nonnegative external force λ(t); the three ODEs in
[CLAIM-004](CLAIM-004.md). For the set-level statement, the paper fixes
a measurable normalized profile φ on a probability-measured Ω, with
cₜ = C(t)φ, eₜ = E(t)φ and Sφ = {x : φ(x) > 0}.
Part (b) requires eventual external decay as a premise. It does not follow
for arbitrary force from Theorem 2 alone.

## Evidence

- Paper: C′ = Cg(t), with bounded g = αA(1−C)−γE, yields
  C(t) = C(0) exp(∫₀ᵗ g(s) ds). For (b), the A equation gives A → 1;
  w = 1/C−1 obeys w′ = −(αA−γE)w + γE. Its damping tends to α > 0
  and its input tends to zero. Part (c) follows from (b).
- Lean leads: [Return.lean](../lean/Return.lean) `c_pos` covers
  finite-time positivity for constant force; `stays_pos_upto` is a
  general positivity lemma. `resolve` supplies a convergence bound
  with stronger exponential decay and eventual box assumptions;
  `global_quarter_t` uses a sufficient force bound. These are relevant
  statements; the full general implication E → 0 and density-support
  conclusion still need exact proof mapping.
- Python: [dynamics.py](../objectiva/dynamics.py) `rhs`, `simulate`;
  [test_lean.py](../tests/test_lean.py) `Return.test_global_quarter`,
  `Return.test_global_quarter_moving_force`. These exercise selected paths,
  not every continuous force or limiting set.

## Correspondence evidence

Not applicable. The density support claim is internal to the mathematical
realization; application to a person's awareness would be a separate claim.

## Competing frameworks / prior art

Scalar multiplicative ODE positivity and linear stability with
asymptotically vanishing forcing are standard reasoning tools.
The contribution beyond these tools has not been assessed.

## Objections / conditions of correction

A finite-time zero from an admissible positive initial state in the exact
model, or an admissible path with E → 0 that fails to approach Asis,
would defeat the corresponding scalar assertion. A floating-point zero
alone is insufficient. The set statement concerns support of the limiting
density; finite-time supports of eₜ need not become empty before the limit.

## Outstanding work

Check the exact correspondence of the general time-dependent theorem and
density interpretation to Lean declarations, with a pinned build and axiom
audit. Any empirical interpretation needs separate operational definitions.

## Revision history

2026-12-19 — Initial paper-based record; maintainer decision pending.
