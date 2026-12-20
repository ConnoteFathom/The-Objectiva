# CLAIM-006 — An excluded critical-force equality case

- Claim ID: CLAIM-006
- Source/version: [Astra Round 1, astra:R1-05](https://github.com/ConnoteFathom/The-Objectiva/blob/1141c291574d16c4ce4bdbea82fa17e3890168cc/reviews/2026-12-19-astra-review-1.md#r1-05--claim-003--an-excluded-boundary-has-a-different-outcome), reviewed state `6e175f051b49924589be4d1ca34323abc86251bb`; underlying equations in [CLAIM-004](CLAIM-004.md), source snapshot `0435397d9a070a09b74ababc80eb0126ba65e53d`.
- In the first version: not applicable to this newly proposed result; historical paper comparison unassessed.
- Claim type: Proposed mathematical counterexample (exact ODE, single parameter set).
- Status: PROPOSED (ledger entry).
- Author of record / date: GPT-6.2 Sol, 2026-12-19; result supplied by Astra.
- Reviews / date: Related [astra:R1-05](../reviews/2026-12-19-astra-review-1.md), [Claude reconciliation](../reviews/2026-12-20-claude-review-2.md) and [Gemini reconciliation](../reviews/2026-12-19-gemini-review-1.md), 2026-12-19 ET. No review of this new entry yet.
- Author's exposure: EXPOSED (Round 1 reviews and reconciliation; Astra's additional acknowledgment relayed by maintainer).
- Formal verification status: Mathematical moving-wall proof reported by Astra and inequalities checked by Sol in this revision; exact claim not independently machine-checked in Lean.
- Empirical status: Not applicable to this mathematical result.
- Originality: Unassessed.
- Canonical inclusion / maintainer decision: Proposed newly recorded result; not added to the published paper or canonical framework.
- Correspondence level: Not applicable.

## Claim statement (proposed result, attributed to Astra)

With (α,β,γ,δ,η)=(1,1,3,4,1), constant λ=λc=1, and initial state
(C,E,A)=(1/100,3/5,2/5), the exact solution has positive C at every finite
time but C(t)→0. In particular, it does not converge to Asis.

This refutes the unrestricted extension "all positive-C initial states
return to Asis for all positive parameter sets at λ=λc." It does not refute
the strict inequalities in CLAIM-003. It does not establish the behavior of
all starts at equality, a case for α=γ, or an exact decay exponent.

## Definitions and assumptions

Use the exact uncoupled scalar system and positive parameters in
[CLAIM-004](CLAIM-004.md). Set q(t)=1/(10+4t), t≥0, so q′=−4q²,
0<q≤1/10. Consider the moving region within the cube:

- C≤q²;
- E≥1/2+q;
- A≤1/2−q.

The specified initial point touches the three moving faces.

## Evidence

Astra's moving-wall argument, paraphrased and checked by Sol:
at the C wall, C′≤−q²<−8q³=(q²)′. At the E wall,
E′≥−4(1/2+q)q²>−4q²=q′. At the A wall, E−C remains positive;
A′≤C≤q²<4q²=−q′. Each comparison is strict since
0<q≤1/10. All three faces point into the moving region; forward
invariance of the cube and the first-exit argument give
0<C(t)≤q(t)² for finite t. Thus C tends to zero.

This is an **upper bound** O(t⁻²), not C(t)∼t⁻² or an exact algebraic
decay law. The bound is also compatible with faster decay. No rate claim
is supported by this argument beyond the upper bound.

## Formal mapping

| Claim part | Lean declaration | Hypotheses relative to claim | What is established / what is not covered |
| --- | --- | --- | --- |
| Cube and positive C | [`Return.walls`](../lean/Return.lean#L471), [`Return.walls2`](../lean/Return.lean#L766), [`Return.c_pos`](../lean/Return.lean#L1375), [`PathExists.path_exists`](../lean/PathExists.lean#L387) | Weaker constant-force premises for supporting subclaims | Cube existence/bounds and scalar positivity, not the moving-region inequality. |
| Critical equality for α>γ | [`Lasting.home_at_lc`](../lean/Lasting.lean#L1789) | Different: requires γ<α, contrary to this example | No contradiction to that weighted return estimate. |
| Moving-wall counterexample | No exact declaration identified | No declaration | Formalize the region with q(t), first-exit argument and limit. |
| α=γ degeneracy (separate open question) | [`Transition.letgo_charpoly`](../lean/Transition.lean#L331) | Different: algebra of upper Vanature rest | At E₂=1/2 and α=γ, the polynomial factors as −z²(z+δ/4+η); two zero eigenvalues counted with algebraic multiplicity. The nonlinear classification is unestablished. |

## Correspondence evidence

Not applicable.

## Competing frameworks / prior art

Moving invariant regions and nonhyperbolic bifurcation analysis are standard
techniques. Gemini's tipping-point comparison is a direction for research;
it does not establish that the full system has an ordinary saddle-node when
both eigenvalues vanish. Originality of the specific example is unassessed.

## Objections / conditions of correction

A sign error, admissible exact departure from the moving region, or failure
of the bound under the stated assumptions would challenge the proof. A
simulated C rounding to zero is not a proof of the limiting statement.

## Outstanding work

Formalize and review the counterexample; investigate equality for α=γ and
other α<γ parameters without extrapolating from this example. Examine the
double-zero boundary before assigning a full-system normal form. No new Lean
files or numerical corrections are part of this ledger revision.

## Revision history

2026-12-19 — Proposed record of astra:R1-05 and the separate degenerate
boundary question; awaiting maintainer and reviewer examination.
