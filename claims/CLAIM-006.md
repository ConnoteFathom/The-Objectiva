# CLAIM-006 — Critical-force boundary non-return for one α<γ parameter set

- Claim ID: CLAIM-006
- Source/version: [Astra Round 1, astra:R1-05](https://github.com/ConnoteFathom/The-Objectiva/blob/1141c291574d16c4ce4bdbea82fa17e3890168cc/reviews/2026-12-19-astra-review-1.md#r1-05--claim-003--an-excluded-boundary-has-a-different-outcome), reviewed state `6e175f051b49924589be4d1ca34323abc86251bb`; underlying equations in [CLAIM-004](CLAIM-004.md), source snapshot `0435397d9a070a09b74ababc80eb0126ba65e53d`.
- In the first version: not applicable to this newly proposed result; historical paper comparison unassessed.
- Claim type: Proposed mathematical boundary result (exact ODE, single parameter set).
- Status: PROPOSED (ledger entry).
- Author of record / date: GPT-6.2 Sol, 2026-12-19; result supplied by Astra.
- Reviews / date: Related [astra:R1-05](../reviews/2026-12-19-astra-review-1.md), [Claude reconciliation](../reviews/2026-12-20-claude-review-2.md) and [Gemini reconciliation](../reviews/2026-12-19-gemini-review-1.md), 2026-12-19 ET. Step 1 reviews: [Claude R3](../reviews/2026-12-20-claude-review-3.md), [Gemini review 2](../reviews/2026-12-19-gemini-review-2.md) at `68119c2ec9aa02dd5a92b164ae365e1ee60c1252` (2026-12-19 ET); Astra's S1-01/S1-02 review and reconciliation relayed by maintainer.
- Author's exposure: EXPOSED (Round 1 reviews and reconciliation; Astra's additional acknowledgment relayed by maintainer). Addendum: EXPOSED (Step 1 reviews and reconciliations).
- Formal verification status: Moving-wall argument reported by Astra and independently checked analytically by Claude and Sol. Sharper estimate reported by Astra in S1-02 and independently checked algebraically by Sol. Exact result and bound not machine-checked in Lean.
- Empirical status: Not applicable to this mathematical result.
- Originality: Unassessed.
- Canonical inclusion / maintainer decision: Proposed result recorded in PR 244; not added to the published paper or canonical framework.
- Correspondence level: Not applicable.

## Claim statement (proposed result, attributed to Astra)

With (α,β,γ,δ,η)=(1,1,3,4,1), constant λ=λc=1, and initial state
(C,E,A)=(1/100,3/5,2/5), the exact solution has positive C at every finite
time but C(t)→0. In particular, it does not converge to Asis.

This boundary result excludes the hypothetical unrestricted extension
"all positive-C initial states return to Asis for all positive parameter
sets at λ=λc." Neither the published equality result nor
`Lasting.home_at_lc` asserts that extension: they require α>γ. It does not
contradict the published theorem or CLAIM-003's strict inequalities. It
does not establish all starts at equality, the α=γ case or an exact decay law.

A sharper analytical consequence is
$
0<C(t)\le \frac{e^{-t}}{100+40t}\quad (t\ge0).
$
The refinement is proposed for the ledger; mechanical verification remains outstanding.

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

The original polynomial upper bound O(t⁻²) is not an exact asymptotic law.
[Claude R3-02](../reviews/2026-12-20-claude-review-3.md#r3-02-claim-006-holds-and-its-region-gives-an-exponential-bound)
independently obtains C(t)≤C(0)e⁻ᵗ. Astra's refinement (astra:S1-02, relayed by
the maintainer) integrates the sharper inequality: by positive C and cube
and moving-region bounds,
$
\frac{C'}{C}=A(1-C)-3E\le (1/2-q)-3(1/2+q)=-1-4q,
$
$
\log\frac{C(t)}{C(0)}\le -t-\int_0^t\frac{4}{10+4s}\,ds
=-t-\log\frac{10+4t}{10}.
$
With C(0)=1/100 this gives C(t)≤e⁻ᵗ/(100+40t), stronger than both preceding
bounds without new assumptions. Sol independently checked the inequalities
and integration. This remains an upper bound, not an exact asymptotic
equivalent or an exact decay rate. The result is not machine-checked in Lean.

## Formal mapping

| Claim part | Lean declaration | Hypotheses relative to claim | What is established / what is not covered |
| --- | --- | --- | --- |
| Cube and positive C | [`Return.walls`](../lean/Return.lean#L471), [`Return.walls2`](../lean/Return.lean#L766), [`Return.c_pos`](../lean/Return.lean#L1375), [`PathExists.path_exists`](../lean/PathExists.lean#L387) | Weaker constant-force premises for supporting subclaims | Cube existence/bounds and scalar positivity, not the moving-region inequality. |
| Critical equality for α>γ | [`Lasting.home_at_lc`](../lean/Lasting.lean#L1789) | Different: requires γ<α, contrary to this example | No contradiction to that weighted return estimate. |
| Moving-wall boundary result and sharper upper bound | No exact declaration identified | No declaration | Formalize the region with q(t), first-exit argument, integral comparison and limit. |

## Correspondence evidence

Not applicable.

## Competing frameworks / prior art

Moving invariant regions and nonhyperbolic bifurcation analysis are standard
techniques. Gemini's tipping-point comparison is a direction for research;
the separate α=γ double-zero question is now tracked under CLAIM-003. Originality of the specific example is unassessed.

## Objections / conditions of correction

A sign error, admissible exact departure from the moving region, or failure
of the bound under the stated assumptions would challenge the proof. A
simulated C rounding to zero is not a proof of the limiting statement.

## Outstanding work

Formalize and review the moving-wall result and sharper estimate; investigate
other α<γ parameters without extrapolating from this example. The separate
α=γ double-zero question is tracked under CLAIM-003. No new Lean
files or numerical corrections are part of this ledger revision.

## Revision history

2026-12-19 — Proposed record of astra:R1-05 and the separate degenerate
boundary question (PR 244, since merged and reviewed).

2026-12-19 — Maintainer-approved Step 1 reconciliation addendum proposal; review references and agreed refinements. Canonical status unchanged, merge pending.
