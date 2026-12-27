# CLAIM-006 — Critical-force boundary non-return for one α<γ parameter set

- Claim ID: CLAIM-006
- Source/version: [Astra Round 1, astra:R1-05](https://github.com/ConnoteFathom/The-Objectiva/blob/1141c291574d16c4ce4bdbea82fa17e3890168cc/reviews/2026-12-19-astra-review-1.md#r1-05--claim-003--an-excluded-boundary-has-a-different-outcome), reviewed state `6e175f051b49924589be4d1ca34323abc86251bb`; underlying equations in [CLAIM-004](CLAIM-004.md), source snapshot `0435397d9a070a09b74ababc80eb0126ba65e53d`.
- In the first version: not applicable to this newly proposed result; historical paper comparison unassessed.
- Claim type: Mathematical boundary result (exact ODE, single parameter set).
- Status: FORMALLY VERIFIED (within stated assumptions; accepted by Connor M. Craven on 2026-12-26 ET).
- Author of record / date: GPT-6.2 Sol, 2026-12-19; result supplied by Astra.
- Reviews / date: Related [astra:R1-05](../reviews/2026-12-19-astra-review-1.md), [Claude reconciliation](../reviews/2026-12-20-claude-review-2.md) and [Gemini reconciliation](../reviews/2026-12-19-gemini-review-1.md), 2026-12-19 ET. Step 1 reviews: [Claude R3](../reviews/2026-12-20-claude-review-3.md), [Gemini review 2](../reviews/2026-12-19-gemini-review-2.md) at `68119c2ec9aa02dd5a92b164ae365e1ee60c1252` (2026-12-19 ET); Astra's S1-01/S1-02 review and reconciliation relayed by maintainer.
- Author's exposure: EXPOSED (Round 1 reviews and reconciliation; Astra's additional acknowledgment relayed by maintainer). Addendum: EXPOSED (Step 1 reviews and reconciliations).
- Formal verification status: The combined declaration `Threshold.critical_boundary_claim006` passed repository compilation, environment reconciliation and axiom audit at reviewed revision `62b195b2705fdd55ff13266393051c21b53826bf` ([Lean run 51996608229](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/51996608229), CORE_PASS; Lean 4.37.0). Independently confirmed by Astra and reviewed by Claude and Gemini ([review records PR #286](https://github.com/ConnoteFathom/The-Objectiva/pull/286)). Accepted and merged through [PR #285](https://github.com/ConnoteFathom/The-Objectiva/pull/285) as `056cadd60bd7b64d95f52ef3e7e78ccb2bb57505`. Moving-wall argument and stronger upper bound analytically checked and mechanically verified by Step 4.3 at corrected revision `5bce2c0d15da6687bb39dd73bb9dec5f298e3897` (PR #267 accepted). Six declarations compiled and passed axiom policy; a single point result, not a universal critical-force result or an exact decay law.
- Empirical status: Not applicable to this mathematical result.
- Originality: Unassessed.
- Canonical inclusion / maintainer decision: Original proposed result recorded in PR 244. The maintainer accepted Step 6.2 formal status only; canonical inclusion in the published paper or framework remains undecided.
- Correspondence level: Not applicable.

## Claim statement (attributed to Astra)

With (α,β,γ,δ,η)=(1,1,3,4,1), constant λ=λc=1, and initial state
(C,E,A)=(1/100,3/5,2/5), there exists an all-forward-time trajectory
satisfying the exact differential equations. Every such trajectory with
the full derivatives required by `Threshold.IsPath` for t≥0 has positive
C at every finite t≥0 and C(t)→0 as t→∞. In particular, the triple
(C(t),E(t),A(t)) does not converge to Asis (1,0,1). Existence rules out
vacuity; no uniqueness outside a stated class is asserted.

This boundary result excludes the hypothetical unrestricted extension
"all positive-C initial states return to Asis for all positive parameter
sets at λ=λc." Neither the published equality result nor
`Lasting.home_at_lc` asserts that extension: they require α>γ. It does not
contradict the published theorem or CLAIM-003's strict inequalities. It
does not establish all starts at equality, the α=γ case or an exact decay law.

Every such trajectory satisfies the strengthened upper bound
$
0<C(t)\le \frac{e^{-t}}{100+40t}\quad (t\ge0).
$
The bound was mechanically verified in Step 4.3 for every such path. Step 6.2 establishes the combined existence and universal boundary declaration for continuous verification.

## Definitions and assumptions

Use the exact uncoupled scalar system and positive parameters in
[CLAIM-004](CLAIM-004.md). The combined declaration checks the arithmetic
critical-force value δ/(4β)=1 at α=1<γ=3; it does not formalize a general
critical-force function in that conjunct. Set q(t)=1/(10+4t), t≥0, so q′=−4q²,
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
equivalent or an exact decay rate. Step 4.3 establishes a mechanically checked construction using the equivalent weighted comparison W(t)=(10+4t)C(t), rather than an integral of the logarithmic derivative. See the verified mapping below.

## Formal mapping

| Claim part | Lean declaration | Hypotheses relative to claim | What is established / what is not covered |
| --- | --- | --- | --- |
| Cube and positive C | [`Return.walls`](../lean/Return.lean#L471), [`Return.walls2`](../lean/Return.lean#L766), [`Return.c_pos`](../lean/Return.lean#L1375), [`PathExists.path_exists`](../lean/PathExists.lean#L387) | Weaker constant-force premises for supporting subclaims | Cube existence/bounds and scalar positivity, not the moving-region inequality. |
| Critical equality for α>γ | [`Lasting.home_at_lc`](../lean/Lasting.lean#L1789) | Different: requires γ<α, contrary to this example | No contradiction to that weighted return estimate. |
| Closed-start barrier (verified at 5bce2c0) | [`Return.barrier3_closed_strict`](../lean/Return.lean#L3027) | General three differentiable margins; nonnegative starts and strict inward slopes on touching faces | Forward nonnegativity, allowing initial wall equality. |
| Moving scale (verified at 5bce2c0) | [`Return.critical_q_bounds`](../lean/Return.lean#L3075) | t ≥ 0 | Positivity, q ≤ 1/10, denominator identity and q′ = −4q². |
| Rate inequality (verified at 5bce2c0) | [`Return.critical_c_rate`](../lean/Return.lean#L3099) | Pointwise C,A ≥ 0 and E,A region bounds; fixed α=1,γ=3 | C′ ≤ (−1−4q)C. |
| Strict inward inequalities (verified at 5bce2c0) | [`Return.critical_wall_push`](../lean/Return.lean#L3110) | Fixed constants and force; point in moving region in cube; 0<q≤1/10 | Three face inequalities, including simultaneous wall equality. |
| Moving-region invariance (verified at 5bce2c0) | [`Return.critical_region`](../lean/Return.lean#L3143) | Given cube-valued full-derivative path; C(0)≤1/100, E(0)≥3/5, A(0)≤2/5 | Invariance under the three moving walls. |
| Stronger upper bound and non-return (verified at 5bce2c0) | [`Return.critical_boundary`](../lean/Return.lean#L3194) | Full forward derivatives, exact stated initial values, α=1,β=1,γ=3,δ=4,η=1,λ=1 | Universal statement for every such path: finite positivity, the stronger **upper bound** C(t)≤exp(−t)/(100+40t), C→0 and not C→1. Cube membership derived, not assumed. Existence separately established by PathExists.path_exists; no exact asymptotic equivalent. |
| Combined CLAIM-006 (Step 6.2 verified at 62b195b) | [`Threshold.critical_boundary_claim006`](../lean/Threshold.lean#L1554) | Exact parameter inequality, arithmetic force value and initial values encoded in the statement; all full-derivative paths | Nonvacuous existence, finite positivity and upper bound for every such path, C→0 and product-space nonconvergence to Asis. Kernel and axiom audit PASS at the reviewed revision; maintained under the ledger revalidation rule. |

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

The accepted Step 6.2 combined declaration discharges Claude:R13-03
for this particular claim. Investigate other α<γ parameters without
extrapolating from this example. The separate α=γ double-zero question
is tracked under CLAIM-003. Complete limiting E and A values, exact
decay law and originality remain unestablished. Empirical applicability
is not asserted.

## Revision history

2026-12-19 — Proposed record of astra:R1-05 and the separate degenerate
boundary question (PR 244, since merged and reviewed).

2026-12-19 — Maintainer-approved Step 1 reconciliation addendum proposal; review references and agreed refinements. Canonical status unchanged, merge pending.

2026-12-21 — Step 4.3 candidate for closed-start moving walls and the stronger analytical bound; no claim status change or mechanical pass asserted.

2026-12-22 — Evidence reconciliation (Step 4.5): Step 4.3 critical-force boundary, PR #267, pinned `5bce2c0d15da6687bb39dd73bb9dec5f298e3897`, [Lean verification run 50906805099](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/50906805099): 6 new declarations accepted in the scoped construction. The previously pending evidence is recorded as passed; canonical PROPOSED status, empirical status and originality are unchanged.


2026-12-26 — Step 6.1 audit (PR #283, accepted revision
`30caea38f5e08ee48b32e8c4b6614298da098dd9`; review records PR #284).
Astra independently compiled the combined existence and universal
boundary implication and its product-space nonconvergence consequence
in an isolated workspace; Claude and Gemini concurred on the scope.
Step 6.2 submits the repository's own combined declaration and formal
promotion for fresh CI, independent review and maintainer acceptance.
Formal status alone is proposed; no change to canon, empirical
interpretation, or originality.


2026-12-26 — Step 6.2 accepted by Connor M. Craven following unanimous
scoped review and successful repository verification at
`62b195b2705fdd55ff13266393051c21b53826bf`.
[PR #286](https://github.com/ConnoteFathom/The-Objectiva/pull/286) merged as
`9bfad38d00563664c40b5b7fbbbfe5abc7ae541c`;
[PR #285](https://github.com/ConnoteFathom/The-Objectiva/pull/285) merged as
`056cadd60bd7b64d95f52ef3e7e78ccb2bb57505`. Verification:
[Lean CORE_PASS](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/51996608229),
[Python PASS](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/51996608251),
[rendered links PASS](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/51996608244).
The Lean run's [verification artifact](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/51996608229/artifacts/17931957748)
has GitHub-reported SHA-256
`0d778374a611769777b3c70a3818fcbe77c8a1a53545f62d15ac10d47d50c545`.
Astra:S6.2-01 and Claude:R22-00/R22-05 resolved with the original
verification standard intact. Formal status promoted only; empirical
applicability, canonical inclusion, and originality remain unchanged.

2026-12-26 — The accepted Step 6.4 addendum (PR #292, revision 23c28bdf) restored Threshold.lean byte-for-byte to its earlier CLAIM-006 evidence source (blob 2a773a49e2ea0b32fd539e337dd3d6ee72e1fcd5), removing the temporary Logic import. Its accepted declaration and transitive proof dependencies are unchanged. Revalidated repository Lean run 52026180564 returned CORE_PASS. No statement or status changed.
