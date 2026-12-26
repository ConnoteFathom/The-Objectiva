# CLAIM-004 — Invariance of the unit cube

- Claim ID: CLAIM-004
- Source/version: [The Exonegalysis, untypeset December 2026 revised paper](https://github.com/ConnoteFathom/The-Objectiva/blob/0435397d9a070a09b74ababc80eb0126ba65e53d/docs/files/the-exonegalysis.pdf), Step 3, §I, Proposition 1, PDF p. 9; [papers DOI](https://doi.org/10.5281/zenodo.25364336).
- Paper identity: Git blob `327ead407623296f28d448b8ceac5f4084cfc884`; archive version DOI unverified (see [provenance](README.md#source-provenance-and-review-snapshots)).
- In the first version: unassessed; pre-Lean edition not compared.
- Claim type: Mathematical proposition (forward invariance).
- Status: FORMALLY VERIFIED (within stated assumptions; Step 6.3 accepted and merged on 2026-12-26 ET).
- Author of record / date: GPT-6.2 Sol, 2026-12-19.
- Reviews / date: [Claude ledger review](../reviews/2026-12-20-claude-review-2.md) (claude:R2-01–R2-06); [Gemini](../reviews/2026-12-19-gemini-review-1.md) (gemini:CLAIM-004, section heading); [Astra](../reviews/2026-12-19-astra-review-1.md) (astra:R1-01, astra:R1-08). All examined `6e175f051b49924589be4d1ca34323abc86251bb`; reconciliations at `1141c291574d16c4ce4bdbea82fa17e3890168cc`. (2026-12-19 ET). Step 1 reviews: [Claude R3](../reviews/2026-12-20-claude-review-3.md), [Gemini review 2](../reviews/2026-12-19-gemini-review-2.md) at `68119c2ec9aa02dd5a92b164ae365e1ee60c1252` (2026-12-19 ET); Astra's S1-01/S1-02 review and reconciliation relayed by maintainer.
- Author's exposure: EXPOSED (initial record: claude:R1-01–R1-05, as summarized by the maintainer, including suggested claim selection; this revision: Claude R2, Gemini and Astra Round 1 reviews and reconciliation). Addendum: EXPOSED (Step 1 reviews and reconciliations).
- Formal verification status: Step 4.1 moving-force existence, uniqueness in the cube-valued class and continuation passed Lean and axiom audits at `401faea2c7671f895fe18ab03cf38ed96b764e15`; PR #263 accepted. Universal cube invariance is separately covered by Return.walls_t under its hypotheses and the half-line extension in Return.external_decay (Step 4.2). Step 6.3 direct half-line invariance declaration `Return.walls_halfline` passed [Lean verification run 52014737446](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52014737446) at `264e968c75b9df326cde0ef7fa80ccfc971564e7` (CORE_PASS, 2,006 kernel constants, 1,097 standalone source theorems and 1,039 standalone @proves references, unchanged exception inventory). All three independent seats approved within their scope; the complete GitHub Python shards and gate and rendered-link CI passed. The interrupted duplicate local full-suite run had no final result; repository CI supplies the complete test evidence. Composition with moving-force verdicts remains separate.
- Empirical status: Not applicable to the purely mathematical proposition; measuring real inputs requires a separate claim.
- Originality: Unassessed.
- Canonical inclusion / maintainer decision: Published result; initial ledger merged in PR 240. Step 1 revision merged in PR 244. Step 1 addendum merged in PR 247. Step 6.3 review records PR #289 and promotion PR #288 merged on 2026-12-26 ET, accepted baseline `a4cba49fea7330236813ecae2c0054cc4e85ccea`. No broader canonical or empirical decision is inferred.
- Correspondence level: Not applicable to the mathematical claim.

## Claim statement (paraphrase)

Every trajectory of the stated scalar system starting in [0,1]³
remains in that cube for all future time when λ(t) is continuous
and nonnegative. Here an exact forward solution satisfies the three
component derivative equations within [0,∞) at every t≥0, so the initial
derivative is one-sided and the derivative at every interior time is
the ordinary derivative.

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
coupling terms are used. Invariance concerns exact solutions and assumes
only the initial cube bounds, not membership in the cube afterward. The
force need not be differentiable, globally bounded, monotone, or positive
away from zero. The declared half-line solution class does not assert a
result for merely measurable forcing or arbitrary nonsmooth paths.

## Evidence

- The paper uses inward/tangent boundary conditions and local Lipschitz
  continuity (Nagumo's theorem). On the lower and upper faces of C,
  the rates are 0 and −γE; on E, 0 and −βλ(t); on A,
  η[1−max(E−C,0)]≥0 and −η max(E−C,0)≤0 respectively.
- Python: [dynamics.py](../objectiva/dynamics.py) `rhs`, `simulate`;
  [test_dynamics.py](../tests/test_dynamics.py)
  `Threshold.test_invariance_of_cube`;
  [test_lean.py](../tests/test_lean.py) `Return.test_global_quarter_moving_force`,
  `PathExists.test_paths_exist`. The sampled trajectories check bounds
  within the tested numerical implementation.

## Formal mapping

| Claim part | Lean declaration | Hypotheses relative to claim | What is established / what is not covered |
| --- | --- | --- | --- |
| Constant-force path invariance | [`Return.walls`](../lean/Return.lean#L471), [`Return.walls2`](../lean/Return.lean#L766) | Different: constant-force path, separate component bounds | Combined obligations yield cube bounds on assumed paths. |
| Moving-force path invariance | [`Return.walls_t`](../lean/Return.lean#L1553) | Stronger whole-real-line continuity/nonnegative product, given differentiable paths | All six cube bounds. Half-line force extends by λ(max(t,0)); the path may be extended linearly to the left using its initial derivative. The Step 6.3 theorem below formalizes the left extension to satisfy the full derivative at zero. |
| Constant-force existence | [`PathExists.path_exists`](../lean/PathExists.lean#L387) | Stronger: constant force; weaker nonnegative parameters | Constructs an all-forward-time path in the cube. Does not construct arbitrary moving-force paths or state uniqueness. |
| Compact-window clamped-field bounds (Step 4.1 verified) | [`PathExists.moving_bounds`](../lean/PathExists.lean#L493) | Continuous force on the window; nonnegative product; nonnegative α, γ, δ, η | Uniform norm and state-Lipschitz bounds on each compact window; no global force bound. |
| Global clamped path (Step 4.1 verified) | [`PathExists.clamped_path_moving`](../lean/PathExists.lean#L525) | Continuous force on ℝ; nonnegative product on ℝ | All-forward-time clamped path, with compatible finite-window solutions. |
| Moving-force existence (Step 4.1 verified) | [`PathExists.path_exists_moving`](../lean/PathExists.lean#L605) | Continuous force on [0,∞), nonnegative product; nonnegative α, γ, δ, η; cube start | All-forward-time scalar path in the cube; force extended constantly to the left of zero. |
| Finite-window uniqueness (Step 4.1 verified) | [`PathExists.path_unique_on_moving`](../lean/PathExists.lean#L722) | Same force and start, both paths cube-valued and continuous on [0,T], right derivatives on [0,T) | Equality on the whole window; not a uniqueness claim for discontinuous inputs or an unspecified solution class. |
| Finite-window continuation (Step 4.1 verified) | [`PathExists.path_extends_moving`](../lean/PathExists.lean#L751) | A continuous cube-valued finite-window solution as above; T≥0 | All-forward-time extension agreeing with the original path. See [Step 4 construction](../docs/STEP4_MOVING_FORCE.md); compilation, five axiom audits and independent review passed. |
| Direct half-line invariance (Step 6.3 verified) | [`Return.walls_halfline`](../lean/Return.lean#L3270) | Half-line continuous force, nonnegative βλ, γ≥0 and η>0 (weaker sign assumptions than the claim); three derivative equations within the half-line, six initial cube bounds | Every such path remains in the cube at every t≥0. No assumed later cube membership or force continuation hypothesis. The proof glues linear left extensions of the coordinate representatives at zero and applies the existing walls theorem. Fresh repository CI and independent examination passed. |

## Round 1 findings and obligations

- astra:R1-08 reports testing rhs directly at 3,000 rational face samples (including intersections); Sol reproduced all 3,000 signs. Sample checks are not a continuum proof. The existing trajectory-output test cannot detect overshoot hidden by clipping in the integrator. Record numerical enforcement separately from exact invariance.
- astra:R1-06 exposes underflow at a restart. Cube membership alone is insufficient to preserve finite-time positivity or recovery. See CLAIM-001; a numerical fix is outside this documentation revision.

## Correspondence evidence

Not applicable. Normalized variables confined to the cube are a stipulated
mathematical domain, not evidence that a real person's identity has three
measurable bounded coordinates.

## Competing frameworks / prior art

Positive invariance via inward/tangent fields is standard ODE theory;
the paper invokes Nagumo's theorem. The equation choice and its
application are distinct questions of novelty and adequacy.

See [Gemini's CLAIM-004 discussion](../reviews/2026-12-19-gemini-review-1.md#claim-004--invariance-of-the-unit-cube) for Nagumo's theorem, Bony–Brezis criteria, Walter's comparison theorems and numerical positivity-preserving methods. Exact invariance is distinct from preservation by a discrete solver.
These are reviewer-supplied prior-art leads, not independently verified bibliographic comparisons or established novelty.

## Objections / conditions of correction

An exact solution satisfying the assumptions that leaves the cube would
refute this proposition. A numerical overshoot alone would instead call
for examination of method, step size and error. Negative or discontinuous
forces and extra coupling terms are outside the stated proposition.

## Outstanding work

Step 6.3 closes Astra:S4.1-01 within the stated half-line solution class and the exact quantifier/endpoint correspondence of the published invariance proposition. Preserve Claude:R11-02/03: composition with soundness/verdicts
and uniqueness beyond the cube class remain separate.
Preserve the cube-path uniqueness hypothesis and distinguish the continuous-force
case from piecewise-continuous or merely measurable forcing. Check numerical
handling of the boundary separately.

## Revision history

2026-12-19 — Initial paper-based record (PR 240, since merged).

2026-12-19 — Step 1 proposed documentation revision: provenance, review
references and exact-scope formal mapping; no change to the claim statement
or its status (PR 244, since merged).

2026-12-19 — Maintainer-approved Step 1 reconciliation addendum proposal; review references and agreed refinements. Canonical status unchanged, merge pending.

2026-12-20 — Step 4 candidate for continuous moving-force existence, finite-window cube uniqueness and continuation. No claim status change or mechanical pass asserted.

2026-12-22 — Evidence reconciliation (Step 4.5): Step 4.1 continuous moving-force, PR #263, pinned `401faea2c7671f895fe18ab03cf38ed96b764e15`, [Lean verification run 50706500530](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/50706500530): 5 new declarations accepted in the scoped construction. The previously pending evidence is recorded as passed; canonical PROPOSED status, empirical status and originality are unchanged.


2026-12-26 — Step 6.3 candidate: direct every-path half-line invariance
with a right derivative at zero, submitted for independent examination.
Scope is the published continuous-force scalar proposition (positive
parameters and initial cube membership); later cube membership is a
conclusion, not a hypothesis. Previously verified existence supplies
an admissible forward path but is not used to assume invariance of an
arbitrary path. Formal promotion subsequently accepted; no numerical, empirical,
originality or canonical-inclusion change asserted.

2026-12-26 — Step 6.3 final evidence reconciliation: review PR #289 and
mathematics PR #288 merged, fresh repository verification passed on
`264e968c75b9df326cde0ef7fa80ccfc971564e7`, all three independent
reviews approved. See [Claude review 23](../reviews/2026-12-26-claude-review-23.md)
and [Gemini review 23](../reviews/2026-12-26-gemini-review-23.md).
Astra independently compiled the existence/invariance composition and an
adversarial endpoint with a discontinuous negative-time representation;
the maintainer relayed this review. No change to the accepted theorem.
