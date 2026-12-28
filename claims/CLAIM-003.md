# CLAIM-003 — Critical force

- Claim ID: CLAIM-003
- Source/version: [The Exonegalysis, untypeset December 2026 revised paper](https://github.com/ConnoteFathom/The-Objectiva/blob/0435397d9a070a09b74ababc80eb0126ba65e53d/docs/files/the-exonegalysis.pdf), Step 3, Theorem 3 and upper Vanature-root analysis, PDF pp. 10–12; explicit formula also printed in §IV, Hypothesis 2, p. 18 (the empirical claim is CLAIM-005); [papers DOI](https://doi.org/10.5281/zenodo.25364336).
- Paper identity: Git blob `327ead407623296f28d448b8ceac5f4084cfc884`; archive version DOI unverified (see [provenance](README.md#source-provenance-and-review-snapshots)).
- In the first version: unassessed; pre-Lean edition not compared.
- Claim type: Mathematical threshold formula within the model.
- Status: FORMALLY VERIFIED (within the stated strict-force assumptions; accepted 2026-12-27 ET).
- Author of record / date: GPT-6.2 Sol, 2026-12-19.
- Reviews / date: [Claude ledger review](../reviews/2026-12-20-claude-review-2.md) (claude:R2-01–R2-06); [Gemini](../reviews/2026-12-19-gemini-review-1.md) (gemini:CLAIM-003, section heading); [Astra](../reviews/2026-12-19-astra-review-1.md) (astra:R1-03–R1-05, astra:R1-07). All examined `6e175f051b49924589be4d1ca34323abc86251bb`; reconciliations at `1141c291574d16c4ce4bdbea82fa17e3890168cc`. (2026-12-19 ET). Step 1 reviews: [Claude R3](../reviews/2026-12-20-claude-review-3.md), [Gemini review 2](../reviews/2026-12-19-gemini-review-2.md) at `68119c2ec9aa02dd5a92b164ae365e1ee60c1252` (2026-12-19 ET); Astra's S1-01/S1-02 review and reconciliation relayed by maintainer.
- Author's exposure: EXPOSED (initial record: claude:R1-01–R1-05, as summarized by the maintainer, including suggested claim selection; this revision: Claude R2, Gemini and Astra Round 1 reviews and reconciliation). Addendum: EXPOSED (Step 1 reviews and reconciliations).
- Formal verification status: The strict-force claim was accepted after [CORE_PASS run 52166579277](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52166579277), [Python CI run 52166579235](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52166579235) and [rendered-link run 52166579296](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52166579296) passed at `122cf286f05643cc8a096fcbfac76fe8c99a8e89`. [Claude review 29](../reviews/2026-12-27-claude-review-29.md), [Gemini review 29](../reviews/2026-12-27-gemini-review-29.md) and Astra's maintainer-relayed examination approved the mathematics. The full local suite result was not recovered after the environment reset; the maintainer accepted the confirmed repository-wide CI instead. Review records PR #301 and promotion PR #300 merged; accepted main `0ac7342453025e8e1e26f48fb74461713654e08a`. See [Step 6.6](../docs/STEP6_CLAIM003_THRESHOLD.md). Equality results remain separately scoped. [Step 6.6a](../docs/STEP6_CLAIM003_SHARPNESS.md) was accepted after [CORE_PASS run 52180403545](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52180403545), [Python CI 52180403532](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52180403532) and [rendered-link run 52180403527](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52180403527) passed at `0e98b1be887f5e2c84d388efc7671c9643871f91`. [Claude review 30](../reviews/2026-12-27-claude-review-30.md), [Gemini review 30](../reviews/2026-12-27-gemini-review-30.md) and Astra’s maintainer-relayed examination approved it. The local full-suite log was not retained after the environment reset; the maintainer accepted repository-wide CI. PR #303 then PR #302 merged, accepted main `2e252e89e14b016d22772ce87223566253123474`. [Step 6.6b](../docs/STEP6_CLAIM003_ENDPOINT.md) was accepted after [CORE_PASS 52189825940](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52189825940), [Python CI 52189825905](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52189825905) and [rendered-link run 52189825918](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52189825918) passed at `7375d5e61930942d8222a55b6b0082fc39e5888a`. [Claude review 31](../reviews/2026-12-27-claude-review-31.md), [Gemini review 31](../reviews/2026-12-27-gemini-review-31.md) and Astra’s maintainer-relayed examination approved it. The local full-suite result was not retained after an environment reset; acceptance relied on confirmed repository-wide CI. PR #305 then PR #304 merged, accepted main `2e78c4bb96f27ea4a9d4bd91fce24ab1932e6b30`. No change to the accepted status.
- Empirical status: Unestablished for people. This record covers the model-internal formula; a measurable threshold in real data is a separate hypothesis.
- Originality: Unassessed.
- Canonical inclusion / maintainer decision: Published result; initial ledger merged in PR 240. Step 1 revision merged in PR 244. Step 1 addendum merged in PR 247. Step 6.6 accepted and PR #300 merged after PR #301 (2026-12-27 ET).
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
- Python: [dynamics.py](../objectiva/dynamics.py) `lambda_c`,
  `vanature_roots`, `vanature_rate`; [test_dynamics.py](../tests/test_dynamics.py)
  `Threshold.test_lambda_c_branches`; [test_lean.py](../tests/test_lean.py)
  `Timescales.test_mu_threshold`, `Return.test_v_exists`,
  `Bridge.test_lambda_c_le_quarter`. Branch checks at (α,β,γ,δ,η)
  = (3,1,1,4,1) give 0.75 and (1,1,3,4,1) give 1.

## Formal mapping

| Claim part | Lean declaration | Hypotheses relative to claim | What is established / what is not covered |
| --- | --- | --- | --- |
| Exact threshold bounds | [`Claim003.critical_force_bounds`](../lean/Claim003.lean#L24) | Positive rates | Positive threshold, no greater than quarter force. |
| At the threshold: largest root | [`Claim003.critical_root`](../lean/Claim003.lean#L63) | Positive rates | Transverse-zero root for α>γ, collision at 1/2 for α≤γ; no stability claim at equality. |
| Strict upper-root characterization | [`Claim003.upper_root_iff_subcritical`](../lean/Claim003.lean#L94) | Positive rates and constant force | Distinct upper root with negative transverse coefficient exactly for λ<λc. |
| Combined strict claim (accepted) | [`Claim003.claim003_critical_force`](../lean/Claim003.lean#L116) | Positive constants; constant force; forward half-line solution class | Existence and every-path convergence above; Asis stable at any positive force and upper Vanature relatively exponentially stable below. |
| Separate equality supplement: α>γ | [`Claim003.critical_return_high`](../lean/Claim003.lean#L155) | Full-derivative forward paths, positive-C cube start | Existence and universal Asis convergence at equality for this regime. |
| Separate equality supplement: α<γ | [`Claim003.critical_lower_example`](../lean/Claim003.lean#L179) | Fixed CLAIM-006 parameters and initial state | Named threshold is 1; existence, finite positivity, C bound and non-return. |
| Separate equality supplement: α=γ | [`Claim003.critical_equal_pair`](../lean/Claim003.lean#L194) | Fixed (8,1,8,4,1); reflected starts indexed by s≥0 | Named threshold is 1; existence of two families with distinct full-vector limits. |
| Sharpness supplement: failure of universal return below threshold | [`Claim003Sharp.subcritical_counterexample`](../lean/Claim003Sharp.lean#L26) | Positive constants and 0<λ<λc; same half-line class | An actual positive-C cube start and non-returning trajectory, staying in the cube. |
| Sharpness supplement: two ray inclusions | [`Claim003Sharp.guaranteed_force_bounds`](../lean/Claim003Sharp.lean#L56) | Positive constants; same half-line class | Every strictly supercritical force is guaranteed; no strictly subcritical positive force is guaranteed. Equality remains separate. |
| Sharpness supplement: infimum of guaranteed-return forces (accepted) | [`Claim003Sharp.critical_force_sharp`](../lean/Claim003Sharp.lean#L77) | Positive constants; same half-line class | λc is greatest lower bound and infimum of the nonempty bounded-below set. No assertion that it is a minimum. |
| Endpoint supplement: α>γ (candidate) | [`Claim003Endpoint.high_closed`](../lean/Claim003Endpoint.lean#L88) | Positive rates; γ<α; same ForwardPath class as guaranteed_forces | Exact closed upper ray; λc is the least sufficient force. |
| Endpoint supplement: α<γ example (candidate) | [`Claim003Endpoint.low_open`](../lean/Claim003Endpoint.lean#L137) | Fixed CLAIM-006 (1,1,3,4,1) | Exact open upper ray (1,∞); threshold not attained. |
| Endpoint supplement: α=γ example (candidate) | [`Claim003Endpoint.equal_open`](../lean/Claim003Endpoint.lean#L154) | Fixed (8,1,8,4,1) | Exact open upper ray (1,∞); threshold not attained. |
| Upper-root existence and force bound | [`Regions.letgo_needs_quarter`](../lean/Regions.lean#L104), [`Regions.letgo_level_root`](../lean/Regions.lean#L109) | Weaker algebraic premises for these subclaims | Necessary quarter bound and explicit root equation. |
| α>γ branch and sign | [`LetGo.letgo_trap_iff`](../lean/LetGo.lean#L42), [`Timescales.mu_threshold`](../lean/Timescales.lean#L461), [`Transition.exchange_at_lc`](../lean/Transition.lean#L413) | Stronger: α>γ; upper root/rest conditions for sign | Strict transverse sign and zero crossing with nonzero derivative. Does not classify the full nonlinear bifurcation at α=γ. |
| α≤γ branch and sign | [`Regions.letgo_trap_small_alpha`](../lean/Regions.lean#L123), [`Transition.letgo_charpoly`](../lean/Transition.lean#L331) | Different auxiliary bounds and factorization | At strict subcritical force the upper root is >1/2; prove strict negativity using both factors. |
| Comparison of branches | [`Bridge.lambda_c_le_quarter`](../lean/Bridge.lean#L135) | Weaker algebraic subclaim | Formula bound, not a proof of global return. |
| Strictly above / below threshold | [`Return.global_between`](../lean/Return.lean#L2213), [`Return.v_exists`](../lean/Return.lean#L2622), [`Transition.bistable`](../lean/Transition.lean#L696) | Same strict branch conditions after algebra; related distinct conclusions | Weighted return estimate and a trap region/start construction; see CLAIM-002 for exact global and nonlinear stability mapping. |
| Critical-force equality for α>γ | [`Lasting.home_at_lc`](../lean/Lasting.lean#L1789) | Different: α>γ and equality, mutually exclusive with the strict-force inequalities | Equality result for that branch, outside this claim. Do not extrapolate to α≤γ. |
| α=γ degeneracy (separate open question) | [`Transition.letgo_charpoly`](../lean/Transition.lean#L331) | Different: algebra at the Vanature rest at equality | At E₂=1/2 the polynomial is −z²(z+δ/4+η); a double zero counted with algebraic multiplicity. Nonlinear classification remains open. |
| Equal-coupling critical spectrum (Step 4.4 verified at 65c32ff) | [`Threshold.equal_critical_charpoly`](../lean/Threshold.lean#L618) | Different: α=γ and βλ=δ/4 | Exact polynomial factor; δ,η>0 give algebraic multiplicity two at zero. |
| Non-return at equal coupling (Step 4.4 verified at 65c32ff) | [`Threshold.equal_critical_region`](../lean/Threshold.lean#L630), [`Threshold.equal_critical_nonreturn`](../lean/Threshold.lean#L685) | Fixed (8,1,8,4,1), λ=1 and specified shifted starts | Positive C at every finite time, C≤q(t+s)² and C→0. No assertion about E or A limits. |
| Return at equal coupling (Step 4.4 verified at 65c32ff) | [`Threshold.equal_decay_envelope`](../lean/Threshold.lean#L706), [`Threshold.equal_critical_return`](../lean/Threshold.lean#L764), [`Threshold.equal_critical_paired_paths`](../lean/Threshold.lean#L803) | Separate exponential-wall conditions; fixed parameters and reflected starts for the paired paths | E→0 implies Asis by the Step 4.2 theorem; existence of both families. No full basin or normal-form result. |
| Defective double zero (addendum verified at 7739bc4) | [`Threshold.equal_critical_kernel`](../lean/Threshold.lean#L827) | General equal coupling at βλ=δ/4, δ,η>0 | Explicit complex kernel is one line; geometric multiplicity one, algebraic multiplicity two from the accepted factorization. No general nonlinear classification. |
| Quartic non-return envelope (addendum verified at 7739bc4; Astra:S4.4-01) | [`Threshold.equal_critical_quartic`](../lean/Threshold.lean#L865) | Fixed non-return family from Step 4.4 | Positive C and C≤(10+4s)²/(10+4(t+s))⁴; upper bound only. |
| Full non-return limit (addendum verified at 7739bc4; Astra:S4.4-02) | [`Threshold.equal_critical_dissipation`](../lean/Threshold.lean#L925), [`Threshold.equal_critical_square_decay`](../lean/Threshold.lean#L966), [`Threshold.equal_critical_vanature`](../lean/Threshold.lean#L994) | Region conditions and a scalar square-decay lemma; fixed parameters and starts for the limit | Complete vector convergence to the critical Vanature rest; no assertion for arbitrary non-return starts. |
| Relative Lyapunov instability (addendum verified at 7739bc4) | [`Threshold.equal_critical_unstable`](../lean/Threshold.lean#L1061) | Fixed (8,1,8,4,1), force 1 | Every positive-radius maximum-norm neighborhood has a positive-C cube path escaping radius 1/2. No basin geometry or full normal form. |
| Critical asymptotics (Step 4.4c verified at de2b1ba; Astra:S4.4-03) | [`Threshold.asymptotic_deriv_average`](../lean/Threshold.lean#L1106), [`Threshold.asymptotic_envelope_limit`](../lean/Threshold.lean#L1165), [`Threshold.equal_critical_normalized_rates`](../lean/Threshold.lean#L1211), [`Threshold.equal_critical_asymptotics`](../lean/Threshold.lean#L1230) | Same fixed non-return family, s≥0; scalar helper lemmas are general | Proof of t(E−1/2)→1, t(1/2−A)→1 and t¹⁶C→K>0 via normalized rates and a shrinking logarithmic envelope. Kernel and axiom checks passed; no general normal form or empirical consequence. |

## Round 1 findings and obligations

- The proof uses r=βλ. Calibration units in which β≈27 and app units with β=1 are not interchangeable without rescaling λ (claude:R1-05; gemini:CLAIM-003). No universal numerical λc is inferred.
- The α=γ boundary has a double zero eigenvalue: at E₂=1/2 and βλ=δ/4, the factors of Transition.letgo_charpoly reduce to −z and z(z+δ/4+η). This algebraic observation (Astra reconciliation via the maintainer, 2026-12-19) does not determine the nonlinear normal form. Track separately under this record's Outstanding work; CLAIM-006 concerns α<γ only. A nearest-float false stability flag is recorded in CLAIM-002.
- Hypothesis 2's externally testable predictions now have their own record (CLAIM-005); the formula in this record is sourced to the mathematical analysis. The paper prints the explicit formula alongside Hypothesis 2, which remains a cross-reference, not empirical support.

## Correspondence evidence

Not applicable. The model's critical force and any empirical counterpart
need an explicit calibration and measurement mapping before comparison.

## Competing frameworks / prior art

The paper relates the change of stability to standard saddle-node and
transcritical bifurcations. Those familiar mechanisms alone establish
no originality of an identity model or evidence about real-world thresholds.

See [Gemini's Round 1 review](../reviews/2026-12-19-gemini-review-1.md), section CLAIM-003, for bifurcation texts (Strogatz, Kuznetsov) and critical-transition literature (Scheffer et al., van de Leemput et al.). The upper-root collision does not by itself classify the full nonlinear double-zero boundary.
These are reviewer-supplied prior-art leads, not independently verified bibliographic comparisons or established novelty.

## Objections / conditions of correction

An admissible equilibrium/stability transition inconsistent with the
formula, or a trajectory contradicting its strict-inequality conclusions,
would challenge the appropriate mathematical assertion. Numerical estimates
require accuracy near the boundary. Changing force units changes the number
λc; comparisons must preserve βλ.

## Outstanding work

The Step 6.6 promotion is accepted. The Step 6.6a sharpness supplement is accepted. Step 6.6b proposes exact endpoint membership for the restoration-dominant branch and the two established examples. General equality classification for α≤γ remains open. Keep the α<γ boundary example in CLAIM-006. Separately examine the
α=γ double-zero equilibrium: specialize the characteristic polynomial in
Lean and investigate the nonlinear normal form and equality behavior. No
classification follows from the double zero alone. The [Step 4.4 verified at 65c32ff](../docs/STEP4_EQUAL_CRITICAL.md)
specializes the polynomial and constructs two arbitrarily close families of
positive-C starts with different limiting C at a fixed equal-coupling critical force.
The six original boundary declarations outside the strict-inequality claim passed Lean,
axiom audits and independent review and were accepted. The accepted addendum
adds an explicit complex kernel, relative instability, quartic bound and full
non-return limit; six new declarations passed CORE_PASS at 7739bc4 and
independent review, and PR #271 merged. Step 4.4c investigates Astra:S4.4-03
with the verified [exact critical asymptotics](../docs/STEP4_CRITICAL_ASYMPTOTICS.md);
its four new declarations passed compilation, axiom audits and independent review (PR #273 accepted). General
parameter classification and full normal form remain open. Astra:R1-07 was resolved in accepted Step 5.1 (PR #278); exact force comparisons replace rounded decisions. Keep empirical
specification and data in CLAIM-005.

## Revision history

2026-12-19 — Initial paper-based record (PR 240, since merged).

2026-12-19 — Step 1 proposed documentation revision: provenance, review
references and exact-scope formal mapping; no change to the claim statement
or its status (PR 244, since merged).

2026-12-19 — Maintainer-approved Step 1 reconciliation addendum proposal; review references and agreed refinements. Canonical status unchanged, merge pending.

2026-12-21 — Step 4.4 proposed spectral specialization and nonlinear boundary families; no change to the published claim or canonical status.

2026-12-21 — Step 4.4 accepted at 65c32ff (PR #269); three independent approvals and CORE_PASS. Proposed addendum: Astra:S4.4-01/02, defective kernel and relative instability; six new proof candidates pending CI and independent review. No change to the published claim or canonical status.

2026-12-21 — Maintainer accepted PR #271 at 7739bc4 after PR #272; Lean CORE_PASS (50946984215), Python 793/793 (50946984198), all three reviewing seats approved and Astra independently compiled/audited six declarations. Accepted main d5a3d1bf259319bd023cff9d48d739778793eab2. Step 4.4c proposed (four new proof candidates); no canonical status change.

2026-12-22 — Evidence reconciliation (Step 4.5): Step 4.4c exact critical asymptotics, PR #273, pinned `de2b1bab701f3317bfecc450c90bfd2b6cd8b8b6`, [Lean verification run 50974313330](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/50974313330): 4 new declarations accepted in the scoped construction. The previously pending evidence is recorded as passed; canonical PROPOSED status, empirical status and originality are unchanged.

2026-12-27 — Step 6.6 proposed strict-scope formal promotion, using a named threshold in a new leaf module and the accepted CLAIM-002 theorem ingredients. Equality supplements are separately stated; no empirical, originality or paper-adoption decision is made.

2026-12-27 — Step 6.6 accepted after PRs #301 and #300; fifth formally verified claim. Step 6.6a proposes preservation of Astra:S6.6-01, the exact greatest-lower-bound characterization. No claim status or empirical interpretation changes.

2026-12-27 — Step 6.6a accepted following PRs #303 and #302. Step 6.6b proposes the three supplementary results Astra:S6.6a-01 with the exact half-line solution class. Claim status unchanged.

2026-12-27 — Step 6.6b accepted following PRs #305 and #304; endpoint supplements approved within scope. Threshold construction sequence concluded.
