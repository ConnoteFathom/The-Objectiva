# Step 4.5 — Declaration correspondence and expanded verification

Builder: Sol. Review condition: EXPOSED. Base:
`43b460ec4e22897c51a28826da3ced761c475083` (accepted Step 4.4c).

This revision implements the separately proposed expanded axiom audit and
mechanical annotation resolution (Claude:R4-01 item 2, R4-04), plus the two
reported hidden-link cases (Astra:S2-04). It records prior accepted proof
evidence in the ledger without changing any theorem, equation, test
interpretation, canonical claim status, or empirical status. The stronger
audit is a candidate until actual Lean CI and independent examination pass.

## Claim-level correspondence checkpoint

The following is a builder's statement-level review of the currently
mapped claims, not an automated entailment judgment or a new theorem.
References here are to the exact declarations in the ledger's formal
mapping. The reviewed inventory is unchanged.

| Claim | What the mapped statements cover | What remains |
| --- | --- | --- |
| CLAIM-001 | `Return.external_decay` quantifies over component functions on the half-line, with full derivatives from zero, continuous force there, nonnegative βλ, α,η>0, γ≥0 and a positive-C cube start. It gives finite-time positivity, E→0 implying all three Asis coordinate limits, and the contrapositive. | The fixed-density representative/support and explicit path-existence composition; λ→0 is not the premise. The positive-force boundary example is analytical, and a separate λ≡0 mechanical witness remains proposed. |
| CLAIM-002 | `Asis`, `Transition`, `Settle`, `Return` and `Threshold` establish equilibrium, spectral, weighted return and trap results under their own hypotheses. | Assemble relative local exponential stability for both branches and connect weighted estimates to all required coordinate limits. In particular a zero weight cannot be read as an E estimate, and a spectral fact alone is not nonlinear stability. The moving-force half-line extension/composition and Astra:R1-07 numerical sign issue remain separate. |
| CLAIM-003 | The strict-force threshold has algebraic, spectral and trajectory ingredients. At equality `Threshold.equal_critical_paired_paths` provides two families at fixed constants; `equal_critical_vanature` and `equal_critical_unstable` establish scoped non-return and instability. `equal_critical_asymptotics` assumes an IsPath at (8,1,8,4,1), λ=1 and shifted starts (s≥0), and concludes the two normalized first-order limits and existence of a strictly positive finite K for t^16 C. | Full two-branch strict theorem assembly with CLAIM-002. Equality results are outside the original strict inequalities; no general α=γ normal form or basin classification. No universal sixteenth-power law. |
| CLAIM-004 | `PathExists.path_exists_moving` constructs a cube-valued path from each cube start for continuous half-line force with nonnegative product and nonnegative listed parameters. `path_unique_on_moving` assumes both paths remain in the cube and have right derivatives on the finite window; `path_extends_moving` extends a finite cube path (T≥0). `Return.walls_t` bounds arbitrary paths satisfying its full-derivative and whole-line force assumptions; the force extension is used in `Return.external_decay` under that theorem's positive-C assumptions. | A standalone universal invariance/uniqueness statement with exactly the paper's quantifiers and endpoint conditions (Astra:S4.1-01), composition with moving-force soundness and verdicts (Claude:R11-02), and possible larger solution classes (R11-03). No measurable/discontinuous force claim. |
| CLAIM-005 | The threshold and asymptotic results are facts about the specified ODE, not the observed world. No declaration in this record verifies the empirical hypothesis. | Independent observables, measurement floor, competing baselines, preregistered fit and prediction tests, and the historical rerun. The negative empirical runs remain negative evidence; no empirical status upgrade. |
| CLAIM-006 | `Return.critical_boundary` quantifies over full forward paths with exact start (1/100,3/5,2/5) and fixed equations corresponding to (1,1,3,4,1), λ=1. It proves positivity, C≤exp(−t)/(100+40t), C→0 and not C→1; cube bounds are derived in the proof. | Existence is supplied separately by `PathExists.path_exists` (composition corollary R13-03). No exact asymptotic equivalent, universal critical-force classification or contradiction of the α>γ equality result. |

The ledger still deliberately labels claim coverage `NOT_AUTOMATED`.
This checkpoint preserves the outstanding mathematical correspondence
obligations rather than replacing them with a count of successful audits.

## Review and acceptance

- Astra: attempt omissions, wrong ownership, private theorem omission,
  illicit unused axioms, duplicate/invalid annotations, hidden links and
  false positives. Check actual module-wise output and clean-checkout CI.
- Claude: inspect the source-to-environment mapping, completeness checks,
  report compatibility, and exact hypotheses versus the claim statements.
- Gemini: inspect whether audit counts and numerical mirrors are presented
  as stronger proof coverage or empirical validation than warranted.
- Require fresh CORE_PASS, successful Python checks and independent review
  for the submitted revision, followed by the maintainer's merge decision.

The environment audit intentionally retains the original ledger queries
and compares their axiom lists to the environment results. It excludes
the separately documented RHLink workspace and does not replay Mathlib's
binary cache build. For current scope and commands see
[LEAN_VERIFICATION](LEAN_VERIFICATION.md).

Outstanding work is not implicitly authorized by this PR: near-threshold
numerical stability correction (Astra:R1-07), complete historical rerun,
direct-restoration redesign, rounding-margin investigation, reporting
refinements, exact mathematical composition and general classification,
linguistic reader claims and empirical work. No change to equations or
app behavior is proposed here.
