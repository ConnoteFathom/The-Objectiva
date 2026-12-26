# Step 6.3 — CLAIM-004 direct half-line invariance

**Builder:** Sol. **Date:** 2026-12-26 ET. **Review condition:** EXPOSED.

**Accepted base:** `a73538d64d6ea4340e93fc2382af333f180c965f` after the
maintainer's acceptance of CLAIM-006 and documentary closure (PRs #285–287).
The maintainer authorized the next step. This is a status-changing proposal,
not acceptance on main. No change to the governing equations, solver,
published paper, canonical definitions or any other claim is proposed.

## Exact obligation

The published [CLAIM-004](../claims/CLAIM-004.md) (Proposition 1) is a universal
invariance proposition for the uncoupled scalar ODE: given positive constants,
a continuous nonnegative forward force and a cube-valued initial state,
each exact forward trajectory stays in the cube. The intended derivatives
are taken on the half-line [0,∞): a right derivative suffices at zero,
and at every positive time the ordinary derivative is required. The
new declaration `Return.walls_halfline` establishes precisely this
universal implication, in fact with only γ≥0, η>0 and βλ≥0 as sign
premises. In the paper's positive-parameter class the latter follows
from β>0 and λ≥0. The force need not be differentiable or bounded on
the infinite half-line.

The conclusion is all six inequalities, ordered C, E, A:

```
∀ t, 0 ≤ t →
  0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1
```

No later cube membership, existence of an all-real-time solution, or
nonnegative force outside its forward domain is a hypothesis.

## Proof construction and endpoint

For each coordinate f with its equation-derived slope d(t), define a
representative F(t) = f(0) + d(0)t for t<0 and F(t)=f(t) for t≥0.
The left branch is differentiable with slope d(0); at zero its value
equals f(0). The supplied right derivative gives the derivative of F
within the right half-line. Glue the two within-derivatives using
`HasDerivWithinAt.union` and rewrite the union as the whole real line.
At positive time, the forward half-line is a neighborhood, and F=f
locally. Consequently F has the full required derivative at every
forward time. No left extension is required to solve the ODE at
negative time.

Extend the force constantly to the left, l(t)=λ(max(t,0)). It is continuous
on the real line and has nonnegative βl everywhere, with l=λ at
nonnegative times. Apply `Return.walls_t` to the three representative
paths and extended force. Substitute back on the forward half-line.
The proof requires no new numerical integration or boundary approximation.

The universal proposition is not vacuous: the accepted
`PathExists.path_exists_moving` supplies a full-derivative forward
path from each admissible cube start, for the same force. Its component
derivatives imply the within-half-line derivatives and its vector-field
definitions are definitionally equal to those of Return. A separate
local Lean example composition was compiled to check this conversion
against the current source files. The claim itself asserts every-path
invariance, not a new existence or uniqueness theorem; the direct
declaration is the full universal claim without a supplied cube-path
hypothesis.

## Evidence and requested examination

- Local Lean 4.37.0: the complete amended Return module compiled with a
  locally available Mathlib cache. This is not a fresh pinned dependency
  checkout or full repository build.
- Repository environment query and reconciliation executed for Return:
  89 kernel constants; 12 expected environment-only theorems; no
  unclassified or missing theorem; `Return.walls_halfline` and its
  `@proves` reference PASS. Its transitive axioms are only propext,
  Classical.choice, and Quot.sound. Pinned exception inventory unchanged.
- Local existence correspondence example: current PathExists sources
  compiled; conversion to the Return half-line derivative class compiled.
  It adds no repository theorem.
- Focused Python checks and theorem coverage: 5/5 PASS. The new mirror
  checks rational face signs and sampled forward integration from all
  eight cube corners plus additional starts for zero, square-root and
  increasing forces. Because the integrator may clip displayed states,
  the sampled bounds are not proof of exact invariance or a solver error
  enclosure.
- Static ledger audit: LINKS_ONLY_PASS, 75 declaration links and 1,044
  annotation references. Full fresh repository Lean/axiom CI, Python CI,
  rendered links and independent reviews remain required.

**Astra:** challenge every-path quantification, the zero gluing argument,
force extension, nonvacuity and absence of new environment exceptions.
**Claude:** examine exact correspondence with the published proposition
and the solution class; distinguish half-line invariance from finite-window
continuation and uniqueness. **Gemini:** challenge promotion scope and
the distinction between exact model invariance, numerical clipping and
empirical measurability.

| Evidence lane | Candidate disposition |
| --- | --- |
| Formal | FORMALLY VERIFIED within the exact stated assumptions only upon fresh repository CORE_PASS, all checks, independent examination and maintainer acceptance. |
| Empirical | Not applicable to this mathematical proposition; real-world applicability remains unestablished. |
| Canonical inclusion | Already a published proposition; no change to the paper or canonical definitions. |
| Originality | Unassessed; positive invariance by comparison or boundary methods is standard ODE reasoning. |

Astra:S4.1-01 is targeted only for the stated forward solution class.
Soundness/verdict composition, uniqueness outside the cube, more general
right-derivative-only paths, discontinuous or measurable forces and
empirical interpretation are outside this promotion.
