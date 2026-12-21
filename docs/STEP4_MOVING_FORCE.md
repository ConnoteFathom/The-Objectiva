# Step 4 — CLAIM-004 moving-force construction

December 20, 2026. Maintainer-authorized construction; review condition EXPOSED.
Base: `4a9a0667a69bc9125fb908e2af3212c24a2ebaac` (accepted Step 3).

This is a **proof candidate**, not an attestation of a successful Lean build.
The new declarations in `lean/PathExists.lean` require the pinned toolchain
to compile and an independent review of the theorem statements and assumptions.
The existing constant-force proofs and earlier source anchors are unchanged.

## Scope

One uncoupled cell; the five constants of the paper are positive. The Lean
candidate permits the weaker conditions α, γ, δ, η ≥ 0 and βλ(t) ≥ 0.
The force λ is continuous on [0,∞). It need not be uniformly bounded on
the half-line, differentiable, monotone, eventually constant, or decaying.
Only the product βλ enters the equations. Piecewise-continuous forces with
jumps, merely measurable forces, and extra coupling terms are not included.
With jumps one would need a suitable different solution concept (for example,
an integral equation or an almost-everywhere derivative), not the same
classical derivative hypothesis at the jump.

The theorem `path_exists_moving` constructs an exact forward path in the
cube from every cube start. `path_unique_on_moving` compares two continuous
**cube-valued** paths on a compact window [0,T] satisfying the original
equations with right derivatives for 0 ≤ t < T and the same initial point.
It needs only continuity at T. `path_extends_moving` provides a global cube
path agreeing with such a finite path, for T ≥ 0. These statements do not
claim uniqueness for paths outside their stated solution class.

## Construction

1. On a compact time interval, continuity makes βλ(t) bounded above by
   some finite B. Use the existing clamped state norm and Lipschitz
   inequalities with L = α + γ + B + δ + η and
   K = 3α + 2γ + B + 3δ + 3η. B can depend on the window.
2. Mathlib's time-dependent `IsPicardLindelof` supplies a path on each
   interval [-1,n], starting at zero, using a radius L(n+1).
   Uniqueness on overlapping windows identifies the paths. Gluing by
   the existing ceiling construction gives one forward path.
3. For a force continuous only on the half-line, extend it by
   λ(max(t,0)). It agrees with the given force for every t ≥ 0, is
   continuous on ℝ, and admits a witness defined on a two-sided
   neighborhood of zero.
4. The six existing clamped-face inequalities, with βλ(t) ≥ 0 at
   each time, and the existing scalar floor argument establish that
   the clamped path remains inside the cube. Clamping then does
   nothing, so its derivatives satisfy the original equations.
5. For finite-window cube paths the original and clamped fields
   coincide. The same finite-window state Lipschitz bound and Mathlib's
   right-derivative uniqueness theorem give equality on [0,T].
   Restricting the new global path to that window and applying
   uniqueness gives the extension theorem.

Existing results remain separate: Return.walls_t is invariance of assumed
moving-force paths with its own hypotheses; Soundness.order_kept_on and
the moving-force enclosure and verdict lemmas concern paths already given.
This construction does not prove arbitrary-force convergence.

## Evidence and review

- Five new declaration anchors are proposed in CLAIM-004 and in the
  reviewed inventory. Compilation, kernel axiom queries, and review
  of the changed inventory must pass before acceptance.
- The new Python regression mirrors sample field inequalities, moving-force
  cube endpoints and restarted paths. They are not proofs of existence,
  uniqueness, invariance of exact paths, or solver error bounds.
- No canonical status, empirical interpretation, or governing equation
  is changed.

## Backlog preserved

Astra:R1-07 (near-threshold stability discrepancy) remains open; it was
previously scheduled before the mathematical obligations and is not
resolved by this construction. Also open: general external-decay
convergence, CLAIM-006 mechanical verification, α = γ degeneracy, exact
declaration/claim coverage, full historical numerical rerun, reporting
refinements, direct-C restoration redesign, the rounding-margin
investigation, and empirical validation. Claude:R1-04, R2-05, R5-02,
R7-03, R10-03 and R10-07 remain separate.
