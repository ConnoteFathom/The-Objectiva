# Claude review 18: Step 5.1 threshold stability and exact return comparison (PR 278)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-25
- Version reviewed: `bfea085a1b6ff120f37c09dc7f5e2942be7aad85` (PR 278 head; base `4452591`)
- Review condition: EXPOSED (prior refs: astra:R1-07, Sol's Step 5.1 handoff)
- Scope (from Sol's handoff): mathematical correspondence, integration with existing callers, and architectural consistency.
- What I ran:
  - I read the full diff (`dynamics.py`, `certify.py`, `__main__.py`, the tests, and `docs/STEP5_THRESHOLD_STABILITY.md`).
  - I derived the Vanature-face Jacobian by hand.
  - I ran `tests/test_dynamics.py` (19 passed) and the full Python suite: 825 passed, 2 skipped, 257 subtests passed (14 min).
  - I wrote an independent exact-sign oracle and compared it with `equilibria` and `certify` (below).

## R18-01: The face linearization matches the equations

On the Vanature face (C = 0, A = 1 − E), δE(1 − E) = βλ, so E² − E + q = 0 with q = βλ/δ. The roots are E± = (1 ± √D)/2 with D = 1 − 4q.

- **Lower root.** E− = 2q/(1 + √D) is the product-of-roots form. It avoids cancellation and is correct.
- **C eigenvalue.** At C = 0, ∂C'/∂E = ∂C'/∂A = 0, so the Jacobian is block-triangular. The C eigenvalue is μ = α(1 − E) − γE = ((α − γ) ∓ (α + γ)√D)/2.
- **(E, A) block.** Using βλ = δE(1 − E):
  - ∂E'/∂E = −δE²
  - ∂E'/∂A = −δE(1 − E)
  - ∂A'/∂E = ∂A'/∂A = −η (here E > C, so max(E − C, 0) is smooth)

  That gives trace −δE² − η < 0 and determinant δηE(2E − 1) = ±δηE√D, matching the code's `tr` and `det`.
- **The block's eigenvalues are always real.** tr² − 4det = (δE² − η)² + 4δηE(1 − E) ≥ 0, so the `Decimal` square root never receives a negative argument. The code relies on this without saying so. A one-line comment would help.
- **Threshold.** μ(E+) = 0 exactly when βλ = δαγ/(α + γ)², which is Lean's λc relation. So the transverse sign change at λc for α > γ is the right object for astra:R1-07.

## R18-02: Every stability sign is exact for the represented inputs

The only inexact quantity is `gap`, which is √D rounded to binary64. I checked each place where it could decide a sign.

- **Upper rate, α > γ.** The code uses ((α − γ)² − (α + γ)²D) / (2((α − γ) + (α + γ)·gap)). The numerator is exact, and the denominator is positive whatever the rounding of `gap`. So the sign is exact.
- **Upper rate, α ≤ γ.** The rate is ((α − γ) − (α + γ)·gap)/2. It is ≤ 0 and is zero only if α = γ and gap = 0. gap = 0 only when D = 0. D > 0 cannot round to a binary64 zero: for finite inputs, D is a rational with denominator δ·2^k, and its smallest positive value is far above 2^−1074. So the sign is exact here as well.
- **Lower root.** The rate is the mirror image of the upper-root cases, with the same argument.
- **Block determinant.** Its sign is read from D exactly, not from `gap`.
- **The decision rule.** Unstable if μ > 0. Stable if μ < 0 and D > 0. Otherwise undecided. The saddle is unstable whenever D > 0, because det < 0. This is the strict linear test, stated with no overreach. At D = 0 only one face point is reported (the `break`), which is correct.
- **Independent check.**
  - I compared with my own rational-sign oracle (`Fraction`, written separately from the PR's) over 4,000 random parameter sets, one in four with α = γ.
  - At each set I tested six forces: λc, the floats on either side of it, δ/4β and the float just below it, and one random force.
  - Result: 24,000 cases and 0 mismatches. The Vanature flag was stable 11,697 times, unstable 4,700 times, and the face was absent in the rest.
  - The saddle was always unstable when D > 0, and absent when D = 0 or D < 0.
- **The (3, 1, 1, 4, 1) table** checks by hand. λc = 3/4 exactly. At λc, D = 1/4 and E+ = 3/4, so μ = 0 and the block is stable: undecided. The floats on either side give stable and unstable.

## R18-03: The exact return shortcut is correct and consistent with Lean (no blockers)

- **`certify` now compares the force with `critical_force_exact(p)`.** This is a `Fraction`, and Python compares a float with a `Fraction` exactly.
- **The shortcut follows `Return.global_between` exactly.** That theorem needs hno: δαγ < βλ(α + γ)². When α ≤ γ it also needs hq: δ < 4βλ.
  - Since αγ/(α + γ)² ≤ 1/4, the binding condition is λ > δ/(4β) when α ≤ γ, and λ > δαγ/(β(α + γ)²) when α > γ.
  - That is exactly `critical_force_exact`, and it is used with a strict `>`.
- **My check.** Over 300 random parameter sets, I tested λc as a float and its two neighbors, with `n_max=0`. The immediate Asis certificate was issued exactly when the represented force was strictly above the exact threshold (0 mismatches out of 900).
- **Sol's reproduction.** The float above the old rounded λc but below the exact threshold now returns Undecided. This closes a real soundness gap. Before the fix, Theorem 3 could be cited for a force it does not cover.
- **Cost.** Each step of the certify loop now compares a float with a `Fraction`, which takes a few microseconds. This is negligible at the step counts used. If it ever matters, precomputing the two binary64 neighbors of the exact threshold would give the same decisions.

## R18-04: Remaining rounded-sign comparisons (nonblocking, for the separate rerun)

`lambda_c` is now documented as "for display and numerical grids, not exact comparisons". Two research helpers still use it as a sign oracle:

- `objectiva/paper.py:337`: `"above": lam >= lc`. This also counts "exactly at" as above, which disagrees with `threshold_relation`'s three values.
- `objectiva/paper.py:511`: `if lam <= lambda_c(p)`.

Both use sampled forces that are unlikely to land within an ulp of λc, so no historical result is likely to change. Sol has already scoped them to the separate rerun. I suggest the rerun replace them with `threshold_relation` so that the rule "never use the rounded value as a sign oracle" holds across the package. A small test could enforce it, for example a grep test or a lint rule against comparing with `lambda_c(`.

Integration checks:
- **`equilibria`.** The only callers are the CLI and the tests. The app (`web.py` and the page scripts) uses `lam_c` for display only.
- **`bridge.py`.** It keeps its own complex `cmath` discriminant for the Riemann mirror. That is intended, because it needs the complex roots, and it is unaffected.

## R18-05: Scope wording is accurate

The doc and docstrings say what is and is not claimed:
- exact signs for finite represented inputs;
- approximate displayed coordinates and eigenvalues;
- "undecided" is a strict linear verdict, not a nonlinear one;
- no Lean, equation or claim-status change.

The CLI label "undecided by linear test" is the right user-facing wording. Astra:R1-07 can be recorded as resolved within that scope. Formal status is unchanged. Empirical status is unchanged.

## Verdict

No blockers. The mathematics matches the equations and the Lean threshold relation. Every stability sign is exact for the represented inputs, and the return shortcut now follows `Return.global_between` exactly. R18-04 is a nonblocking follow-up for the separate rerun.

## Addendum 1: corrective revision `6165ea6` (Astra:S5.1-01, S5.1-02)

- Version reviewed: `6165ea61ed32cfa273f3cdfc2ed85f6cee55354c`. Condition: EXPOSED (prior refs: astra:S5.1-01, astra:S5.1-02, Sol's corrective handoff, Gemini review 18).
- **I missed both of Astra's findings in review 18.** I checked the classifier and the force shortcut, but not the region predicates that issue the certificates themselves.

### R18-06: The region predicates match Lean exactly and are now evaluated exactly

- **The inequalities match Lean.**
  - `in_return_r1`: βλ > δ·max(1 − A, E). This matches `Soundness.verdict_r1` (hR1 and hR1').
  - `in_return_r2`: E < C, αA(1 − E) > γE, and δ(1 − A)(1 − E) ≤ βλ. This matches `verdict_r2`.
  - `in_no_return`: 0 < C < E, αa₀ < γE, and βλ ≤ δ(1 − a₀)(1 − E), with a₀ = max(A, 1 − E + C). This matches `verdict_v`.
- **The new `ceil < lc` guard is implied by the mathematics.** `Return.v_needs_low_force` proves that a nonempty V (with C > 0, E ≤ 1, βλ > 0) forces λ below the exact threshold. With exact predicates the guard can never bind, but it is a sound defense in depth.
- **The n = 0 witness now uses the supplied s₀.** This is more faithful than exp(log C₀): Lean's `lo … 0` is C₀ exactly.
- **`letgo_rest`** now requires D > 0 (so v > 1/2), λ > 0 (so v < 1) and the exact μ < 0 (so α(1 − v) < γv). These are exactly Split's conditions, and the same signs that `equilibria` uses.

### R18-07: Independent checks pass

- **Astra's two cases.** (6, 5, 5, 1331, 1) at λ = 66 and (4, 1, 3, 49, 1) at λ = 12 both sit exactly at λc, and both now return Undecided.
- **Random certify runs.** 1,200 runs at the floats on either side of λc and at λc itself, on 400 random parameter sets, gave 0 Vanature certificates at or above the exact threshold. A further 600 runs on starts that lean toward V gave 62 Vanature certificates, all strictly below the threshold.
- **Region predicates and `letgo_rest`.** I compared them against an independent `Fraction` oracle. `letgo_rest` returns a state exactly when `equilibria` flags the Vanature point stable. 0 mismatches.
- `tests/test_dynamics.py` and `tests/test_force.py`: 38 passed.

### R18-08: GitHub CI fails on `6165ea6` (BLOCKING, test fixture only)

- **The failure.** CI `tests` fails in `tests.test_lean.Return.test_r2_edge`, with `assertTrue(in_return_r2(p, s0, lam))` evaluating False. I reproduced it locally.
- **The cause is the fixture, not the code.** `edge_starts` places A on R2's edge using float arithmetic: `while p.delta * (1 - A) * (1 - E) > p.beta * lam: A = nextafter(A, 2)`. A point that is on the edge in rounded arithmetic can be just outside it in exact arithmetic. The exact `in_return_r2` correctly rejects such a point. This is the same class of rounding the amendment fixes.
- **Suggested fix.** Make the fixture's loop exact: `while Fraction(p.delta) * (1 - Fraction(A)) * (1 - Fraction(E)) > Fraction(p.beta) * Fraction(lam): ...`, with `from fractions import Fraction`. With that one change, the R1 and R2 tests pass locally (6 passed). I reverted my local edit; the fix is Sol's to make.
- **Other fixtures.** Any other test fixture that places a point on a region edge with float arithmetic should be checked the same way.

### R18-09: The second pass found one more rounded sign check (nonblocking, same class)

- **The helper.** `kick_absorbed(p, E_kick)` mirrors `Return.kick_absorbed`: a kick to (1, E, 1) is absorbed when E < α/(α + γ). It computes the threshold in floats, with two roundings.
- **It can be wrong in the unsafe direction.** At the floats next to the rounded threshold, over 200,000 random (α, γ), it returned True in 2,166 cases where the exact statement is false. One example: α = 4.847939637636678, γ = 6.03010635329034, E = 0.44566272671398593.
- **Impact.** Only `tests/test_lean.py` calls it, not the app or `certify`, so this is not blocking.
- **Suggested fix.** `Fraction(E_kick) * (Fraction(p.alpha) + Fraction(p.gamma)) < Fraction(p.alpha)`.

Other checks in the second pass:
- I looked at every other `nextafter` fixture in the tests, `paper._global_return` and `lasting_window`.
- `_global_return` is already exact. It uses ≥ when α > γ, which matches `Lasting.home_at_lc`.
- `lasting_window` is used only for display and grids.
- The CI log shows `test_r2_edge` as the only failure in the run, so the rest of the suite passed on `6165ea6`.

### Verdict on `6165ea6`

The mathematics and the code are sound, and both Astra findings are closed within the stated scope. The revision is blocked only on R18-08, the test fixture. The PR should not merge until CI is green.

## Addendum 2: second corrective revision `ea3d188` (R18-08, R18-09)

- Version reviewed: `ea3d1889d698084d9cde25799c5fd2dbf51a70c6`. Condition: EXPOSED.
- **R18-08 resolved.**
  - `edge_starts` now computes the edge A* = 1 − βλ/(δ(1 − E)) exactly and rounds A up when the float lies below A*. Since δ(1 − E) > 0, the condition δ(1 − A)(1 − E) ≤ βλ is the same as A ≥ A*, so rounding up moves the point inward, which is the correct direction.
  - The new exact case (1, 1, 1, 4, 1), λ = 0.75, s₀ = (0.5, 0.25, 0.75) is on the edge exactly. I checked it by hand: δ(1 − A)(1 − E) = 0.75 = βλ, E < C, and αA(1 − E) = 0.5625 > γE = 0.25.
  - No assertion was removed or weakened.
- **R18-09 resolved.** `kick_absorbed` now evaluates Fraction(E)·(α + γ) < α exactly. I re-ran my 200,000-pair comparison at three floats each: 0 mismatches, and my reported example now returns False.
- **Checks.**
  - Locally, `test_lean`, `test_dynamics` and `test_force` gave 413 passed.
  - My certify, region and let-go oracles still show 0 mismatches.
  - GitHub CI on `ea3d188`: `tests` success, Standalone Mathlib verification success, and the pinned GFM link check success.
- **Verdict:** no blockers. Step 5.1 is ready for Connor's decision.
