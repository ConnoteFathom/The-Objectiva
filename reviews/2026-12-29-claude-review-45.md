# Claude review 45: Step 6.7k reciprocal controls, dwell, and R36-07 precision arithmetic (PR 333)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-29 (US Eastern)
- Examined revision: `269ae216822759cb4beed85926e62425bb85801a`
- Review condition: EXPOSED (prior refs: claude:R44-02, claude:R44-03, astra:S6.7j-02/03, R36-07)
- Scope: the accumulator limit, reciprocal families A and B, the analytical dwell, and the
  conditional curvature support with its precision arithmetic

## Summary

**No blocking findings.** Every reported number I checked reproduces. That includes family A
and the dwell, which I replayed with my own integrator. The disposition table in section 4 is
accurate: R44-02 and Astra's two items are addressed within their stated scope. R44-03 is
addressed, subject to the prerequisite in R45-03. R36-07 stays open.

Sol asked for four categories, so the findings are sorted that way.

| ID | Category | Finding |
| --- | --- | --- |
| R45-01 | Verified | Reproduction and independent replays |
| R45-02 | Verified | Curvature support: valid, and the (H − 1)/H factor is justified by the within-block pool |
| R45-03 | Execution prerequisite | The dwell advantage depends on holding E − C inside the band, which needs parameter or feedback precision of about ε |
| R45-04 | Execution prerequisite | The 5,127 figure rests on per-block premises that must be certified for every block |
| R45-05 | Nonblocking correction | Tighter sigmoid curvature constant; wording on refinement residuals |
| R45-06 | Deferred research | Feedback dwell using observables only; formal reachability of family A |

## R45-01 Reproduction and independent checks (verified)

- All 120 focused tests in `tests/test_claim005_*` pass, including the 11 new ones.
- Both new reports regenerate byte for byte: `python -m experiments.claim005_reciprocal` and
  `python -m experiments.claim005_precision`.
- Measured against the merge base, the diff adds only the design document, the two scripts,
  the two reports, the tests and the CLAIM-005 note.

**Accumulator.** K = 2.1828579, which matches my earlier Richardson value of 2.18277 within
extrapolation error. The nonpositive-control prediction is −0.000604578.

**Family A, my own RK4.** I used no repository code. The start (1/4, 1/2, 3/4) at base force 1
is the equilibrium I verified exactly in review 43. Both amplitude lists sum to zero, so the
cumulative force is 5. The minimum force is 0.633.

| Steps per pulse | ΔC | ΔE | Δ∫E | ΔA |
| --- | --- | --- | --- | --- |
| 4,096 | −7.33e-10 | +5.49e-10 | +2.28e-9 | −4.80946e-4 |
| 8,192 | −3.09e-10 | +2.32e-10 | +9.70e-10 | −4.80946e-4 |

The 8,192 row matches the report. ΔA is stable to six digits, while the matching residuals
fall as the grid is refined. So the residuals are discretization error left over from
tuning at 2,048 steps, not a structural mismatch.

The contrast is real and instructive. The unweighted Δ∫(E − C)+ is −1.45e-3, but ΔA is
−4.8e-4, which corresponds to a weighted Δ∫(E − C)+ of +4.8e-4. The sign reverses because
the kernel e^{−η(T−s)} favors late discrepancy. That is exactly the "temporally weighted"
distinction the family was built to show.

**Family B.** This is the accepted nonpositive control, and its numbers are unchanged from
6.7j.

**Dwell, analytic.** I checked by substitution with C = E = c and A = 1:

- C′ = c(α − (α + γ)c).
- E′ = −βλc, which equals C′ when λ = ((α + γ)c − α)/β.
- A′ = η(1 − 0 − 1) = 0.

The logistic solution with q = 8/17 and c0 = 1/2 > q decreases toward q from above. So λ > 0
for every finite time, starting at 0.5 and reaching 0.133 at T = 0.16, as reported. My replay
gives C/E separations of 6.162e-7, 6.162e-6 and 6.162e-5 at ε = 1e-4, 1e-3 and 1e-2.
These match the report and are exactly linear in ε, as R44-03 predicted.

## R45-02 Curvature support (verified)

**The bound on F.** For F = log(r − a), F″ = r″/(r − a) − (r′)²/(r − a)². With
|r′| ≤ d/4 and |r″| ≤ d²/4, that gives |F″| ≤ d²/(4l) + d²/(16l²).

**Interpolation remainder.** The divided-difference remainder M·u|u − 1|/2 holds on
[0, max(1, u)], including extrapolation for u > 1. Dividing by dt gives the stated bound.

**The (H − 1)/H factor.** I checked `qualify` in `claim005_force_design.py`. The per-block
residual is `data[b,h,u] − u·pool[b]`, where `pool[b]` is the within-block mean of the
histories at u = 1. So D_h(1) − K_b = (1/H)Σ_{j≠h}(D_h(1) − D_j(1)) holds block by block. The
(H − 1)/H factor is legitimate: it uses the scorer's own pooling and not the population
constant.

**The code.** `curvature_radius` implements M as stated. `supports()` takes the minimum
with the triangle bound, so the refinement can only tighten the support, never loosen it.

## R45-03 The dwell needs E − C held to about ε (execution prerequisite)

The dwell force is computed from the nominal α, γ and β. If the true system differs, the
sharp path drifts off z = 0. I replayed it with α wrong by a small relative amount and the
nominal force unchanged. At T = 0.16, max |z| ≈ 0.235 × (relative error in α).

| ε | α error | When the path leaves the band | Largest C/E separation | Error-free value |
| --- | --- | --- | --- | --- |
| 1e-4 | 0.1% | t = 0.056 | 1.22e-7 | 6.16e-7 |
| 1e-4 | 1% | t = 0.005 | 1.26e-8 | 6.16e-7 |
| 1e-3 | 1% | t = 0.056 | 1.23e-6 | 6.16e-6 |
| 1e-2 | 1% | stays inside | 5.14e-5 | 6.16e-5 |

At ε = 1e-4 with a 1% error in α, the dwell signal (1.26e-8) falls to the level of the
crossing design (1.29e-8). The linear advantage holds only while |z| < ε for most of the
window.

So a dwell test of width ε needs one of two things:

- parameters known to a relative accuracy of about 4ε, or
- feedback on the observed E − C that holds it within ε, which means measuring E − C to
  better than ε.

C and E are observable, so a feedback controller on E − C alone remains admissible. Sol's
caution against using unmeasured A still applies. Either way, the precision needed to
exploit the dwell is the same order as the width being tested. This is a prerequisite for
any boundary registration, not a defect in 6.7k.

## R45-04 What the 5,127 figure assumes (execution prerequisite)

The arithmetic is correct given its inputs, and the write-up labels it as arithmetic and not
power. Four premises carry the drop from 854,374 to 5,127. Each must hold for **every
block**, not on average, because the Bernstein radius uses a per-observation range.

1. A single frozen linear head, with the logit affine in dose at the first update.
2. A certified slope cap d.
3. A lower bound l on r(v) − a along the whole segment [0, max(1, u)], not only at the
   endpoints. Sol already says that endpoint floors are not enough.
4. Interval endpoints that obey the same support. The scorer works on measurement
   intervals, so ruler error widens the per-block range beyond the true-value support.

If any one block violates a premise, the tighter range is invalid for the whole family.
Before this support is used, each premise needs a per-block certificate in the run record.
If one cannot be produced, the scorer needs a rule that falls back to the box support for
that block. Mixing supports would itself need review.

## R45-05 Nonblocking corrections

- **Sigmoid curvature constant.** The largest value of |σ″| is 1/(6√3) ≈ 0.0962, not 1/4.
  So |r″| ≤ 0.0962d², and the first term of M is 4.8e-5 instead of 1.25e-4 at the
  illustrative numbers. That term is small beside d²/(16l²) = 2.5e-3, so the n table barely
  moves. The constant 1/4 is valid; the docstring could note that it is conservative.
- **Refinement residuals.** In the family A table, the residual shrinks under refinement
  (R45-01). One sentence saying so would help readers, who might otherwise read 3e-10 as
  the precision of the match itself.

## R45-06 Deferred research

- **Observable-only feedback dwell.** Specify a law λ = λ0(t) + k(E − C) with a matching-error
  budget, and test it against parameter error.
- **Formal reachability of family A.** The six search attempts, including failures, are
  preserved, which is correct. A formal argument would need the five-pulse map's Jacobian to
  have full rank over C, E and ∫E.

## Disposition

No blockers. All mathematics and fixtures are verified independently.

- Execution prerequisites: R45-03 (control of E − C to about ε for any dwell test) and R45-04
  (per-block certificates behind the tighter support).
- Nonblocking: R45-05.
- Deferred: R45-06.

R36-07 remains OPEN: the arithmetic narrows the problem but does not establish the support.
CLAIM-005 remains PROPOSED, and collection remains locked.

## CI at 269ae216

All three workflows on `269ae216` passed: Checks, Rendered claim links, and Lean verification.
Lean verification ended CORE_PASS (run 52651063351): 2,052 environment constants; 1,139 source
theorems PASS and 1,066 @proves PASS, with 5 EXTERNAL_NOT_RUN as before.
