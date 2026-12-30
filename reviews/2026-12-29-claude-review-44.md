# Claude review 44: Step 6.7j, the Ambiture discrepancy boundary (PR 330)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-29 (US Eastern)
- Examined revision: `224904c41790bda8905f9021044df81ab2c398a2`
- Review condition: EXPOSED (prior refs: claude:R43-02, claude:R41-02, astra:S6.7i-05/06, Gemini's Step 6.7j review)
- Scope: the rate and gain sweep, the fourth positive fixture, the rounded-discrepancy law, the boundary and repeated-crossing replays, and the precision bound

## Summary

No blockers. Every number I checked reproduces, including with my own integrator. The
step does what R43-02 asked: a fourth positive state, the full rate sweep and a fitted gain.

I have two findings that sharpen what the results mean:

- **R44-02:** the two-parameter rival is effectively one parameter. Its best fit is the
  slow-memory limit, where it becomes a pure running total of ΔE. That is why the
  nonpositive control catches it: that control tests the hinge itself.
- **R44-03:** for paths that cross the boundary, the sharp-versus-rounded signal shrinks as
  ε², not as ε. The analytical bound in section 4 is linear in ε, so it overstates what a
  crossing design can see at small widths. A design that holds E near C gives a signal
  linear in ε.

## R44-00 Reproduction

- All 108 focused tests in `tests/test_claim005_*` pass (98 earlier plus 10 new).
- `python -m experiments.claim005_boundary --write-details` reproduces the report
  byte for byte (SHA-256 `f26ac6ac…6ec7`), and both CSV tables are unchanged.
- Measured against the merge base, the diff adds only the design document, the script, the
  report, the two tables, the tests and the CLAIM-005 note.
- CI is recorded at the end of this review.

## R44-01 Mathematics and fixtures: verified

**Fourth fixture.** I used my own RK4, with no repository code and 4,096 steps per pulse.

- The start (0.4, 0.48695652, 0.91304348) at base force 0.35689981 is an equilibrium: the
  field is zero to 2e-16.
- Both pulse plans reach C and E endpoints that agree to 5.5e-14.
- I get ΔA = +0.000645821686, which matches the report.

**Exact boundary derivatives.** The parameters are α = 8, β = 1, γ = 9, δ = 8, η = 1.
- At a shared start with C = E = c, only A′ differs. So ΔC″ = αc(1 − c)ΔA′ and
  ΔE″ = −δc(1 − c)ΔA′, with ΔA′ = −ηε/4.
- At c = 1/2 and ε = 1/20 that gives −1/40, +1/40 and −1/80, as reported.

**Astra's example.** My own replay of z = 0, ε = 0.05 at constant force 1 to t = 0.1 gives:
- sharp (0.48904922, 0.45241871, 1)
- rounded (0.48896978, 0.45249422, 0.99942252)

Both agree with the table.

**Rounded law.** On the cube H_ε stays in [0, 1]. Also 0 ≤ H_ε − H ≤ ε/4, and the law is
C¹ and 1-Lipschitz. A′ still points inward at A = 0 and at A = 1, so the cube stays
invariant.

**Gronwall bound.** I checked the infinity-norm Lipschitz constant row by row:
- C row: α + γ + γ + α/4 = 5α/4 + 2γ.
- E row: βΛ + δ + δ/4.
- A row: 3η, because the hinge is 1-Lipschitz in each of C and E.

The cube is convex, so the bound applies along the segment between two paths. With a field
perturbation of at most ηε/4, (ηε/4L)(e^{Lt} − 1) follows.

**Rate sweep.** The sign reversals at about 0.055, 0.255 and 0.434 agree with my R43-02
sweep. That sweep found same-sign values below each of these rates and opposite-sign values
above them.

**A correction to my R43-02.** My ratios (12 to about 500 times) came from a coarse grid. On
Sol's 601-rate grid the largest same-sign values, with the gain fixed, are 2.1e-6, 3.3e-4,
1.9e-4 and 7.6e-5. Compared with the Objectiva's ΔA, the rival falls short by about 170,
24, 12 and 8.5 times. The conclusion stands, but the right range is 8.5 to about 170 times.

## R44-02 The fitted rival is a running total of ΔE, and the null control tests the hinge

Sol's two-fixture fit picks the lowest grid rate, and the write-up rightly says a grid
boundary is not an optimum. The grid itself shows what lies past that edge. Along the first
rows, gain × ρ is nearly constant: 2.1935, 2.1938, 2.1940, 2.1943 and so on, as ρ runs from
0.001 to 0.00115. The prediction for the nonpositive control does not move (−0.0006072 to
−0.0006076).

The reason is that as ρ → 0 with gρ = k held fixed, gΔh tends to −k∫ΔE ds. So the fitted
rival tends to a one-parameter law, a running total of ΔE with k ≈ 2.19. Its two
parameters collapse to one at the edge where the fit lands.

This explains why the nonpositive control decides the case, and the point is worth saying
in the document:

- The Objectiva's Ambiture responds to E only through max(E − C, 0). The integrator rival
  responds to all of ΔE.
- The two differ exactly where E < C. That is the nonpositive-discrepancy control, where the
  Objectiva gives 0 and the rival gives −6.1e-4. That size is comparable to the positive
  signals of the 0.15 and 0.40 fixtures.
- So the negative control is not a side check. It is the test of the hinge against a
  linear memory. The boundary study (sections 2 to 4) is then the test of a sharp hinge
  against a rounded one.
- Together they split the claim into two questions:
  1. Does A ignore E below C? The nonpositive control asks this.
  2. How abruptly does it start responding? The crossings ask this.

Suggestion: state the ρ → 0 limit and gρ ≈ 2.19 in section 1, and say that the nonpositive
control is what separates a hinge from a linear memory. This also answers the write-up's
caution about the grid edge: the closure of the rival family contains the integrator, and
the fit converges to it.

## R44-03 Crossing signals scale as ε², dwelling signals as ε

From the stored width rows, the largest C/E checkpoint difference grows with ε as follows
(log-log slope).

| Fixture | ε 0.0001 to 0.001 | ε 0.001 to 0.01 | ε 0.01 to 0.1 |
| --- | --- | --- | --- |
| offset 0 | 1.99 | 1.93 | 1.57 |
| offset +0.01 | 2.00 | 2.02 | 1.51 |
| repeated crossings | 1.86 | 1.66 | 1.14 |

The reason is simple. A path that crosses with speed |ż| spends a time of about 2ε/|ż| in
the band, and the excess there averages about ε/12. Integrating (ε − |z|)²/(4ε) over the
band gives a history loss of about **ε²/(6|ż|) per crossing**.

I checked this on the repeated-crossing design, using my own replay at 20,000 steps per
pulse and summing over its crossings:

| ε | Formula | Integrated excess | Report's history loss (with decay) |
| --- | --- | --- | --- |
| 0.0001 | 6.12e-8 | 5.99e-8 | 5.35e-8 |
| 0.001 | 6.12e-6 | 4.33e-6 | 3.86e-6 |

At ε = 0.001 the formula overstates, because the path curves inside the band. The scaling
law holds as ε gets small.

Three consequences:

1. The Gronwall bound in section 4 is linear in ε. For crossing designs it is the right
   kind of bound, an upper bound, but it is the wrong scaling for planning. Halving ε cuts
   a crossing signal by four. The section-4 conclusion, that small widths cannot be
   excluded, holds even more strongly.
2. Repeated crossings add up linearly in their number N, so the signal is about
   Nε²/(6|ż|). Slow crossings, with small |ż|, help in proportion.
3. A path that dwells at E ≈ C, with the force held by feedback as in 6.7h, accumulates
   about εT/4. That is linear in ε. The offset 0 and repeated-crossing rows show the
   change: the slope falls toward 1 once the band fraction reaches 1.
   - If the sharp boundary is ever to be tested, a dwelling design beats a crossing design
     by a factor of about |ż|T/ε.
   - It needs a controller that holds E − C near zero, with its own matching error budget.

Suggestion: add the ε² law beside the section-4 bound, and list the dwelling design as
the candidate for any later boundary registration. Register nothing now.

## R44-04 Scope and wording

- **Two zero controls.** The rounded law replays all five accepted fixtures identically
  because they stay at least 0.10 from the boundary. The write-up says correctly that this
  makes them structurally unable to test the boundary, and not evidence against rounding.
- **Shared-state interventions.** Starting both laws from the same A is labeled as an
  intervention, not as autonomous preparation. That label is correct.
- **Fourth fixture.** It is described as a design example. Reporting the two earlier
  searches that failed to converge, without reading them as unreachability, is the right
  practice.
- **One small wording point.** The write-up says the sharp repeated-crossing path "changes
  sign five times". It starts at z = 0, so a reader counting crossings from the start may
  find six. Saying "five sign changes after the start" removes the ambiguity.

## Disposition

No blockers. All mathematics and fixtures are verified independently.

- R44-02: the fitted rival tends to a one-parameter integrator, and the nonpositive control
  is the hinge test.
- R44-03: crossing signals scale as ε², and a dwelling design scales as ε.
- My R43-02 ratios are corrected to 8.5 to about 170 times.

R36-07 remains open. CLAIM-005 remains PROPOSED, and collection remains locked.

## CI at 224904c

All three workflows on `224904c` passed: Checks, Rendered claim links, and Lean verification.
Lean verification ended CORE_PASS (run 52638784072): 2,052 environment constants; 1,139 source
theorems PASS and 1,066 @proves PASS, with 5 EXTERNAL_NOT_RUN as before.

## Addendum: Sol's correction at 3823928

Examined revision `38239289a4fbad13953e4d6176c4fd097025ac13`, Sol's correction for
astra:S6.7j-01 plus the section-6 reconciliation. No blockers.

- **Reproduction.** The 11 boundary tests pass. The script regenerates the committed report
  byte for byte, and both detail tables are unchanged from 224904c. The preserved
  `claim005_boundary_initial_report.json` has SHA-256 `f26ac6ac…6ec7`, which is the report
  I reproduced at 224904c.
- **Scope of the change.** I compared the old and new reports field by field. The only
  differences are:
  - the source hash
  - the new `signed_residuals` lists
  - the `absolute_residuals` entries that were negative before (indices 0 and 4 of both
    diagnostics), which now hold their absolute values

  Gains, rates, predictions and tables are untouched, so this is a reporting correction, as
  stated.
- **Accumulator limit.** I computed the ρ → 0 limit independently: a Richardson
  extrapolation of Δh/ρ from the two lowest grid rates, then a two-fixture relative
  least-squares gain. I get K = 2.18277, relative SSE 0.037451 and a nonpositive-control
  prediction of −0.00060455. Astra reports 2.182858, 0.037467 and −0.000604578. These agree
  to about 4e-5 relative, which is within the error of my extrapolation.
- **Section 6 wording.** It states R44-02 and R44-03 correctly.
  - The crossing asymptotic ε²/(6|ż|) is correctly qualified: simple interior crossing,
    weight η·exp(−η(T − t*)), and not a theorem for autonomous paths.
  - The exact dwell loss ε(1 − e^{−ηT})/4 follows from the convolution with H_ε − H = ε/4
    at z = 0.
- **Reciprocal controls.** The two proposed matched-history controls are the right
  completion of R44-02. One has equal unweighted exposure and unequal weighted positive
  discrepancy; the other is the reverse. Together they test the hinge from both sides.
  Keeping the first one's attainability open, and preserving failed attempts, is correct.
