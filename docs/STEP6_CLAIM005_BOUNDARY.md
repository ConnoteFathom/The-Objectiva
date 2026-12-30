# Step 6.7j — The Ambiture discrepancy boundary

**Synthetic construction, POINT_ONLY.** Accepted baseline
`6f15f194cc82e7fc31e7ea8de4bd2db4d9c94ca8` after PRs #329 and #328.
Step 6.7i at `73b625cb5d958b289b861df60784b45c132c5be1` passed
[Lean CORE_PASS](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52632836905)
and all repository checks. Preserve [Claude R43-02 and Gemini's
review](../reviews/2026-12-29-claude-review-43.md), and Astra:S6.7i-05/06
relayed by the author on December 29. The original five fixtures,
source, report and tests are unchanged. No original feature gate,
estimand, architecture or mathematical declaration changes. CLAIM-005
remains PROPOSED and empirical execution remains locked.

## 1. External-memory rate and gain sensitivity

The previous opposite-sign observation was conditional on fixing the
alternative external-memory rate to ρ=1. For a shared C/E history
and equal initial hidden state the rival predicts

    Δh(T) = -ρ ∫₀ᵀ exp(-ρ(T-s)) ΔE(s) ds.

Use the same four-pulse shooting procedure from Step 6.7i for a fourth
positive fixture at C=.4, E≈.48695652, A≈.91304348,
base force≈.35689981. Initial pulses +.01 and -.0125, the other
amplitudes fixed by numerical endpoint matching on the synthetic
model (512 RK4 ticks per pulse), not by optimizing the released
comparison. Two earlier, larger trial amplitudes at C=.4 and .42
failed to converge in the numerical search; this is not evidence of
unattainability. The smaller fourth design has C/E endpoint matching
errors less than 2e-13 in the 2048-tick replay and retained
ΔA≈.000645821685. Duration and cumulative force match numerically.
The fourth is a design example, not an exact existence theorem.

The existing three positive examples and two zero controls are
retained verbatim. Use 601 log-spaced rates from 10^-3 through 10^3
on their common synthetic preparation histories and the fourth.
Integrate differences directly by composite Simpson quadrature.
Near the extreme rates and nearly matched endpoints the sampled
results are not certified integral enclosures. All rate-grid rows
are stored, together with the complete fixture order. Supplement the
grid with the common probe rates .001, .03, .05, .2, 1, 10, 1000.
Refine observed sign-change brackets numerically, not as proofs
of all zeros of the rate-dependent integral.

| Initial C | Objectiva ΔA | Approximate observed sign-reversal rate | External-memory Δh at ρ=.03 |
| ---: | ---: | ---: | ---: |
| .15 | +.000358822187 | .0546759 | +.000002084 |
| .25 | +.007918804688 | .2550102 | +.000116470 |
| .35 | +.002337051858 | .4335585 | +.000034933 |
| .40 | +.000645821685 | .5383425 | See fixed probe row in report |

All four differences are positive at .03. At ρ=1 all four are negative.
Thus a single common slower rate reproduces the signs, consistent with
both reviewers' independent sweeps. The fixed-gain amplitude remains
small in all three original positive fixtures. That distinction does
not automatically survive allowing free rival coupling strength.

### Two-parameter adversarial diagnostic (not an empirical fit)

A rival with common ρ and nonnegative scalar coupling scale g predicts
a conditional parallel signal proportional to gΔh. For each candidate
rate, use the relative least-squares residuals of the first two
positive synthetic fixtures only (C=.15 and .25) to choose g; choose the
least-residual rate on the fixed grid. Hold the same ρ,g for C=.35,
.40 and both zero controls. Retain actual residuals, not merely
the favorable sign. This deliberately gives the alternative flexibility
and follows the R43-02 heuristic of four states for two parameters.
It is not an identification theorem or the approved empirical score.
For comparison report an all-four-positive oracle fit (accesses its
own evaluation cases, and therefore is **not held out**).

The two-fixture diagnostic selects the lowest grid rate .001 and
gain about 2193.5; predictions for the two held-out positive fixtures
are close (relative discrepancies about +3.47% and +2.73%).
However the same gain predicts approximately -.00060719 for the
nonpositive-discrepancy control, whose Objectiva ΔA is zero.
Even the first two calibration residuals are nonzero. The best
all-four-positive sampled oracle also chooses the lowest grid rate.
This is explicit evidence of remaining flexibility and of why
the null cases matter. Do not treat a grid boundary as an optimum
over all positive rates, or a mismatch as empirical rejection.
An unrestricted scaling of hidden differences is a conditional
diagnostic, not a unit-cube invariant autonomous rival with valid
absolute hidden states; a large scale may be incompatible with a
complete rival law. Before empirical use give the actual architecture
and rival separate, legitimate calibration opportunities, specify
the admissible gains and rates, freeze the resulting posterior draws
and compare both complete autonomous and equal-information conditional
forecasts. No rate or gain is adopted here.

## 2. Rounded discrepancy: why the previous fixtures cannot decide it

The original Ambiture target uses H(z)=max(z,0), z=E-C. It does not
imply that E has no other direct dynamical effect on C below that
boundary. The alternative proposed by Astra is

    H_ε(z) = 0                        if z ≤ -ε
           = (z+ε)^2/(4ε)             if |z| < ε
           = z                        if z ≥ ε.

Only the Ambiture equation changes: A'=η(1-H_ε(E-C)-A).
For 0<ε≤1 the target is in [0,1] on the observable cube, the
function is continuously differentiable (derivative joins 0 and 1)
and is 1-Lipschitz. At ε=0 use the original law. Exactly,

    H_ε(z)-H(z) = (ε-|z|)^2/(4ε) when |z|<ε, else 0
    0 ≤ H_ε(z)-H(z) ≤ ε/4.

The helper evaluates the latter expression inside the band. Outside
the band it evaluates the same vector field as the original.

For ε=.05, replay each accepted history autonomously with both laws,
same initial state, force and fixed checkpoint schedule. Also repeat
the common-force release. The following are sampled minima over both
sharp histories' preparation and release in each fixture, not
certified continuous-time minima:

| Existing fixture | Smallest sampled abs(E-C) | Numerical sharp/rounded preparation and release |
| --- | ---: | --- |
| Interior .15 | .3237043 | Identical |
| Interior .25 | .1007882 | Identical |
| Interior .35 | .1059098 | Identical |
| Nonpositive discrepancy | .6000000 | Identical |
| Equal weighted discrepancy | .2436540 | Identical |

This reproduces Astra:S6.7i-06. If an exact path remains outside the
band, both fields coincide on it, and uniqueness implies exactly the
same solution from that start. The numerical checks do not certify
the premise, but demonstrate why these fixtures alone are structurally
ill-suited to test the sharp boundary. They remain valuable for the
previous history-law questions.

## 3. Boundary response and repeated crossings

At a common complete initial state C=E=c in (0,1), and common constant
force, both models have the same initial C',E', but the rounded
minus sharp differences satisfy

    ΔA' = -ηε/4
    ΔC'' = -αηε c(1-c)/4
    ΔE'' = +δηε c(1-c)/4.

Only the difference in A' contributes when differentiating the
observable fields at the shared start. The observable fields are
smooth functions of C,E,A; this evaluation does not differentiate
H at its kink. At c=.5, ε=.05 and the accepted positive parameters,
exact rational arithmetic gives ΔA'=-1/80, ΔC''=-1/40 and
ΔE''=1/40, confirming Astra's analytical candidate.
These are ordinary analytical identities, not new Lean declarations.

The report compares complete finite-window trajectories rather
than depending on empirically noisy acceleration estimates. All
plans and widths are synthetic, fixed before numerical replay
with an input manifest digest. For seven signed offsets
z∈{-.1,-.025,-.01,0,.01,.025,.1}, start C=.5,
E=.5+z, A=1-H(z) in the **same complete state for both laws**,
and apply constant λ=1 through t=.1. This is a shared-state
intervention, not a claim that the rounded law would prepare the
same A autonomously. In the future both independently prepared
and shared-state forecast regimes must be accounted for.
Retain 8 equal observation subdivisions over each pulse, with
2048 RK4 substeps and a 1024-tick comparison. Widths
0,.0001,.001,.005,.01,.025,.05,.1 are examined; none is registered.

Reproduction of Astra's z=0, ε=.05 example:

| State at t=.1 | Sharp | Rounded |
| --- | ---: | ---: |
| C | .48904922 | .48896978 |
| E | .45241871 | .45249422 |
| A | 1.00000000 | .99942252 |

For ε=.05, both far-offset controls (±.1) produce identical
sampled paths, while the near-offset cases separate. The largest
coordinatewise C/E difference at the fixed checkpoints in the
central fixture is about 7.94e-5. The .01 positive-offset sharp
path crosses the boundary. These values are not empirical
measurement tolerances.

An additional repeated-crossing fixture starts (.5,.5,1) under
continuous positive sin² pulses: base .1, alternating amplitudes
-.08 and +1.4, eight repetitions, duration .01 per pulse, total
duration .16. Fixed nominal force range [.02,1.5]. The sharp
sampled path changes sign five times after the start (zeros skipped when counting
sign changes). The ε=.05 alternative has a maximum C/E checkpoint
difference about 2.85e-4. Changing pulse amplitudes and initial
offsets is synthetic design exploration, not calibration against
an experimental result. Sampled crossing counts and extrema are
not rigorous continuous trajectory certificates. All 129
checkpoints per width for this fixture are recorded, as are all
nine checkpoints per width for each constant-force fixture.
The repeated crossing and one-sided responses examine accumulation
and shape, not just the sharp model's initial derivative.

## 4. What measurement precision can and cannot distinguish

For identical C/E histories and same initial A, the **conditional**
rounded loss follows exactly from the convolution:

    A_sharp(T)-A_rounded(T)
       = η ∫₀ᵀ exp(-η(T-s)) [H_ε(z(s))-H(z(s))] ds
       ∈ [0,(ε/4)(1-exp(-ηT))].

This describes replay on a common path, not the causal difference
when the two models generate separate observable trajectories.
Autonomous differences need not retain the conditional sign.

Suppose exact sharp and rounded paths start identically, remain
in the cube and have the same force bounded by Λ. The original
field has uniform infinity-norm Lipschitz bound

    L=max(5α/4+2γ, βΛ+5δ/4, 3η).

The perturbation of the field has infinity norm at most ηε/4.
Gronwall therefore bounds the exact full-state difference by

    min(1, (ηε/(4L))(exp(Lt)-1)).

This is an analytical sufficient bound under the stated premises,
not a numerical certificate. The code evaluates the expression
on a log scale as a point diagnostic; neither RK4 convergence
nor decimal output supplies outward rounding. The bound becomes
small as ε→0 on every fixed finite horizon. Thus finite-resolution
investigation cannot categorically exclude all sufficiently small
positive smoothing widths under this family. A small difference
or a non-rejection is not evidence for exact nonsmoothness.

Report each width's C/E checkpoint maximum, numerical path
refinement change, sample band fraction, sign changes, conditional
history loss and analytical scale bound. At width .0001 the
observed maximum C/E differences are below 10^-5 in all eight
fixtures. This is a synthetic point observation, **not a new
resolution floor, power analysis, or assertion of sufficient
precision**. To register the eventual comparison, determine the
joint measurement/ruler uncertainty, force and clock range,
matching error, dynamic representational capacity, and independent
block power. Prespecify practically distinguishable alternatives,
an explicit inconclusive region, and a common conditional or
autonomous forecast contract; preserve unresolved, missing and
failed measurements. Do not equate a sampled difference with
support for one model, exploit a favorable width after outcomes,
or change the original five features or their pass bar.

## 5. Reproduction and remaining obligations

From the repository root:

```sh
python -m experiments.claim005_boundary --write-details > experiments/claim005_boundary_report.json
python -m unittest tests.test_claim005_boundary
```

- [Construction](../experiments/claim005_boundary.py)
- [Summary report](../experiments/claim005_boundary_report.json)
- [All 601 rate-grid rows](../experiments/claim005_boundary_rate_grid.csv)
- [All boundary checkpoint records](../experiments/claim005_boundary_paths.csv)

The summary binds the previous report's SHA-256, source identities,
synthetic design manifests and both complete table digests. It does
not authenticate any measured-data calibration. Independent
examination and maintainer acceptance required.

R43-02 and Astra:S6.7i-05/06 are preserved as the prospective rival
calibration and discrepancy-boundary obligations; the examples
address their submitted synthetic scope only. Formal nonlinear
reachability, R36-07, actual measurement coverage and population
support, finite-precision certification, complete calibrated rival
comparison and feasible sample registration remain outstanding.
No empirical model was trained or evaluated; no parameter, smoothing
width, new feature gate or alternative protocol has been adopted.


## 6. Reconciliation of review 44 and Astra's 6.7j examination

The three seats approve the construction within scope. Astra:S6.7j-01
identified a reporting defect: the original field named
`absolute_residuals` stored signed prediction-minus-target differences.
The corrected report stores both `signed_residuals` and
`absolute_residuals` (the actual absolute values), for both conditional
gain diagnostics. Gains, rates, objectives, forecasts and the two detail
tables are unchanged. The independently reproduced [initial report](../experiments/claim005_boundary_initial_report.json)
is retained byte for byte (SHA-256
`f26ac6acc01854a56a145d809196531a40042bf2dc2093a23836204c17686ec7`).
The new regression checks both definitions, including the signed
negative control. This is a reporting correction, not a revised score.

Preserve the following findings (Claude R44-02/03 and Astra:S6.7j-02/03)
for the next synthetic construction and eventual examination. They are
not additional empirical evidence or approved registration choices.

**Accumulator limit.** The original scan was finite, not a rate
optimization over all positive rates. For a fixed finite common
history, if ρ→0+ and gain × ρ→K, then

    g Δh(T) → -K ∫₀ᵀ ΔE(s) ds.

This follows by dominated convergence on the finite interval. Astra's
independent limiting two-fixture fit gives K≈2.182858, relative SSE
≈.037467, and a nonpositive-discrepancy prediction ≈-.000604578
against Objectiva zero. This simpler external-exposure accumulator
is to be kept as a conditional comparator, not inferred to be an
admissible autonomous bounded hidden-state model. Claude's correction
to R43-02: the four fixed-gain shortfalls over the submitted grid are
roughly 170, 24, 12 and 8.5 times (not the earlier broad estimate).
The next construction should calculate the limit directly and
attempt reciprocal synthetic matched-history controls:

- Equal unweighted external exposure, unequal temporally weighted
  positive discrepancy: accumulator zero, Objectiva nonzero.
- Equal temporally weighted positive discrepancy, unequal unweighted
  external exposure: Objectiva zero, accumulator nonzero.

The existing nonpositive control illustrates the second direction.
Attainability of the first under the same initial-state, observable
endpoint, force-duration and cumulative-force constraints remains
unestablished. Preserve unsuccessful design attempts.

**Crossings versus dwelling.** For a fixed smooth history with a
simple interior crossing of z=E-C at t*, with ż(t*)≠0, the leading
unweighted integral of the smoothing excess over that crossing
is ε²/(6|ż(t*)|) as ε→0. Substituting z as a local coordinate gives
∫₋ε^ε (ε-|z|)²/(4ε) dz = ε²/6. The contribution to the conditional
A loss includes the factor η exp(-η(T-t*)). Endpoint or tangential
crossings need their own qualifications. This is a conditional
local asymptotic, not a universal scaling theorem for autonomous
observable trajectories. Claude reports approximately quadratic
C/E separation in the sampled crossing examples. The finite-horizon
linear upper bound in section 4 is still valid; do not use it as a
sharp power estimate.

For a prescribed history dwelling exactly at z=0 for duration T,
the same-history conditional A loss is exactly
ε(1-exp(-ηT))/4; it is linear in ε (and approximately ηεT/4
for small ηT). A positive-duration near-boundary dwell may therefore
be a higher-sensitivity prospective design than isolated crossings.
Construction must establish a feasible common positive-force schedule
or a prespecified observable-only feedback law, distinguish
conditional replay from autonomous trajectories, and keep any
failure or rival departure. Do not use unmeasured A as an empirical
controller or assume both rivals can dwell on the same path. The
next investigation should retain the existing crossings and compare
their finite-window readout separation with dwell designs; actual
measurement resolution, calibration, admissibility and power remain
open.

No new feature gate, test family, statistical method, architecture,
empirical sample size, or collection authorization follows from this
reconciliation. R36-07 remains outstanding, CLAIM-005 remains
PROPOSED. The minor correction needs refreshed checks and
independent confirmation before merger.
