# Step 6.7k — Reciprocal history controls and feasibility arithmetic

**Construction only.** CLAIM-005 stays PROPOSED; collection remains locked.
No change to accepted equations, Lean declarations, estimand, thresholds,
architecture, sample registration or feature gate follows. Two independent
deliverables address existing obligations in the accelerated completion
protocol, not additional prerequisites to be expanded indefinitely.

## 1. Reciprocal controls (R44-02/03, Astra:S6.7j-02/03)

[Source](../experiments/claim005_reciprocal.py) and
[reproducible report](../experiments/claim005_reciprocal_report.json).
Run from repository root:
`python -m experiments.claim005_reciprocal`.
The fixed accepted history inventory and its hashes are included.

For two histories with the same initial A, the exact conditional
difference in Objectiva A is

    ΔA(T) = -η ∫ exp(-η(T-s)) Δ[(E-C)+](s) ds.

The competing memory gΔh tends to -K ∫ ΔE(s) ds as ρ tends
to zero and gρ tends to K, for a fixed finite preparation window.
This follows from uniform convergence of the exponential kernel to one
on that window. This is a conditional contrast, not a bounded autonomous
hidden state. Calibrate only the first two existing synthetic fixtures,
with the same relative least-squares score as 6.7j. K = 2.1828579;
the held-out nonpositive-discrepancy control has predicted accumulator
difference -0.000604578, while Objectiva gives zero. The report preserves
both signed and absolute residuals and all six rows.

**Reciprocal family A.** Start both paths at the same equilibrium
(1/4, 1/2, 3/4), base force 1. Use five unit-duration continuous sin²
pulses, with the amplitude sum constrained to zero. One history is
(.15, -.2, .1, -.1, .05). In the other, fix the first amplitude
to .19, solve three middle amplitudes against C, E and integrated E,
and cancel the amplitude sum with the last pulse. The small pivoted
Newton search is numerical: every one of the six initial search
configurations is retained, including failures. Refine the selected
unit-duration fixture at 2,048 steps per pulse and replay the same
coefficients at 4,096 and 8,192. This design selection uses artificial
ODE output only; it is not an empirical matching rule.

| Point diagnostic (8,192 steps/pulse) | Value |
| --- | ---: |
| C difference | -3.09e-10 |
| E difference | +2.32e-10 |
| Integrated external exposure difference | +9.70e-10 |
| A difference | -4.80946e-4 |
| Conditional accumulator prediction | about -2.12e-9 |

Both schedules have cumulative force five and strictly positive
force throughout. Report actual coupled release trajectories (not a
pure exponential for ΔA after release). The numerical residual is
not exact equality; even the smallest sampled residual is not a
rigorous integration enclosure or a formal attainability theorem.

**Reciprocal family B.** Reuse the already accepted nonpositive-
discrepancy control, with matched observable onset. At 4,096 steps
per pulse the computed A difference is zero, integrated exposure
difference is +0.0002769661, and the same fixed K predicts
-0.0006045777. Thus the construction gives complementary numerical
controls: negligible exposure with nonzero retained discrepancy,
and negligible retained discrepancy with nonzero exposure.
Both retain identical initial states within each pair and matched
positive-force schedules in duration and total force. Neither rules
out every hidden-state mechanism. Exact matching, measurement,
calibration, finite-difference resolution and complete rival forecasts
are still before-registration requirements.

## 2. Dwell control (R44-03)

For the *sharp* model with C=E=c and A=1, set
q=α/(α+γ), c0=1/2 and

    c(t)=q/[1+(q/c0-1) exp(-αt)],
    λ(t)=[(α+γ)c(t)-α]/β.

Then C'=E'=c(α-(α+γ)c) and A'=0 by direct substitution.
With the fixture α=8, γ=9 and β=1, c0>q, so λ stays
strictly positive at each finite nonnegative time. This supplies
a prescribed open-loop force from the nominal sharp solution without
observing A. Every rounded-law alternative receives exactly that same
force and initial state; it is not separately held on the boundary.
The exact conditional loss along the sharp path is
ε(1-exp(-ηT))/4. At T=.16, compare on a common horizon with
the earlier repeated-crossing design (different force schedules).

| Width | Dwell max sampled C/E separation | Crossing comparison |
| ---: | ---: | ---: |
| .0001 | 6.1623e-7 | 1.2883e-8 |
| .001 | 6.1623e-6 | 9.3821e-7 |
| .01 | 6.1623e-5 | 4.2594e-5 |
| .05 | 3.0811e-4 | 2.8517e-4 |

The sharp nominal is analytical. The autonomous rounded trajectory
differences are numerical point diagnostics; the small widths
show greater dwell sensitivity for these schedules, not a proof
of general superiority or a resolution guarantee. Neither a new
width nor a boundary acceptance threshold is registered.

## 3. R36-07: complete precision arithmetic, not a power result

[Source](../experiments/claim005_precision.py) and
[report](../experiments/claim005_precision_report.json).
Run `python -m experiments.claim005_precision`.
This supplement leaves the implemented force test untouched.
Compare the existing fixed box, merged box, previous bounded
linear and projected nonlinear support, and a conditional tightened
linear support. The report includes the whole nested prefix grid,
all selection candidates in the family, the disjoint verification
family, pooled positivity, per-history positivity, paired-history
equivalence, every mean residual and direct-C constraint. The
relative margin uses the calculated *lower* conversion bound.
No cherry-picking one passing dose.

For a single frozen linear head on matched clones under stateless
SGD, each first-update bank probability is sigmoid of an affine
logit in dose v; write r(v) for their mean, d for the population-wide
unit-dose logit-slope cap, and l for a certified positive lower bound
on r(v)-a throughout v in [0,max(1,u)], where a is the common absent
anchor. Then |r'|≤d/4, |r''|≤d²/4 and for F(v)=log(r(v)-a),

    |F''| ≤ d²/(4l)+d²/(16l²) = M.

Linear interpolation (or extrapolation using the divided-difference
remainder) at v=0,1 gives
|D_h(u)-u D_h(1)| ≤ M u |u-1|/(2 dt).
At u=1 this part vanishes. The full population mean-residual support
still contains u(D_h(1)-K): for H histories the cap for the latter
difference is 2 B(1)(H-1)/H. Take the minimum with the old triangle
bound. This does not change the estimand, use per-block adaptive
supports, or assume the history difference vanishes. Endpoint floors
alone do not establish the segment premise for a mixed-slope bank.
The projected nonlinear head is not affine in dose and does not use
this refinement. No support is certified for numerical execution
or the actual population.

### Arithmetic sensitivity

For illustration only, assume the 6.7g artificial frame
H_Gram = 1.25, learning rate .001, span lower bound .25,
normalized floor .05, absent anchor upper bound .10, and
dt=.01. Stipulate rate endpoint SD .01, endpoint mean slack .005,
direct-C upper mean .005 and endpoint SD .005, and exact population
central dose proportionality with κ=1. (No such population has
been constructed.) For the existing Bernstein radius at those
numbers, the following n are arithmetic minima for all the stated
margins, not estimates of actual qualification power:

| Conditional support | Selection, prefix ≤1.4 | Verification, prefix ≤1.4 |
| --- | ---: | ---: |
| Original box | 854,374 | 733,693 |
| Merged box | 790,203 | 678,586 |
| Linear triangle | 7,538 | 6,473 |
| Linear curvature | 5,127 | 4,403 |
| Projected nonlinear | 11,280 | 9,687 |

The report preserves adverse scenarios, including no solution within
the arithmetic search cap, and dose-cap incompatible proportional
means (e.g., the artificial identity ruler with κ=1). Even
a numerically favorable row is not proof of joint attainability
of the stipulated means, support and variance. With κ=.1, the
low-dose relative tolerance shrinks below the .005 endpoint mean
slack; increasing sample count cannot remove that assumed slack.
The other prefixes and alternative κ values remain visible. The
report provides the original decoder work per block as a scale
reference, not runtime or bounded-head cost estimates.

This calculation assumes interval endpoints themselves obey the
stipulated support. If a future independently certified true-value
support is used to restrict measurement intervals, that operation
needs validated coverage, numerical error margins, and a complete
population premise. There is no present authorization to substitute
a tighter range in the existing scorer. Selection and verification
costs must both be measured, alongside measurement noise, finite
precision, and adequate joint power. No sample size is adopted.
The original decoder is retained.

## 4. Closure and next gate

| Obligation | Step 6.7k disposition |
| --- | --- |
| R44-02 / Astra:S6.7j-02 | Accumulator limit explicitly replayed; conditional scope preserved |
| Astra:S6.7j-03 | Both families constructed numerically; exact reachability and empirical matching not certified |
| R44-03 | Common positive nominal dwell established analytically; numerical comparison retained |
| R36-07 | Tighter conditional support and whole-prefix precision arithmetic; OPEN |
| Measurement coverage, actual support, fit provenance and power | OPEN before registration/collection |

The next completion-critical work is an executable, prospectively
reviewable measurement uncertainty and population-support design;
then feasible power and complete rival forecasts under the same
draws. If the existing estimand cannot be examined economically,
present that consequential decision to the maintainer rather than
silently changing it. No optional new mathematical exploration is
required by this supplement. All historical reports are unchanged.
