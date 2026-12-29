# Step 6.7i — Matched histories and Ambiture-specific predictions

**Synthetic mathematical examination only.** Accepted baseline
`682fd35f26e0be71679910cc9d2691bb83ce1f2a` after PRs #325–326.
[Step 6.7h](STEP6_CLAIM005_FEEDBACK_CONTROLS.md) was independently
approved at `0abbdce`, Lean run
[52529188108](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52529188108).
Claude and Gemini's [proposal reviews](https://github.com/ConnoteFathom/The-Objectiva/pull/327)
(R42-01–05), and Astra's S6.7i-01–04 examination relayed by the author
on December 29, supply the construction and adversarial controls below.
This adds a prospective discriminating examination, not a sixth required
feature or a changed pass bar for the five accepted features.
CLAIM-005 remains PROPOSED; R36-07 remains open; collection remains locked.

## 1. What must be distinguished

Write H=(E-C)_+ and use the accepted uncoupled field. At the same
interior observable state (C,E) and under the same force, take the
difference of the two histories (II minus I):

    ΔC' = α C(1-C) ΔA
    ΔE' = -δ E(1-E) ΔA
    α C(1-C) ΔE' + δ E(1-E) ΔC' = 0.

This identity does not need the force conversion. It does **not**
distinguish finite temporal Ambiture from the algebraic instantaneous
closure A*=1-(E-C)_+: that closure predicts zero for both derivative
differences, which also satisfies the identity. Nor does it establish
that Ambiture is the unique possible hidden state. For example,
the following fading memory has the same observable coupling but a
different temporal law:

    C' = α h C(1-C) - γ EC
    E' = -β λ E + δ (1-h)(1-E)E
    h' = ρ(1-E-h).

The external-memory rival remembers E alone, not positive E-C. With
matched C,E it satisfies the same division-free identity exactly.
An unconstrained higher-dimensional latent rival can reproduce a
direction field. If a rival has both the same coupling and the same
history law under a relabeling, the measured coordinates cannot
distinguish the mechanisms as stated. Keep generic hidden-state,
actual training/feedback mechanics, AR and other accepted rivals;
nonzero history effects in a trained network can arise from its weights
without demonstrating the Objectiva.

## 2. History kernel, including the cases in which nothing is retained

Integrating A' + ηA = η(1-H) gives

    A(T) = exp(-ηT) A(0) + η integral_0^T exp(-η(T-s)) [1-H(s)] ds.

For histories of the same duration and initial A,

    ΔA(T) = -η integral_0^T exp(-η(T-s)) ΔH(s) ds.

This is an exact analytical consequence (not a new Lean declaration).
It specifies the input, sign, gain and temporal weighting of memory.
For a fixed positive discrepancy pulse of length one, shifted from
[0,1] to [2,3] with endpoint T=4 and η=1, the later influence on A
is exp(2) times the earlier influence. The report's prescribed pulse
is a kernel-only example, not a claim that arbitrary C/E histories
solve the ODE. A history spending more time in E>C need not leave a
lower A unless its weighted positive discrepancy actually exceeds
the other's. In particular:

- If both H histories vanish identically and their A starts are equal,
  their A values are equal throughout preparation.
- If their weighted positive discrepancy integrals are equal, their A at
  onset is equal even if their force histories and C/E histories differ.
- If the weighted discrepancies differ, their A difference is fixed,
  not fitted to their later derivative difference.

The full equation for the subsequent difference is

    ΔA' = -η ΔA - η ΔH.

At an exactly matched moment ΔH=0, so ΔA'=-ηΔA **at that moment**.
As C and E subsequently separate, ΔH need not vanish. Do not forecast
a pure exponential decay after release. The numerical example below
actually has a larger ΔA at time one than at release despite its
initial decay. Forecast the entire coupled evolution with the same
η and other parameters as the prior features, or equivalently retain
the nonhomogeneous integral term. The fading-memory rival instead
integrates -ρΔE and has its own predeclared rate and common draw.

## 3. Matched-history attainability within the model

Astra's S6.7i-01 uses positive parameters (α,β,γ,δ,η)=(8,1,9,8,1),
state (.25,.5,.75) and base λ=1. Substitution gives an equilibrium
strictly inside E>C. The four pulses are smooth across the boundaries:

    λ(t)=base + r_j sin²(π(t-j)), j ≤ t ≤ j+1.

Each pulse integrates to base+r_j/2 over its unit interval.
Fix the first amplitude, use the last to cancel the sum, and solve
two C/E endpoint equations with the middle two amplitudes. The code
includes this numerical design search; the report replays the fixed
designed amplitudes, using 2048 RK4 steps per pulse and a 1024-step
comparison, rather than finding pairs based on their later divergence.
Astra's rounded published numbers were starting guesses for the middle
fixture, not her full-precision source. The resulting force histories
and cumulative force are numerically consistent with her construction.
All amplitudes and paired assignments, model laws/rates and release
schedule are recorded with a synthetic design digest before replay.

| Fixture (initial C, E if relevant) | Max point C/E mismatch | ΔA from Objectiva history integral | Δh from external-memory integral (ρ=1) |
| --- | ---: | ---: | ---: |
| .15, .494937 | 8.93e-14 | +.000358822 | -.002351730 |
| .25, .50 (Astra) | 7.41e-12 | +.007918805 | -.010428563 |
| .35, .494366 | 1.15e-12 | +.002337052 | -.001654472 |
| .8, .2 (nonpositive discrepancy) | 1.56e-15 | 0 | -.000156196 |
| .25, .50 (equal weighted discrepancy) | 3.89e-15 | about 4e-15 | -.000008949 |

All five pairs begin at their own same complete state, have the same
duration and cumulative force within each pair to numerical precision,
and return to very close C/E endpoints. All doses remain positive.
For the three positive examples the initial states are equilibria for
their respective base forces, found using E=α(1-C²)/(γ+α(1-C)),
A=1-E+C and βλ=δ(1-A)(1-E) in E>C. The controls deliberately use shorter
pulses (.25 time units). The first negative control starts A=1,E=.2,C=.8:
while E≤C, A=1, E decreases exponentially with cumulative force, and
at a hypothetical crossing C=E≤.2, (C-E)'=C[α(1-C)-γC+βλ]>0.
Thus it stays in the nonpositive-discrepancy region; equal cumulative
force fixes E and the design solves the remaining C constraint. In
the equal-weighted control, five pulses let the search target all three
endpoint coordinates with cumulative force held fixed. Its equality
is numerical, not certified; for equal initial A the exact kernel
identity implies equivalence of equal weighted discrepancy and equal
onset A.

The external-memory numbers replay each common synthetic C/E history
with the fixed alternate kernel, not retrospectively fit a different
ρ per pair. The report separately contains each rival's autonomous
preparation and release under the same force schedules (their own
C/E endpoints need not match), a conditional continuation given the
Objectiva-generated C/E history, and the instantaneous competitor's
continuations under both exactly matched and approximately matched
onsets. These are different forecasting tasks and should not be
combined in one score. The instantaneous exactly matched continuation
is identical by construction. In the middle example, differences at
release plus one time unit are about ΔC=.01488645, ΔE=-.01095084.
The conditional rival's opposing signs in these examples narrow
this particular fixed ρ alternative; they do not certify rejection
of all possible ρ, kernels or higher-dimensional rivals.

The numbers are point arithmetic, not a validated integration or
a lower bound on experimental matching accuracy. RK4 uses the engine's
field without clipping, and Simpson convolution replay independently
checks the integral formula on sampled trajectories; a grid
refinement check is not an interval error certificate. No synthetic
search outcome is a real observation.

### Analytical route to exact reachability (separate formalization obligation)

Astra's rational tangent system at the middle equilibrium is

    J = [ -3/2  -9/4   3/2 ]
        [  0     -1    -2  ]
        [  1     -1    -1  ]
    b = (0,-1/2,0).

The exact determinant of [b,Jb,J²b] is 75/128, and det J=15/2.
Augment with a fourth state I'=λ-1, I(0)=0, so the linearization is
diag(J,0), with input (b,1). Its four-column controllability determinant
in this coordinate order is -1125/256, checked by rational arithmetic.
The endpoint derivative for smooth force variations v supported
strictly inside the common time interval [0,T] is

    v -> integral_0^T exp(J_aug (T-s)) b_aug v(s) ds.

The vectors in the kernel of its transpose would annihilate the
continuous function exp(J_aug (T-s)) b_aug at every interior s (by
testing with smooth bumps). Differentiation and the nonsingular
controllability matrix rule this out. Hence the endpoint derivative
is onto; four smooth variations with linearly independent endpoint
images can be chosen. The finite-dimensional endpoint map restricted
to their span is smooth near the equilibrium, since the unperturbed
path has a strict E>C gap and the vector field there is smooth.
The inverse function theorem then gives nearby exact endpoints,
including (C*,E*,A*+ε,I=0) for sufficiently small signed ε.
The variations vanish near the start and end; sufficiently small
coefficients keep force strictly positive and the path in the
interior region. Both histories can therefore have equal duration,
total force, exactly equal measured coordinates and different A.
This is a local analytical argument based on the usual smooth
ODE dependence and inverse function theorem, not an assertion that
the specific four sin² pulses realize exact endpoint equality.
No formal Lean existence theorem was built or promoted here.
Preserve the exact reachability argument as its own proposed
mathematical formalization, independent of empirical feasibility.

## 4. Prospective examination: four obligations, not one zero residual

Let n=(αC(1-C), -δE(1-E)), take unit direction n/||n|| and its
perpendicular. Use interior matched states with separated C/E
logistic-factor ratios and away from E=C. From prior shared draws
forecast the signed ΔA, n, onset derivatives, and entire release
path; do not infer ΔA from the release and then use it as a predictor.

1. Existence: the signed parallel component differs from zero beyond
   simultaneous measurement and matching uncertainty in the direction
   independently forecast. A zero-compatible estimate is inconclusive,
   not evidence for memory. A negative-control prediction of zero is
   assessed by prospective equivalence, not non-rejection of zero.
2. Direction: the orthogonal component is equivalent to zero under
   a registered margin and a resolved nonzero parallel component.
   Test across multiple states. A constant direction-ratio rival
   can match one state; the three positive fixtures have distinct
   C-to-negative-E ratios, approximately .5101, .7500, .9101. Count
   each rival's free calibrated parameters and prospectively challenge
   the whole joint pattern (at least free parameters +2 distinct
   states as a design heuristic, **not** an identification theorem).
3. Magnitude: the parallel component agrees quantitatively with the
   independent prediction ||n||ΔA including shared uncertainty.
   This tests the history kernel and linked coupling together.
4. Temporal evolution: forecast the subsequent C/E path and the
   nonhomogeneous latent evolution, with η fixed from the common
   draw, not from the release outcomes. Compare the joint prediction
   with the alternate kernels, instantaneous and complete mechanics
   models under common clocks, ruler, schedule and scoring. Retain
   the original five feature criteria jointly as agreed in 6.7h.

Neither one constraint nor one feature score suffices. Distinct
outcomes at matched C/E could reject instantaneous closure but
not all hidden memory. Test positive and zero cases, varied time
ordering, weighted-discrepancy differences, and independent
predictions at several states. All model laws, calibration draw
lineage, free parameters and equal-information conditional/autonomous
forecast contract must be frozen before empirical outcomes. A declared
rival matching the joint pattern remains observationally indistinguishable
under that design. A comprehensive parameterized matching and power
examination is still required before registration.

## 5. Matching, measurement and error

If two cube starts have mismatches dC,dE under equal force, subtract
at the first observable state and second latent state. Exact
mean-value bounds (not merely a first-order approximation) on the
remaining components are

    |m_C| ≤ (α+γ)|dC| + γ|dE|
    |m_E| ≤ (βλ+δ)|dE|.

These follow from |1-2C|, |1-2E|, C,E,A,1-A ≤ 1. The bound
is deliberately conservative. For the instantaneous closure, the
map 1-(E-C)_+ is 2-Lipschitz in the infinity norm. Consequently a
cube-state field Lipschitz bound is
L=max(1.5α+2γ, βλ+1.5δ); exact initial mismatch grows by at most
exp(Lt) before any fixed time (cap coordinate differences by one).
Near unstable states small mismatches can grow. The report evaluates
this sensitivity on point differences; it does not certify their
initial values.

A finite-difference contrast is not an instantaneous derivative.
For the full cube field at constant λ, an infinity-norm Lipschitz
bound is L_full=max(1.25α+2γ,βλ+1.25δ,3η) and a speed bound is
M=max(α/4+γ,βλ+δ/4,η). For each exact path, a forward secant over
h differs from the onset derivative by at most L_full M h/2;
subtracting two paths gives L_full M h. This may vastly exceed the
signal. Report the point secant and its discrepancy alongside
the conservative bound; neither establishes usable measurement
precision. Ruler uncertainty, shared noise, finite precision,
cadence, population support and block-level simultaneous inference
from Steps 6.7e–g are separate and must be resolved. No per-block
conditioning change, tolerance reduction, or new test statistic is
adopted. Derive a prospective matching tolerance from these errors
relative to the independently forecast effect size, and account for
amplification over each horizon.

Matching and histories must be fixed without inspecting release
derivatives; score all assigned pairs and explicitly preserve unmatched,
censored, unresolved and missing cases. Check other plausible
covariates (confidence, entropy, representation norm and time).
Measurement coverage, calibrated rates and uncertainty, empirical
attainability, rival calibration and feasible n are unestablished.
The three architectural tracks remain; a frozen decoder head alone
need not represent Ambiture. No model training or collection is
authorized by this construction. All earlier negative evidence,
qualification gates and reports remain unchanged.

## 6. Reproduction

```sh
python -m experiments.claim005_ambiture
python -m unittest tests.test_claim005_ambiture
```

[Script](../experiments/claim005_ambiture.py) and
[full synthetic report](../experiments/claim005_ambiture_report.json).
The report is POINT_ONLY / design-only: no empirical scoring,
eligibility, sample size or conclusion. Independent examination
and maintainer acceptance required.
