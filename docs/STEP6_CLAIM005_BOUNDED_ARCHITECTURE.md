# Step 6.7g — Bounded architecture and representational capacity

**Design and artificial arithmetic only.** Accepted baseline
`96bd082189d676020286995c16bd447ee6599bde` (PRs #322 and #321);
[Step 6.7f](STEP6_CLAIM005_REFINEMENT.md) passed its corrective examination
at `69274182ac7dbe12b23aa22125025d0b86c4353d`, Lean run
[52422038957](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52422038957).
Claude:R39-03–05 and Astra:S6.7g-01/02 motivate this construction.
No actual encoder, prompt sample, float32 certificate, data collection,
sample size, statistical method or architecture is registered. CLAIM-005
remains PROPOSED. The trainer, gate, ODE, historical evidence and execution
lock are unchanged.

## 1. Three distinct tracks, one question

| Candidate | Purpose | Preserved limitation |
| --- | --- | --- |
| Frozen contextual features and trainable untied linear head | Precision, force qualification, measurement and mechanics controls | Stationary convex objective cannot support two isolated strict local minima |
| Frozen input features and projected trainable nonlinear residual head | Explore expressive dynamics with uniform support caps | Nonconvexity permits but does not prove attractors; projection adds mechanics |
| Original fully trainable decoder | Less restricted contextual and dynamical examination | No useful population-wide displacement certificate yet |

A study with one frozen encoder generalizes at most across independently
prepared **heads on that encoder**. A block is one independent preparation
and its cloned histories and doses. Tokens, prompts and timepoints within a
block are not additional independent samples. The mean residual remains
`D_h(u)-u K` across independent blocks, with K pooling unit-dose histories
inside the block; both equivalence tolerances are unchanged. No switch to
a conditional-mean null or pass fraction. Do not pool architectures or
select one based on favorable outcomes. Encoder-level and architecture-level
replication are separate obligations, as is eventual human research with
its own measurement validation, ethics and authorization.

The linear track may qualify only as a measurement instrument and control.
The nonlinear track is a candidate, not a representability theorem or a
replacement for the original. All three may fail.

## 2. Frozen feature frame and uniform support (R39-05)

Let x=(phi,1) include bias. Freeze the represented features, use an untied
multiclass output head W, matched stateless SGD and the ordinary plus
u times withdrawal mean CE objective. For p the class probabilities and
y the one-hot target,

    gradient CE = (p - y) x^T
    W_u - W_sham = -lr u mean_i [(p_i - y_i) x_i^T].

This is exact in real arithmetic. For designated class pair a,b,
|(e_a-e_b)^T(p-y)| <= 2. Set once over the complete frame

    H = max |x_i . x_j|, i in train roster, j in probe roster
    |delta(z_a-z_b)| <= 2 lr u H.

H <= max |phi_i . phi_j|+1, and can be tighter due to the bias term.
Averaging cannot increase this bound. It holds for every head, history,
label and order on the same frame. An unregistered prompt, evolving
feature, dropout, tied embedding, unmatched weights or optimizer memory
invalidates the stated contract. Select the encoder independently
before outcomes, not for favorable H after inspection.

[The design helper](../experiments/claim005_bounded_architecture.py)
binds a supplied encoder digest, complete disjoint prompt rosters and
exact represented augmented vectors into a frame digest. It computes H
by exact rational inner products. This is not authentication of an
actual encoder replay. Future registration must pin the tokenizer,
weights, prompt contents, representations and all possible rehearsal
prompts, recompute the full feature frame and certify the finite-precision
paths. No actual encoder or prompt sample has been selected here.

For pair probability r=sigmoid(z_a-z_b), a logit gap g implies
|delta r| <= g/4 and |delta log r| <= g. The absolute and multiplicative
bounds also hold for a common fixed mean of probe-pair probabilities.
Separate full-vocabulary answer-mass, rival and reference checks remain
necessary.

For the same affine ruler E=(r-a)/(b-a), suppose every relevant true
normalized endpoint lies in [L,1], span b-a >= S, and 0<=a<=a_max.
Then the rate magnitude satisfies both

    |D_h(u)| <= log(1+(g/4)/(S L))/dt
    |D_h(u)| <= g (1+a_max/(S L))/dt.

The second follows from the log-r derivative of log(r-a):
r/(r-a) <= 1+a_max/(S L) along the monotone segment between the two
log-mean readouts. With a=0 this second bound needs no floor, but the
protocol's floor remains. Take the smaller bound in exact arithmetic.
For hypothetical whole-branch numerical raw error e, use only the
first formula with min(1,g/4+2e); no claim that e is certified here.
The residual radius is bounded by B(u)+u B(1) and the previous box
support independently, where B is the rate bound. Pooled rates, paired
history differences and direct C isolation need their own gate-wide
audit (the same B and raw-gap bounds are available).

**The floor and span are population-wide premises.** A finite cohort
with no floor failures does not establish those premises for the
population. Never silently discard failed, missing, or invalid readings
to assert a narrower unconditional support. A prospective support proof
or conservative accounting for undefined outcomes is still required.
The POINT_ONLY ceiling and fail-closed gate remain unchanged. Numerical
error is distinct from statistical measurement uncertainty.

## 3. Bounded nonlinear alternative

Astra's additional track motivates the candidate

    z = W x + V tanh(U x).

Fix ||x||^2<=B^2, hidden width m and Frobenius norm bounds U_max,V_max
and W_max. Initialize inside the balls. Each matched stateless CE
update is followed by separate Euclidean projection of W,U,V onto the
same fixed balls. These are global caps, not per-block observed maxima.
Projection is part of the candidate's mechanics, not evidence of
Objectiva invariance.

Set H2=min(m,U_max^2 B^2). Since |tanh'|<=1 and the one-hot CE class
error norm is at most sqrt(2),

    ||tanh(Ux)||^2 <= H2
    ||grad_W||_F <= sqrt(2) B
    ||grad_V||_F <= sqrt(2 H2)
    ||grad_U||_F <= sqrt(2) V_max B.

Averaging preserves the gradient bounds. Projection onto each
Euclidean ball is nonexpansive, so the matched differences of the
three tensors are at most lr*u times those bounds. The logit difference
splits into the W difference times B; the V difference times sqrt(H2);
and V_max times B times the U difference. Multiplying by sqrt(2) for
the pair contrast gives

    |delta(z_a-z_b)| <= 2 lr u (B^2 + H2 + V_max^2 B^2).

The same ruler transformation applies. This is not a proof that the
architecture can realize the five ODE predictions. The fixed caps
must permit measurable response, the stream and nonlinear interactions
must be understood, and a complete mechanics comparator must include
projections, optimizer, feedback and schedule. Projection and tanh
may induce or suppress effects. A microfixture checks this arithmetic
on artificial arrays; no nonlinear trainer has been authorized or built
for collection. Numerical projection and gradient error remain open.

## 4. Capacity, controls and exact mechanics null (R39-03/04)

For fixed examples and nonnegative dose the linear CE objective is convex
in W. It cannot have two isolated strict local minima with distinct
basins. This does not exclude nonunique minimizers, unbounded minimizing
sequences, finite transients, stochastic paths or changing data.
A feedback-dependent stream is not the same stationary objective.

The complete CE reference recomputes all ordinary and withdrawal
gradients at the recorded starting head, not an approximate rate model.
Open-stream forecasting needs the frozen example schedule. Closed-stream
forecasting must implement exactly the defined rehearsal policy, label
sampling, ties, resets, and randomness law. If actual future inputs or
weights are unobserved, both candidate and rival get the same legitimate
information and uncertainty. A replay with observed inputs is arithmetic
verification, not independently held-out prediction. Do not feed target
outcomes to the rival or candidate. Exact mechanics may win or tie; no
superiority is then established. This comparator is required before
registration, not adopted as an empirical predictive pipeline here.

Artificial examinations:

- **Astra:S6.7g-01:** logistic response with h=0.29,0.30,0.31 and
  logit shift -0.002u yields pooled conversion 0.1400419754736992.
  All 27 pointwise history/dose cells satisfy tolerance; the u=16
  maximum residual is 0.0418230. No statistical gate pass is inferred.
  Even successful statistical force qualification is instrument-only
  and has no independent evidentiary weight toward CLAIM-005.
- **Geometry:** augmented inner products 0,1,2 yield zero (up to
  reference arithmetic rounding), half and full logit displacement.
  Coupling or independence can be produced by ordinary geometry.
- **Feedback:** in a two-class toy, u=0, ordinary CE trains on the
  current argmax. Positive initial pair logit s increases by
  2 lr (1-sigmoid(s)); it cannot have a finite positive limit,
  so the pair readout tends to one. For negative s the symmetric
  argument yields zero. With a fixed class-0 stream both tend
  toward one. The 100-step arithmetic replay illustrates distinct
  readout limits caused by generic feedback, not finite parameter
  equilibria, positive-force bistability or the Objectiva equations.

Prospective controls, all required as applicable before execution:

| Control | Purpose |
| --- | --- |
| Complete CE reference with identical open/closed policy and randomness | Test explanation by training mechanics alone |
| Frozen random-feature encoder, seed chosen before outcomes | Separate contextual structure from arbitrary geometry |
| Orthogonal and overlapping augmented readouts | Detect geometric artifacts |
| Stationary convexity and explicit feedback analysis | Expose unrepresentable or artificially induced dynamics |
| Prospectively fixed extended horizons | Distinguish transients from persistent behavior |
| Learning-rate and fixed-clock rescaling | Expose optimizer-generated scaling laws |
| Separate nonlinear and original decoder replication | Test architectural transport without pooling |

Only the first-update, geometry and toy feedback arithmetic are exercised
here. Actual context probes, random encoder, full forecast, long horizons,
clock and cross-architecture tests remain unexecuted. Before choosing
either bounded instrument, examine the capacity for each of the five
predictions, including unfavorable cases: bistability, history, kicks,
critical slowing and the deadline. The near-gone square-root passage law
concerns alpha<=gamma in its prescribed scope, not the app defaults.
Independent instruments, latent-A uncertainty, calibration, and
competitive held-out performance remain required.

## 5. Conditional sensitivity, not a sample allocation

The report uses artificial augmented H=B^2=5/4, m=2,
U_max=V_max=1/2, lr=.001 or .01, a_max=.10, S=.25, L=.05,
dt=.01, and prior selection multiplicity solely for comparison.
The values below are for lr=.001 and hypothetical zero numerical error.

| Dose | Prior box radius | Linear radius | Nonlinear radius |
| --- | ---: | ---: | ---: |
| 0.3 | 359.488 | 1.350 | 2.025 |
| 1.4 | 579.175 | 6.300 | 9.450 |
| 4 | 1198.293 | 18.000 | 27.000 |
| 16 | 4793.172 | 72.000 | 108.000 |

At u=.3 the prior empirical-Bernstein range-only component with absolute
.05 margin and these conservative radii would require about 1437/2155
blocks even at zero variance. A hypothetical per-branch raw error
.00001 raises those to 3358/4889; no error certificate is supplied.
The non-adopted all-zero product example with hypothetical kappa_lower=1
and the relative margin gives ideal 477/717 blocks. These are arithmetic
comparisons for invented settings, not actual power, n recommendations,
or lower bounds for every statistical procedure. Force conversion may
be far smaller, real norms larger and measurement noise substantial.
The final multiplicity, relative margin, gate-wide variance and
joint coverage remain unestablished.

Replay design arithmetic:

```sh
python -m experiments.claim005_bounded_architecture
python -m unittest tests.test_claim005_bounded_architecture
```

## 6. Outstanding obligations

1. Independent examination of both conditional bounds, frame, numerical
   domain, convexity and synthetic controls.
2. Prospectively freeze actual encoders, complete prompts and preparation
   population; authenticate replay, derive usable finite-precision and
   population support, and preserve failure accounting.
3. Establish five-feature representational adequacy and exact open/closed
   mechanics forecasts under equal information. Review nonlinear design
   before building a collector; retain original decoder.
4. Construct simultaneous measurement coverage and feasible gate-wide
   power/resource analysis. Measure noise only under separately
   authorized qualification. Then register method, n, family and allocation.
5. Obtain independent examination and separate execution authorization,
   or preserve a conclusion of infeasibility.

R36-07 remains open. No empirical, canonical or originality conclusion
follows. No historical report or accepted trainer has been changed.
