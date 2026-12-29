# Step 6.7h — Feedback controls and joint predictive relationships

**Design and synthetic arithmetic only.** Accepted baseline
`9714c434f6020d80d8891500e03dfbdbf4764c65` (PRs #324 and #323).
[Step 6.7g](STEP6_CLAIM005_BOUNDED_ARCHITECTURE.md) was independently
approved at `11cc8d5210b1cf09945837d63ea0159464c774bb`, Lean run
[52494078123](https://github.com/ConnoteFathom/The-Objectiva/actions/runs/52494078123).
This preserves Astra:S6.7g-03–05 and Claude:R40-03/04 as prospective
controls and qualifications. No empirical execution, estimator,
population, sample count, statistical method, learning rate or
architecture has been registered. CLAIM-005 remains PROPOSED.

## 1. Positive-force feedback can manufacture bistability

Astra:S6.7g-03 gives an ordinary two-class CE learning mechanism with
pair-logit s, probability p=sigmoid(s), ordinary target current argmax,
withdrawal target class 1, and matched stateless SGD. In the symmetric
scalar head (s/2,-s/2), Frobenius projection is equivalent to clipping s
at a fixed symmetric radius. With class 0 winning ties,

    s_next = clip(s + 2 lr (1{s>=0}-(1+u)p), -R, R).

For 0<u<1, the positive branch has fixed point log(1/u) if below R.
The negative branch moves toward -R, and with the tested lr=.1 the
positive branch attracts nearby positive starts. Above u=1 the
positive-branch increment is strictly negative everywhere on [0,R],
so the tested positive starts eventually cross zero; both branches
then approach -R. At equality do not assert another strict regime.
The recurrence is a feedback-dependent objective, not gradient descent
on one fixed convex objective. These are artificial arithmetic
controls, not measured trajectories.

The [reproducible controls](../experiments/claim005_feedback_controls.py)
retain the original 1,000-update example:

| Dose | Start s | Final s (R=2) | Final probability |
| --- | ---: | ---: | ---: |
| 0.5 | 0.02 | 0.693147 | 0.666667 |
| 0.5 | -0.02 | -2 | 0.119203 |
| 1.5 | 0.02 | -2 | 0.119203 |
| 1.5 | -0.02 | -2 | 0.119203 |

We additionally vary projection radius (.4,2,3); with R=.4 the
positive destination at dose .5 is projection-limited. With feedback
removed and a fixed class-0 ordinary target, both starts at dose .5
move to the same positive equilibrium (or the limiting projection
boundary). At dose .5, R=2, apply a prespecified kick at update 500:
logit shifts 0 and -.1 recover the positive destination; -1 crosses
the feedback boundary and leads to -2. These are logit kicks, not
measurements of the Objectiva's E kick from exact Asis.

The same mechanism is available on the invariant subspace U=V=0 of
the proposed residual head: grad_U contains V, grad_V contains
tanh(Ux), and both vanish. The W projection preserves the symmetric
head in the scalar fixture. No transverse stability is inferred.
Prospectively require a nonlinear-branch ablation and feedback-removal
control. Neither positive-force bistability nor kick dependence alone
distinguishes the Objectiva from a generic rehearsal policy.

## 2. Smooth feedback can manufacture critical slowing

Astra:S6.7g-04 uses a detached soft target q(s)=sigmoid(2s) at each
update, with class-1 withdrawal. The deterministic *expected* CE
recurrence, not a claim about arbitrary stochastic self-training, is

    s_next = s + 2 lr [sigmoid(2s) - (1+u)sigmoid(s)].

For x=exp(s), divide the bracket by sigmoid(s)>0. The equilibrium
condition is u=f(s)=(x-1)/(1+x^2), with a nondegenerate maximum at

    x_c = 1+sqrt(2)
    s_c = log(x_c)
    u_c = (sqrt(2)-1)/2
    p_c = 1/sqrt(2).

The x derivative is (1+2x-x^2)/(1+x^2)^2. At x_c the s second
derivative is -2 sqrt(2) x_c^2/(1+x_c^2)^2. Writing
a=-f''(s_c)/2 and b=2 lr p_c, the leading local fold recurrence
for y=s-s_c and eps=u-u_c>0 has increment -b(eps+a y^2).
Separating the corresponding leading continuous normal form gives
the local passage coefficient pi/(b sqrt(a)) in **updates**, or
times the independently fixed update clock in time units. This is
a local asymptotic approximation corroborated numerically, not a new
Lean theorem or rigorous discrete asymptotic proof.

For stable arithmetic use the identity

    u_c - f(s) = u_c (x-x_c)^2/(1+x^2).

Supply eps directly rather than subtracting rounded rates. With lr=.1,
fixed entry s_c+.3 and exit s_c-.3, the leading coefficient is
52.8350800118 updates times sqrt(excess). Preserve the exact finite
horizon and censor unresolved passages; no sample omission.

| Excess | Passage updates | Updates times sqrt(excess) |
| ---: | ---: | ---: |
| 1e-4 | 5025 | 50.250 |
| 1e-6 | 52577 | 52.577 |
| 1e-8 | 528093 | 52.8093 |
| 1e-10 | 5283251 | 52.83251 |

Astra reported 5283252 for the last case using their evaluation of
the recurrence. We preserve the one-update difference: the identity
above avoids subtractive cancellation in the tiny excess, and neither
binary64 calculation is a certified continuous or exact discrete
event time. The shared limiting scale is unaffected. The first three
counts reproduce exactly.

The square-root exponent is therefore not discriminating on its own.
The two mechanisms need not share equilibrium geometry. For illustration
only, suppose both models use a fixed identity readout and compare at
the same ratio of each model's force to its own fold threshold:

| Dose / own fold threshold | ODE upper root (alpha<=gamma) | Smooth-feedback upper readout |
| ---: | ---: | ---: |
| .25 | .933013 | .947910 |
| .5 | .853553 | .893459 |
| .9 | .658114 | .782319 |
| 1 | .500000 | .707107 |

For the ODE, this is v=(1+sqrt(1-ratio))/2. For feedback, solve
u x^2-x+(1+u)=0, choose the larger positive root, then read p=x/(1+x);
at equality both roots coalesce. The comparison is *not* a fitted
mapping from E to p; it fixes the identity ruler to illustrate a
difference in predictions. Unknown mappings, parameter uncertainty and
other feedback policies could destroy the distinction. Neither exact
threshold nor exponent alone proves empirical identifiability, and a
one-dimensional toy is not a complete C/E comparator. It is an
adversarial mechanism control. Include the actual instrument's exact
mechanics and equal-information multidimensional rivals before an
empirical comparison.

## 3. Test relationships, not independent signatures

Retain all five feature criteria, assignments, pass bars, calibration
and confirmation/replication split in the
[accepted protocol](STEP6_CLAIM005_PROTOCOL.md#6-rival-predictions-and-the-pass-bar).
Do not invent a new claim status from these controls.

For one common positive calibration draw let q=alpha/(alpha+gamma),
D=delta/kappa in raw dose units (beta normalized to one, lambda=kappa*u).
The verified threshold gives

    u_c = D f(q)
    f(q) = q(1-q) if alpha>gamma, else 1/4.

The same draw links the following quantitative predictions:

| Feature | Shared quantitative obligation | Qualification |
| --- | --- | --- |
| F1 | Transition location prospectively at u_c; strict supercritical return | Existence and every-path model result for positive C; finite observation windows are not limits |
| F2 | delta v(1-v)=kappa*u, stable upper root at 0<u<u_c; observed root scored separately | Largest root and stability require strict subcritical force; Eclipse only in predicted eligible regime |
| F3 | Sufficient kick bound E_k<q from exact Asis at positive force | Not a necessary threshold or a claim all larger kicks relapse; near-Asis uncertain starts require separate qualification |
| F4 | Fold readout E=.5 and conditional fold passage for alpha<=gamma; different restoration branch | Reduced scalar approximation is not a full trajectory theorem; full ODE/latent-A and C-floor eligibility needed |
| F5 | Strict high-force threshold u>D; conservative deadline log(E0/eps)/(kappa*u-delta) with nonnegative numerator | Common uncertainty over start/rates; never count initially satisfied tolerance as dynamic reduction |

Thus the ratio of the F5 force boundary to F1 critical force is
1/f(q). For the fold branch it is 4; for restoration dominance it
is 1/[q(1-q)]. The same q limits sufficient kicks. The upper-root
curve, passage location and distinct branches are other links. The
conditional reduced scalar equation E'=-delta E((E-.5)^2+sigma^2),
sigma^2=kappa(u-u_c)/delta, gives leading local reduced coefficient
2*pi/sqrt(delta*kappa) in fixed time units. This follows by approximating
E by .5 near the scalar bottleneck. The full system need not follow
A=1-E; existing full-path comparison bounds and numerical forecasting
remain separate. Never treat this reduced coefficient as a verified
full-system or empirical asymptotic equality.

The design helper calculates these relations **for each common draw**.
Its artificial profiles use alpha,gamma=(1,3) and (3,1), delta=4,
eta=kappa=1, and an initial state (.01,.6,.4). Their raw thresholds
are 1 and 3/4, and their sufficient kick bounds 1/4 and 3/4. Mixing
the marginal threshold 1 with the marginal kick bound 3/4 selects
a pair not present in either draw. This is a simple demonstration of
why independently assembling the most favorable feature predictions is
incorrect. The point-only digest binds inputs, member IDs and draw
identities for these relations, not fit authenticity, confidence
coverage or empirical forecasts. The prospective intervention of dose
.9 is strictly supercritical for just one of the two draws and is
not unconditionally qualified. Strict comparisons use exact rational
representations; deadline/root/coefficient values are display arithmetic.
The bound in F5 must still use the reconciled onset artifact and
conservative planner, not a single illustrative point value.

### Prospective joint comparison contract

1. Freeze physically meaningful independent force units and one model
   calibration distribution (including latent A, prepared starts,
   ruler and nuisance parameters). Each model's draw lineage propagates
   across *all* assigned histories, interventions, kick arms, dose bins,
   branches and clocks. Do not re-estimate threshold, exponent, root,
   clock or dose conversion from held-out outcomes.
2. Freeze identical intervention rosters, assigned blocks, readouts
   and labeling/scoring rules for all comparable models. Include
   near-critical trajectories, early and late trajectories under both
   branches, perturbations, same-dose matched starts, high-force
   deadline arms, feedback removal, projection radius and nonlinear
   ablation controls. Use a fixed independent clock for each
   preregistered learning-rate regime. Compare held-out quantitative
   threshold location, root, time and trajectory rather than a shared
   exponent in isolation. Keep missing and censored observations.
3. The actual architecture's complete deterministic or probabilistic
   mechanics, with identical schedules and uncertainty, is mandatory.
   Hard and smooth rehearsal controls are competing mechanisms, not
   substitutes for a complete predictive model on both measured
   coordinates. Use complete rivals only where their readout and
   intervention contracts are defined, otherwise record that a
   comparison is ineligible; never invent missing competitor
   predictions. Retain AR, relaxation and other accepted baselines.
4. Use the existing registered-design trajectory/endpoint/time
   comparative gate, paired event scoring and feature-specific
   conjunctions; no new scalar score that averages away a failed
   feature. Forecasts must be frozen before opening outcomes.
   The independent block remains the unit; equality/ties and no
   improvement remain NOT_ESTABLISHED. A future additional joint
   predictive score would require separate review, proper scoring and
   prospective multiplicity control; none is adopted here.
5. The four epistemic lanes and all negative outcomes remain separate.
   A signature can be consistent with multiple mechanisms; joint
   comparative success may narrow alternatives on this defined
   instrument but does not establish uniqueness, consciousness,
   human transfer or originality.

This step is an executable relation and counterexample examination,
not a full fitted competitor or completed registry.

## 4. R40-03/04 — Capacity and cost must be designed together

Claude withdraws the 640–3400 block illustration from review 39.
With relative margin, the rough ideal product sensitivity
20*rho*10.7, rho=42–224, is about 8988–47936 before noise. This is
not an empirical n, lower bound for every method or guarantee of
feasibility. The exceptionally small artificial frame in Step 6.7g
is not representative. The absent-anchor ceiling should be justified
independently (smaller a_max reduces the ruler factor), not optimized
post-outcome. Frame selection must be outcome-blind and the full
frame recorded before outcomes.

For each probe the helper reports signed mean augmented inner product
over H and its absolute value for the complete artificial train roster.
In a sample frame the products +5 and -5 cancel, yielding mean/H=0
despite population cap H=5. This is only a geometric diagnostic; CE
class-error weights and actual fixed batch compositions change the
signal. It is not a lower bound on kappa or an estimate of power.
Report geometry per prospectively fixed withdrawal batch/probe before
registration and audit weights and uncertainty in the actual design.

For nonlinear residual head, at preactivation cap M=U_max B,
the maximal scalar relative departure tanh from linear at the
edge is 1-tanh(M)/M (for M>0). This is about 7.6%, 23.8%, 51.8%,
66.8% for M=.5,1,2,3. The report pairs this diagnostic with larger
conditional bounds. It does not measure the percentage of the
entire output that is nonlinear: W and V and feature direction may
alter relative contributions. Neither large departure nor small cap
proves the required attractors. Select caps prospectively for
representational adequacy, not a small sample count. Include projection
frequency, feedback removal and branch ablation; no architecture
currently has demonstrated adequate empirical power.

## 5. S6.7g-05 — Numerical floor is required on computed quantities

For a shared ruler with span >=S, if exact normalized endpoint
bounds are [l,h] and whole-branch raw numerical error <=e, then computed
normalized endpoints are within [l-e/S,h+e/S]. The registered L and
unit-scale upper endpoint are established by this particular sufficient
certificate only if l-e/S>=L and h+e/S<=1. Otherwise the helper returns
INCONCLUSIVE, preserving the assigned record. It does not drop
observations or lower the registered floor. Passing this conditional
domain check is still POINT_ONLY; measurement uncertainty and entire
population support are separate.

Astra's identity-ruler example has exact endpoints .05, e=.00001:
the computed pair .05001,.04999 violates L=.05. Using .05 as if it
bounded the computed endpoints gives 0.0399920021, below actual
log contrast 0.0400000005. Using .04999 in the arithmetic cap
would enclose it, but **is not adoption of a lower registered floor**.
The prospective exact lower margin for that L and e is .05001; the
upper domain needs its own margin. A joint numerical/measurement
certificate must cover all actual log arguments and population
failure accounting. No finite-precision certificate is made here.

## 6. Reproduction and next obligations

```sh
python -m experiments.claim005_feedback_controls
python -m unittest tests.test_claim005_feedback_controls
```

Preserve earlier reports, original decoder, bounded candidates and
existing execution guard. Before actual instrument construction and
registration, independently review the feedback counterexamples and
joint relations, define actual open/closed policy and complete rivals,
investigate population-wide domain and feature/float32 certificates,
capacity and measurable power. R36-07 remains open. No empirical
execution, statistical method or n is authorized.
