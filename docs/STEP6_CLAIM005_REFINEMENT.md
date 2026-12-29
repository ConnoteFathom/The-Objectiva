# Step 6.7f — One-update displacement and statistical refinement

**Proposed, EXPOSED, construction only.** Accepted baseline:
`1f42bc9959088cbd87c8e53c5b94c5d2f5bbb65f` (PRs #320 and #319).
All three independent seats approved [Step 6.7e](STEP6_CLAIM005_FEASIBILITY.md).
Claude:R36-07 remains open. This proposal preserves the mean-residual
estimand, absolute and relative tolerances, selection/verification
separation, original gate and collection lock. No sample size is
registered. No actual experimental model was initialized, trained or
evaluated; optional checks use only tiny arithmetic microfixtures.

## 1. R37-02 — Complete shared-ruler contrast

At fixed absent anchor a, the span cancels in the zero-sum contrast.
Since log(r-a) is increasing in r, the lower curve selects the lower
raw endpoint for each positive coefficient and the upper endpoint for
each negative coefficient. The upper curve reverses these choices.
The whole contrast curve is then

`F(a) = sum_j c_j log(r_j-a)`.

For each anchor cell [x,y], let m=(x+y)/2 and h=(y-x)/2.
The rational derivatives are

`F'(a) = -sum_j c_j/(r_j-a)`,
`F''(a) = -sum_j c_j/(r_j-a)^2`.

Bound each signed second-derivative term by its endpoint values and
sum the intervals to bound |F''| by M. Taylor's theorem encloses the
entire cell by F(m) +/- (|F'(m)|h+Mh^2/2). The midpoint contrast uses
the exact rational log series from Step 6.7e, retaining cancellation
across all terms. Union the cells, divide by dt, and intersect with
the previously valid eight-subdivision enclosure. Neither samples
nor the intersection remove a feasible value. The helper rejects
a floor or unit violation anywhere in the supplied joint rectangle.
The extrema witnessed at midpoints and anchor endpoints provide
conservative upper bounds on the excess of the outer enclosure over
the true fixed-raw-endpoint extrema; this is not an exact extrema
solver. No actual measurement coverage is asserted.

Reproduction of Claude's synthetic setup with the previous 1,024-block
anchor rectangle, nominal E, raw r(u)=0.1+0.8 E exp(-u dt), and
three matched histories. Values below are upper bounds on the residual;
the report additionally records lower bounds and enclosing excess.

| Nominal E | Dose | Old (8 cells) | New (32 cells) | New upper excess at most |
| --- | ---: | ---: | ---: | ---: |
| 0.30 | 0.3 | 0.025451 | 0.000217 | 0.000054 |
| 0.30 | 1.4 | 0.090587 | 0.001523 | 0.000360 |
| 0.30 | 4 | 0.312716 | 0.026036 | 0.000753 |
| 0.75 | 0.3 | 0.007576 | 0.000089 | 0.000005 |
| 0.75 | 1.4 | 0.026930 | 0.000343 | 0.000014 |
| 0.75 | 4 | 0.092626 | 0.007151 | 0.000030 |

The exact report uses outward arithmetic endpoints; the display is
rounded. In these fixtures the excessive ruler slack is substantially
reduced. This is not a qualification result, even when the interval
lies below an absolute tolerance. Relative equivalence, raw readout
uncertainty and simultaneous inferential coverage remain outstanding.

## 2. R37-05 — Conditional one-update mathematical bound

For the pinned decoder, the stateless real-arithmetic matched SGD
step uses ordinary and withdrawal loss gradients g0 and g1 at the
same prepared weights theta:

`theta_sham = theta - lr*g0`,
`theta_dose = theta - lr*(g0+u*g1)`.

Hence tensor displacement is bounded by lr*u*||g1||_F, and norms of
both updated tensors by ||theta||_F+lr*(||g0||_F+u||g1||_F).
These are construction-based conditional inequalities, not estimates
from observed dose outcomes. All tensor names and dimensions match
the tied-output two-layer decoder. The implementation propagates
bounds on per-token Euclidean vector norms and differences through
the actual architecture, at every sequence position, uniformly over
the causal mask. For linear projection the difference satisfies
D_y <= D_x M_W + M_x D_W + D_b with M upper norm and D upper
difference. Matrix Frobenius norms upper-bound spectral norms.

- Token and position embeddings contribute their row bounds, each
  no greater than its tensor Frobenius norm.
- Layer normalization z=(x-mean(x))/sqrt(var(x)+epsilon) satisfies
  ||z|| <= sqrt(width). Its Jacobian has operator norm at most
  1/sqrt(epsilon) (the centered projection and its rank-one radial
  correction have singular values at most one). With learned gains
  and biases, bound gain operator norm by Frobenius and account for
  both input and gain/bias displacement.
- Each head's Q, K and V row norms are bounded by the joint
  projection row norm. For two score vectors the infinity-norm
  displacement is at most 2 M_QKV D_QKV / sqrt(head dimension).
  The softmax Jacobian has infinity-to-one norm at most one:
  sum_i p_i |v_i - sum_j p_j v_j| <= sqrt(Var_p(v)) <= ||v||_infinity.
  Thus the attention-weight difference in L1 is bounded by score
  displacement. A weighted value average is bounded by the maximum
  value-row norm, and its difference by value displacement plus the
  weight displacement times that maximum. Masked positions are
  excluded identically in the two branches. Concatenation costs a
  factor sqrt(head count).
- Tanh GELU is bounded in magnitude by its input. Writing
  t=k(x+a x^3) with positive k and a gives |x t'|<=3|t|.
  Since |t| sech^2(t)<=1, |GELU'(x)|<=1+3/2=5/2.
  This is a deliberately conservative global derivative cap.
- Residual additions sum differences; final layer normalization
  has the same bound. The tied output token matrix contributes
  both through embedding and through the last dot product.
- The conditional pair probability equals sigmoid(z_pos-z_neg),
  whose derivative is bounded by 1/4. The gap of the two logits
  has difference at most sqrt(2) times their vector's L2
  difference. Bound the final raw probability displacement by
  the smaller of 1 and sqrt(2) D_logits/4.

To obtain gradient caps without training, for fixed magnitude
envelopes the logit difference recurrence is homogeneous linear in
tensor displacement. Perturb a single tensor in an arbitrary
unit-Frobenius direction, let the displacement tend to zero, and use
its coefficient as a bound on that tensor's directional logit
derivative. The CE derivative with respect to logits is
softmax-minus-one-hot, whose L2 norm is at most sqrt(2). Cauchy-Schwarz
bounds the directional CE derivative, hence the tensor gradient's
Frobenius norm. A mean over any prescribed batch retains the bound.
Both loss terms use this construction. Alternatively explicitly
supplied gradient caps can be used only conditional on their
independent justification; they are not inferred by this helper.

Arithmetic uses rational nonnegative norm bounds and integer
square-root ceilings (12 decimal places). This is a proof-oriented
real-arithmetic calculation plus tiny float64 numerical checks,
**not** a verified bound on finite-precision NumPy or on actual
prepared model weights.

### Feasibility result — not a support certificate

In the full 72-vocabulary, width-64, two-layer, four-head architecture,
consider a hypothetical pre-step norm envelope of gain-vector caps
8, bias-vector caps 0.5 and matrix caps 3, at lr=0.001. The derived
raw gap bound saturates at **1** at doses 0.3, 1, 4 and 16.
This envelope is illustrative; it is not established for the
planned prepared-weight population. An artificial envelope where
every tensor has Frobenius cap 0.01 gives a much smaller bound
(about 0.00000404 at u=0.3). It cannot be assumed of the instrument
or achieved by modifying training just to obtain power.

The useful displacement cap would have to hold for *every* relevant
assigned block, not just the observed prepared states that happen
to have small gradients. In particular the Gaussian initialization
has no stated deterministic small-norm population cap. Conditioned
individual block bounds must not be treated as a common unconditional
support or as evidence of independence or conditional mean equivalence.
Any different population/design (including clipping) would require
an explicitly justified new proposal and comparative mechanics analysis.
A separately validated float32 error enclosure would also be required
to transfer a real-arithmetic bound to actual measurement records.

For a hypothetical 10,000-block ideal absolute-tolerance calculation,
u=0.3 would require a raw gap cap about 0.00541 using the existing
support conversion and tail allocation. With lower conversion
bounds 1 and 0.5, the relative tolerance reduces this to about
0.00301 and 0.00142 respectively. These are sensitivities, not
measurements or sample recommendations. **R36-07 remains unresolved.**
Local derivative or interval bounds that exploit actual certified
prepared states and the shared gradient direction are a possible
future refinement; they would still need a valid population-level
inferential argument and numeric coverage.

## 3. R37-03/04 and Astra's relative-margin finding

For the previously explored fixed-null factor F, a fixed fractional
stake w in (0,1] yields factor 1-w+wF, still nonnegative and of
expectation at most one under the same independent-block null.
The product has expectation at most one; a prespecified equal-weight
mixture of these products also has expectation at most one.
The helper uses exact rational products and conservative interval
endpoints. It cannot establish independence, support or measurement
coverage. No bet fraction, mixture, multiplicity reduction or changed
test is adopted. We retain the earlier conservative tail allocation
alpha/(2F_family); any intersection-union recount must be separately
reviewed before registration.

For the dose-0.3 support radius 359.487873, nominal absolute
tolerance 0.05 and earlier allocated tail error, equal counts of
hypothetical residual values +/-s give balanced log growth. This
is not statistical power: the balanced counts are imposed, not random.
At s=0 the full stake requires about 76,934 even balanced observations;
at s=4, about 138,636; at s=6, full stake has nonpositive growth.
A half stake at s=6 has positive growth but about 308,180 even
balanced observations. Smaller stakes protect against the noise cliff
at significant ideal-case cost. The report also compares exact
single-contrast binomial acceptance probabilities under specified
synthetic two-point distributions, with full stake and a fixed
four-stake mixture. Actual readout noise and the complete joint
power of all gates are unknown.

At u=0.3 the effective margin is min(0.05,0.10*kappa_lower*u).
For hypothetical lower conversions 2, 1 and 0.5, the ideal all-zero
full-stake calculation therefore requires 76,933, 128,224 and
256,454 blocks respectively. A data-dependent lower conversion
bound requires valid simultaneous uncertainty treatment. These
numbers are optimistic fixed-margin arithmetic and not choices of n.

## 4. Astra:S6.7e-01/02 — Prospective provenance safeguards

The new onset wrapper binds the complete sorted calibration roster,
expected draw inventory, calibration fit identity, resampling
specification identity, sorted preparation identities and replayed
onset records to a prospectively provided frame digest. The same
bootstrap resample from a different sampling frame now has a
different lineage digest; substitution fails against the frozen frame.
The fit/source hashes remain supplied identities, not authenticated
fit computation, and the old historical planner is unchanged.
Deadlines remain POINT_ONLY.

The new candidate arithmetic wrapper freezes the contrast identity,
entire independent-block assignment inventory, fixed support, null,
tail, delta and stakes in a frame digest. It rejects missing or
repeated block IDs, mismatched assignment identity or reused evidence
hashes. It retains one interval contribution per block. This closes
the literal duplicated-block regression in the prospective helper
without claiming that distinct IDs ensure statistically independent
units. It accepts supplied summary intervals/digests, not archive-
reconstructed observations. Actual archive validation and independent
sampling lineage, joint raw measurement coverage and a preregistered
error budget are mandatory before any empirical adoption. Neither new
wrapper is integrated into the accepted empirical qualification gate.

## 5. Verification and remaining obligations

From the repository root:

```sh
python -m experiments.claim005_refinement --out /tmp/step67f.json
python -m unittest tests.test_claim005_refinement -v
python -m experiments.claim005_refinement_checks
```

The last command is an optional NumPy microfixture; the existing CI
backend job now additionally runs it, preserving the required gate.
The [report](../experiments/claim005_refinement_report.json) binds the
relevant source identities. Historical reports, trainer artifacts,
equations and Lean declarations remain unchanged.

Before collection: independently review these constructions, establish
actual measurement uncertainty and coverage, calibrate readout noise
through a separately authorized and preregistered measurement effort
when legitimate, establish justified population support or a valid
alternative inferential design, freeze all assignment and fit identities,
jointly evaluate all gates and cost, and seek the author's separate
authorization. No sample allocation follows from this examination.
CLAIM-005 remains PROPOSED. The collection lock is unchanged.

## 6. Corrective amendment after Astra's examination

The initial PR #321 revision `b0b5029bf2c3c46c79251778ad7487782e7044ec`
was reproduced by all independent seats; Astra requested two blocking
numerical corrections. Both original counterexamples fail against that
revision and pass against this amendment, using exact rational log
bounds rather than comparisons to rounded library logarithms.

- **Astra:S6.7f-01 — outward-rounded excess.** The true extrema lie
  between the outward interval and the appropriate sampled witnesses.
  Compute the lower excess certificate as an outward upper bound of
  max(0, witness_upper - returned_lower), and the upper certificate as
  an outward upper bound of max(0, returned_upper - witness_lower).
  The returned binary64 endpoints are converted back into exact
  rationals before these differences. This includes final endpoint
  rounding. For a fixed 0-to-1 ruler, raw points 0.5 and 0.25, coefficients
  +1,-1 and dt=1, both excess certificates now enclose the corresponding
  errors relative to log(2).
- **Astra:S6.7f-02 — exact common time step.** Pass the original accepted
  int/float time step to the paired enclosure, not a float conversion
  of its rational representation. Both calculations now divide by
  the same exact value. Regression checks the reported dt=2^53+1
  counterexample with raw intervals [0.5,0.51] and [0.25,0.25], also
  examining the opposite sign and dt=2^53+3.

The [initial report](../experiments/claim005_refinement_initial_report.json)
is preserved byte-for-byte (SHA-256
`9d104b7bd29862286c76cfa30310240ac1f366fd19d8a92896434ee222314e7e`).
The [corrected report](../experiments/claim005_refinement_report.json)
has SHA-256
`a350d1e78e64f5b96330f5665fa01690636bf28bcb1bc26d5600bcbb8906aa98`.
All six synthetic ruler intervals are identical; eleven of twelve
excess fields increased by the required rounding allowance. The
remaining report data are identical apart from the amended source
and report identities. The regression enforces this comparison.

Claude:R38-03 withdraws the per-block predictable-support proposal:
a block-specific cap conditioned on prepared weights would require a
corresponding conditional-mean restriction, not merely the present
population-mean null. No such estimand change is adopted. Claude:R38-04
identifies possible future directions: a substantially larger block
budget; a separately reviewed different estimand; a separately
reviewed instrument change; or recording the present design as not
practically examinable while leaving the claim proposed. These require
the author's decision and are not selected by this numerical amendment.
Astra's archive reconstruction and prospective preparation verification
obligations remain outstanding. R36-07 remains unresolved, no sample
size or alternative test is adopted, and collection remains locked.
Renewed independent examination and CI are required.
