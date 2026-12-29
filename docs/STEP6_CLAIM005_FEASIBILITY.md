# Step 6.7e — Statistical feasibility and paired uncertainty (construction)

**Proposed, EXPOSED. No collection, registration or promotion.** Accepted
baseline: `683ce79df5cd911c07ca11ccf7f32a081b05d184` (PRs #318 and #315).
[Step 6.7d](STEP6_CLAIM005_TRAINER.md) remains locked and POINT_ONLY.
R36-07 is confirmed, **not resolved**. This amendment preserves the
accepted gate, previous reports and mathematical claims. No model was
initialized, trained or evaluated for this amendment.

## 1. Keep the question the same

Write the first-update sham-adjusted rate as
`D_h(u) = [log E_h(0 dose) - log E_h(u)]/dt`, evaluated at the same
post-update tick in a matched block and history. Here the first
argument means the sham branch, not the time-zero measurement.
With H histories, `K = sum_h D_h(1)/H`. The requirements concern the
mean of the within-block residual `D_h(u) - u K`, the mean paired
history differences, positivity, direct-C isolation, and equivalence
using the conservative lower conversion bound. They are not a
fraction of individual runs satisfying the residual tolerance.
The accepted absolute 0.05 and relative/equivalence 0.10 tolerances,
prefixes, independent selection and verification, and all assigned
observations are unchanged.

The original range treats repeated/sham components as independent
ranges. Collect repeated log terms first into coefficients c_j.
They sum to zero. With L <= E_j <= 1, each residual has support
[-R,R], where R = sum_{c_j>0} c_j * (-log L)/dt. This follows by
putting positive-coefficient log terms at one endpoint and negative
terms at the other. Combining repeated observations before taking
ranges preserves the estimand. It is not a range estimated from
observed sample extrema.

## 2. Conditional paired ruler enclosure

A common affine ruler has absent anchor a and established anchor b,
and normalized E = (r-a)/(b-a), for raw readout r. In any zero-sum
log contrast the common log(b-a) cancels exactly. One shared a remains.
For each pair of positive and negative coefficients, the log term is
a weighted log((r_i-a)/(r_j-a)). For fixed raw endpoints this ratio
is monotone in a; its extrema over a rectangle occur at the appropriate
corners. The helper pairs exact rational coefficients, bounds each
ratio on subdivisions of the same a interval, then takes the union.
It checks every supplied raw interval, including the floor and span
for the whole box. The direct-C difference similarly cancels a before
bounding the remaining span. No out-of-range combination is clipped.
The rational atanh-series log enclosure uses a geometric tail bound,
range reduction by powers of two, and outward conversion to floats.

In a synthetic example with a in [0.08,0.12], b in [0.88,0.92],
and raw E readings 0.700 and 0.694 at dt=0.01:

| Calculation | Conditional rate interval |
| --- | --- |
| Independent normalized intervals | [-5.696682, 7.709008] |
| Shared ruler and log contrast | [0.972455, 1.039871] |

This removes an artificial component of uncertainty; it is **not**
evidence that real measurement intervals are narrow. The example
treats the supplied raw readings as exact; neither raw interval
coverage nor the latent-state mapping has been established.

A candidate anchor estimator uses four population means of bounded
per-independent-block anchor readouts, one block per independent unit.
Hoeffding plus a union bound over four means yields radius
sqrt(log(8/alpha)/(2n)). The implementation requires the complete
ruler-fit block roster and constructs conservative outward endpoints.
In the fixed synthetic 1,024-block fixture at alpha=0.01, means
0.10 and 0.90 produce intervals approximately [0.04287,0.15713] and
[0.84287,0.95713]. These are conditional on the independent bounded
block sampling assumptions. They do not measure the latent error in
an individual readout or establish that the semantic anchors measure
the proposed quantities. POINT_ONLY is retained.

## 3. R36-07 arithmetic and candidate fixed-null test

Provisional settings: floor 0.05, first update dt=0.01, alpha=0.05,
three histories and five rate candidates. Families account for the
selection prefixes and rate grid. Necessary range-only counts for the
accepted empirical-Bernstein half-width to fall to 0.05 are below.
The tighter algebraic range uses the same concentration formula.
All counts are sensitivity calculations, not registered sample sizes.

| Dose | Accepted range-only necessary n | Algebraic range-only necessary n | Ideal product-test n (candidate) |
| --- | ---: | ---: | ---: |
| 0.3 | 414,158 | 382,300 | 76,933 |
| 1.4 | 764,599 | 615,927 | 123,950 |
| 4 | 1,632,182 | 1,305,746 | 263,186 |
| 16 | 5,653,538 | 5,320,977 | 1,073,756 |

The last column explores a **not adopted** fixed-null bounded-mean
product test on independent blocks with a common mean. For fixed
support [l,h] and null mean <= m, the nonnegative factor
(X-l)/(m-l) has expectation <= 1. Independence makes the product
have expectation <= 1; Markov gives a level-delta test at product
>= 1/delta. Reverse the factor to (h-X)/(h-m) for null mean >= m.
When simultaneous measurement intervals cover the actual observations,
conservative endpoints bound the same product below. The implementation
uses exact rational products. Coverage failure must be charged separately.
Two tests of the existing fixed equivalence margins, each with allocated
tail error alpha/(2F), illustrate a possible design; neither a data-dependent
margin nor a full simultaneous qualification gate is implemented here.
The existing relative and history-equivalence rules would need separately
reviewed simultaneous bounds before any adoption.

For symmetric support [-R,R], all-zero observations and tolerance t,
the ideal count is ceil(log(delta)/log(1-t/R)). This is also a necessary
bound for a deterministic test that accepts an all-zero sample while
controlling that allocated tail error: a distribution with mass t/R
at R and otherwise zero has mean t, yet produces all zeros with
probability (1-t/R)^n. An arbitrarily small increase in its mean
makes the same argument for strict alternatives. This argument is
conditional on this support, error allocation and all-zero decision;
it is not a universal lower bound across all possible designs.
The candidate still faces a large rare-tail limitation. Actual noise,
uncertainty, relative tolerances, simultaneous force/C/history
requirements and separate verification can raise requirements.
Simply rescaling time also rescales the tolerance and cannot solve this.

The report computes exact binomial acceptance probabilities for a single
contrast with synthetic equiprobable residuals mean +/- 0.125 (means
0 and 0.075) at 256 and 4,096 independent blocks, and hypothetical
supports 2, 20 and the algebraic dose-0.3 support. At 4,096 and support
2, the mean-zero example passes with probability extremely close to
one (the displayed float rounds to 1); the outside-margin example
has acceptance probability about 1.25e-68. At support 20 or the full
algebraic support, the same mean-zero example cannot pass at that n.
These are exact two-point fixture calculations for one contrast, not
joint power, realistic error distributions or evidence of feasibility.

A conditional range improvement is available **only if** a design-wide
raw sham/dose displacement cap G is established independently of
observations. Normalized difference <= G/span and E >= L imply
|D_h(u)| <= log(1+G/(L*span))/dt. The residual triangle bound multiplies
this by (1+u). A hypothetical 4,096-block product-test calculation
would need G at most approximately 0.001985, 0.001039, 0.000476 and
0.000135 for the four doses respectively, using span 0.25 and floor
0.05. A sample maximum, discarding outliers, or qualifying only blocks
with small gaps cannot justify this population support. No such
certificate has been established.

## 4. Computational implications

The fixed planned roster implies 150 selection branches and 90
verification branches per block, 3,400 and 2,200 gradient evaluations
respectively, counting preparation and force updates, and 950,400
and 570,240 archived logit scalars respectively. Even the ideal
lowest-dose product-test count implies about 262 million selection
gradient evaluations and 73.1 billion selection logit scalars, before
verification, overhead or other cohorts. These are work inventories,
not benchmarked runtimes. We have not demonstrated a feasible budget.

## 5. Onset provenance construction

The new prospective wrapper requires explicit preparation-origin
records with draw IDs, calibration resample and history. It propagates
the preparation through the existing numerical checkpoint path,
preserving hidden positive coordinates until the onset transfer,
rejects an unrepresentable positive onset, replays the full frozen
draw roster and verifies recorded onset/source digests before calling
the accepted deadline planner. The supplied upper bound still must
cover every replayed onset activation. The wrapper labels even a
conditional fixture pass POINT_ONLY. This is numerical replay and
internal consistency, not authenticated data, a solver enclosure or
a calibration fit. The historical planner is not altered; the wrapper
has not yet been integrated with an archive-facing registered path.

## 6. Before collection — remaining obligations

- Independently examine the mean-residual support and fixed-null
  candidate. Keep the existing gate unless a prospectively justified,
  jointly reviewed method replaces it. Do not substitute the fraction
  of blocks that pass or weaken tolerance to obtain power.
- Bind an actual readout uncertainty procedure, hash and parameters,
  complete raw logits and block assignment reconciliation. Treat ruler
  fit, held-out contextual/reference validation and raw measurement
  validity independently. Establish simultaneous coverage on synthetic
  truth, including correlated sham/dose and across-history shifts,
  bounds, missing data and shortcut failures; report failure honestly.
- Allocate and freeze a joint error budget covering shared ruler,
  raw readout, selection and independent verification (their sum no
  greater than the intended force error budget). Conditional tests
  require independent fixed calibration or verified uniform coverage;
  repeated variants within one block are not additional samples.
  Maintain every prefix/candidate in the family and direct-C tests.
- Verify support across the entire prospectively defined population;
  no sample-extrema assumptions, dropping floor failures or extrapolated
  doses. Test calibration fitting, joint forecast uncertainty and actual
  feature estimators, rehearse all controls at any proposed registered
  n, and evaluate full joint power and resource feasibility prospectively.
- Establish high-force eligibility only inside the independently
  qualified roster; keep the matched training-mechanics comparator.
  No F5 inference follows from conditional fixtures.
- Only a new, reviewed qualification/calibration proposal with a
  feasible budget may request separate maintainer execution authority.

## 7. Reproduction

From the repository root:

```sh
python -m experiments.claim005_feasibility --out /tmp/step67e.json
python -m unittest tests.test_claim005_feasibility -v
```

See the [synthetic feasibility report](../experiments/claim005_feasibility_report.json)
and [onset replay helper](../experiments/claim005_onset.py).
The report binds the relevant source hashes and preserves the
POWER_NOT_ESTABLISHED disposition. No empirical n is selected.
Historical reports and the locked trainer are unchanged. CLAIM-005
remains PROPOSED.
