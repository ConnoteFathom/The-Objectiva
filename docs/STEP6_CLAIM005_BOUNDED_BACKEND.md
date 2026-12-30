# Step 6.7o — Bounded-head arithmetic candidate (not adopted)

## Scope and stopping criterion

This addresses R48-02/R48-03 and R36-07's population-generation and
numerical-backend prerequisites, not the empirical ledger claim. The
candidate is distinct from the original decoder, retained unchanged.
No model on the instrument roster was trained, no nominal responses
were evaluated, no independent seeds were drawn, and no empirical
sample size or architecture is registered. Only artificial unit-test
inputs exercise the one-step arithmetic.

The immediate goal is one concrete generation law with rigorous
finite-precision bounds, rather than another family of hypothetical
sample-size scenarios. It is **not** a demonstration that the joint
qualification premises have a nonempty intersection.

## 1. Frozen population and feature frame (proposal)

Use the existing instrument-partition vocabulary, scaffold, anchor
mixtures, preparation histories, ordinary/withdrawal examples and
held-out prompts. The report binds the roster of 87 complete training
batches, 120 probe identities, 163 distinct prefixes, 72 output
classes and every exact feature coordinate. Training batches retain
all label multiplicities. Probe roles/response mappings remain those
of the existing instrument; no answer token is supplied to the
feature encoder as a training target. In contextual prompts, the
explicit response identifiers are part of the question as before.

The candidate encoder is a fixed SHA-256 signed unigram/bigram count
map, 64 coordinates with divisor 64, plus bias coordinate 1. Its
domain separator is fixed before outcomes. Every prefix of at most
32 tokens has at most 63 signed contributions, hence nonbias L1 norm
at most 63/64 and augmented squared L2 norm at most 2. No feature
selection on outcomes, no learned encoder and no claim of
contextual competence: this deliberately constrained instrument may
fail the reference gate or be unable to represent the relevant
dynamics. The report includes withdrawal/probe Gram caps and the
absolute mean-dot-to-cap ratios; the current withdrawal batch has a
single repeated prefix, so ratios of one are not evidence of a
large gradient or resolved force effect.

The proposed independent unit is a head initialized from an
independently sampled uniform 64-bit seed, with each represented
weight equal to plus or minus 2^-20 according to the fixed hash
mapping. The sampling procedure has not been executed or adopted.
Hashing does not establish independence; prospective independent
seed sampling, without selecting favorable seeds or dropping
duplicate values, is necessary. Inference would concern only this
finite bounded population conditional on this fixed encoder.

Use fixed full-batch CE means and plain stateless SGD throughout
this candidate, 100 scaffold and 100 anchor/history preparation
updates at rate 1/8, and investigate the existing finite force
rate/dose roster (maximum rate 0.1 and dose 16). The preparation
optimizer and architecture differ from the original AdamW decoder:
this is a candidate, not a substitution. The decoder and its
retained/reset optimizer diagnostics remain. A candidate integrated
collector, exact open/closed-loop mechanics rival, matched rivals'
uncertainty and full diagnostic inventory are still required before
adoption or collection. No collector is enabled here.

Full-batch means make data ordering immaterial mathematically.
The outcome-free report enumerates the batches using fixed
ordering seeds solely to obtain the known label multiplicities.

## 2. Integer and rational numerical backend

All stored weights are signed integers in units of 2^-40.
Feature coordinates are integers in units of 1/64. Dot products
are exact integer sums in units of 2^-46. The backend requires the
complete vocabulary for logits and computes all CE probabilities
with the full denominator. For a logit vector z, subtract its
maximum to obtain nonnegative exponential arguments. The existing
6.7l exponential enclosure uses outward dyadic bounds in units of
2^-80. For a singleton term [a,b] and sum of all other term
intervals [c,d], its probability lies in [a/(a+d),b/(b+c)];
the implementation rounds these fractions outward on the same
dyadic grid. One maximum term equals 1 exactly, so the denominator
is positive. Counts of identical prefix/target rows contribute
their exact multiplicities; signs of feature coordinates determine
which gradient endpoint is lower.

For every starting point and allowed parameters, the following
is a conservative **local** per-coordinate error bound. In the
range-reduced interval [0,1] the alternating truncation width is
at most 1/24!, less than 2*2^-80. Including outward rounding
gives width less than 4*2^-80. At most seven squarings for
arguments below 80, using width recurrence w_next <= 2w + 2*2^-80
on [0,1], preserve width less than 2^-70. For larger arguments
the existing [0,2^-80] enclosure suffices. On the term box every
denominator is at least 1 and singleton-probability partial
derivatives have magnitude at most 1. Thus including the final
dyadic rounding, each probability interval has width at most
(K+1)*2^-70, where K <= 72. Each gradient-coordinate width is at
most that amount, since each |x_j| <= 1 and each batch is a mean.
For lr <= 1/8 and u <= 16 the update interval width is at most
lr*(1+u)*(K+1)*2^-70. Rounding its midpoint to nearest integer
(ties to even) introduces at most 2^-41. Half the interval width
plus this rounding error is below 2^-38. The primitive computes
and checks the actual local certificate on every coordinate of
every update it performs. Artificial checks compare against
independently calculated high-precision CE arithmetic.

This specifies a deterministic point implementation (integer
arithmetic, not float32) and an enclosure of the corresponding
exact-real step. It does not imply an exact affine dependence of
the rounded update on dose. The curvature support applies to the
exact-real matched step; numerical-enclosure correspondence must
be accounted for before operational use.

## 3. Uniform error and scatter, not accuracy

For CE with feature x, the Hessian in flattened head coordinates
is the softmax covariance tensor the feature outer product.
The covariance is positive semidefinite and has operator norm
at most 1 (variance <= second moment); |x|^2 <= 2. Thus for
ordinary plus u times withdrawal mean CE its spectrum lies in
[0,2(1+u)]. Integrate the Hessian on the segment between two
heads: the gradient-step map has Lipschitz constant
max(1,2 lr(1+u)-1). The ordinary preparation step is nonexpansive.

For K times 65 coordinates use integer ceiling sqrt(K*65)
(69 for K=72). The Frobenius recurrence is

    e_next <= max(1,2 lr (1+u)-1) e + 69 * 2^-38.

For correspondence to the exact-real path from the SAME seed
start e=0. For a uniform population comparison to the exact-real
zero-initialized path, start e=69*2^-20. Each logit difference of
a designated pair is bounded in magnitude by 2e (Frobenius
Cauchy–Schwarz); sigmoid has derivative at most 1/4, so the
raw pair-probability difference is at most e/2. This holds also
for means across any fixed bank. After 200 preparation updates,
the same-seed Frobenius numerical error is at most 5.021e-8; the
population raw pair scatter from the **unevaluated** zero-init
nominal response is at most 3.293e-5. This is a deterministic
support around a nominal, not a confidence interval or a claim
of deviation from the assigned reference level. It does not
bound the nominal reference's own error. If nominal responses are
wrong, a population concentrated around them remains wrong.
The worst grid schedule over ten force steps gives a much looser
raw scatter bound, about 0.209, which cannot establish a floor.
The full-vocabulary mass and shortcut gates are separate as well.

This supplies a candidate route to R48-02's required tail control
without assuming Gaussian noise: the initialization component of
the preparation spread has a uniform bound. The remaining reference
accuracy, pair gaps, unconditional response masses, independently
fit ruler, all-block force support, positive conversion, eligibility
and backend/archive integration are **NOT ESTABLISHED**. A future
certified nominal-reference evaluation and paired enclosures must
show these jointly, at all assigned cells. No removal of failed
blocks, no modification of thresholds and no claim that the
conditional 6.7n planning scenario applies to this frame.

## 4. Work and storage ceiling

Connor delegated planning based on a 3.60 GHz Core i7-4790, 16 GB
RAM, roughly 477 GB SSD capacity and a 2 GB GT 1030. Use CPU-first,
no paid compute: at most 8 elapsed hours, 6 GB aggregate process
RAM and 40 GB total run footprint, with at least 60 GB actual
free SSD space checked first. This is a ceiling for future
consideration, not permission to execute or spend resources.

The dyadic logits can be archived losslessly as ordered big-endian
signed 64-bit integers (exact scale 2^-46). Under the proposed
schedule, a coordinate changes by at most lr*(1+u)+2^-38 at
each update; the gross absolute weight cap is less than 47 and
each logit magnitude less than 94, well inside this integer
format. The helper rejects incorrect record lengths and overflow.
All metadata, point values, interval provenance and checkpoint
inventories must still be retained and authenticated; the packing
primitive is not a complete archive validator or writer.

For scale only, applying 8 bytes/slot to the corrected original
decoder yardstick of 3,957,402,240 slots would use 31,659,217,920
bytes for logits alone. This is not the bounded-head workload
estimate or a promise that the remaining budget suffices. Full
batch grouping avoids repeated identical logits; actual runtime
of rational enclosures on the author's CPU is unknown. No
assumption of GPU acceleration, favorable compression, or
extrapolated unit-test speed. A separate cost calculation and
authorized benchmark/qualification plan must establish complete
execution within the ceiling, or report no-go.

## 5. Disposition

| Obligation | Status |
|---|---|
| R48-02, initialization-induced preparation scatter | Candidate uniform analytical bound, pending review |
| R48-03, local and propagated numerical correspondence | Candidate arithmetic primitive; complete integration outstanding |
| R48-03, accuracy relative to anchors and reference | Not established (nominal unevaluated) |
| R36-07, force equivalence, population floor and joint feasibility | Open |
| Resource limit | Author-delegated prospective ceiling recorded; attainable throughput and footprint unknown |
| Architecture adoption, registered n, inferential criteria | No changes |
| CLAIM-005 | PROPOSED |
| Empirical execution | Locked |

Review this finite construction and the 6.7n correction in
parallel. Before any subsequent actual instrument evaluation
or resource commitment, submit one bounded, separately authorized
qualification proposal with explicit go/no-go outcomes. Do not
open additional exploratory branches merely to improve conditional
arithmetic. If the instrument cannot meet its accuracy, support
and resource requirements, record that limitation without weakening
the existing tests.
