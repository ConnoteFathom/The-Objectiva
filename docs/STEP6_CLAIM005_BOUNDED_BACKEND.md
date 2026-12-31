# Step 6.7o — Bounded-head arithmetic candidate (not adopted)

> **Review 49 disposition (December 30):** the original signed-ngram
> encoder and scaffold schedule are analytically excluded as a complete
> qualification instrument. Sections 1–5 preserve the initial construction;
> the corrected numerical bound, executable exclusions, and a separate
> unadopted contextual capacity candidate are in section 6 below.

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

## 6. Review 49 corrective reconciliation

### R49-02 — Sharper softmax covariance bound

For any real vector v, v^T Cov(p) v is the variance of the
random variable taking values v_i with probabilities p_i.
Popoviciu's inequality gives variance at most
(max_i v_i - min_i v_i)^2/4. This follows by taking the
midpoint of the enclosing interval as the reference in the
second moment: the variance is the minimum second moment about
a constant. By Cauchy–Schwarz the range is at most sqrt(2)||v||,
so the covariance operator norm is at most 1/2. With augmented
squared input norm at most 2, the CE objective's Hessian is
positive semidefinite and bounded above by 1+u after summing
ordinary and u-weighted withdrawal means, as in section 3.

The gradient step map therefore has Lipschitz constant
max(1, lr*(1+u)-1), by integrating the symmetric Hessian on
the segment between the heads. On the entire frozen force grid
lr*(1+u) <= 1.7 (up to representation of the decimal rates),
so all grid steps are nonexpansive. The old propagation formula
is superseded, not the local dyadic error guarantee. For the
original frame, after preparation and the worst ten-update force
schedule the uniform raw pair scatter relative to an exact-real
unevaluated zero-init nominal is at most 3.292813e-5 (formerly
0.209). To compare with a *represented* nominal, also include
its own same-seed numerical error. The original report is
preserved byte for byte as
`experiments/claim005_bounded_backend_initial_report.json`
(SHA-256 7984aa23e73174b45af539f3eca1c4fc2191f7af6186b2c90721e9062169ebd8).
The corrected report explicitly marks the original architecture
analytically excluded. This improvement does not prove accuracy.

### Astra:S6.7o-01/02 — Two independent exclusions

The new structural report reproducibly checks the original frozen
frame before considering a replacement. All six role/channel
groups have precisely one exchange-displacement vector across
opposing contexts. By linearity the original pair logit gap
changes by the same offset k under the swap. The unchanged
0.8/0.2 directional gate requires k <= -2 log 4 for a positive
context and k >= 2 log 4 for a negative context, impossible
regardless of the fitted head.

Independently, the original scaffold has 72 rows, four equally
frequent target classes, 100 updates at lr=1/8, maximum squared
input norm 4159/4096, and positive cross-Gram products. At a
fixed evaluated probe, a designated target's cumulative CE
gradient contribution to its logit is at most
B=100*(1/8)*(1/4)*(4159/4096), because the softmax term subtracts
a nonnegative contribution. Class-summed gradient increments
are zero, including when evaluated at the represented head.
The logit perturbation from initialization and accumulated local
step rounding is at most epsilon=2*(2^-20+100*2^-38).
The mean gradient increment of the other 70 classes is at least
-2B/70; Jensen's inequality lower-bounds their total exponential
mass by 70*exp(-2B/70-epsilon). The designated pair contributes
at most 2*exp(B+epsilon). Hence unconditional pair mass is at
most 1/(1+35*exp(-72B/70-2epsilon)). An exact outward exponential
enclosure gives an upper bound 0.42760730, strictly less than
0.5. No later anchor updates can repair this common-checkpoint
obstruction. Both counterexamples are regression-tested; no
qualification run of this original instrument is warranted.
These are failures of an instrument, not adverse evidence for
or against the underlying framework.

### Separate contextual capacity construction (unadopted)

The original prefix/batch/label and probe/response inventories
are unchanged. The new fixed feature map is in
`experiments/claim005_contextual_candidate.py`. It introduces no
target label, truth condition, expected verdict, or learned
weight at feature construction. All inputs are literal prefix
tokens and the public grammar of the question. It is deliberately
a structured lexical instrument, not a general-purpose language
model. The following are candidates, not canonical choices:

- Sixteen signed hash-bucket presence features retain all prefix
  tokens, including task markers and question wording.
- For an explicit response pair, locate the literal context
  between the subject and the declared question-template suffix.
  The response pair identifies an unordered pair-specific block;
  the lexical order of the two displayed identities determines
  a sign. The context bag is multiplied by this sign. Swapping
  displayed slots thus reverses the interaction, as opposed to
  making a constant additive shift. No meaning is inferred
  from the contextual words. The pair-group feature is a
  separate positive indicator.
- Ordinary questions retain their given task marker as a
  task-specific feature. Other lexical features and a common
  bias remain. The contextual slot parser is restricted to the
  frozen grammar and rejects unsupported explicit forms.
- The base contributes at most 16/64 nonbias L1, the signed
  context bag at most 32/64, and the pair indicator 16/64.
  Ordinary marker contribution is at most 32/64. Thus nonbias
  L1 <=1 and augmented squared L2 <=2 for every supported
  prefix, independent of observed responses. The exact roster
  maximum is 1283/1024; the complete width with bias is 165.
  No feature search or outcome-dependent choice is used.

**Capacity, not qualification.** On unsigned context-bag rows,
independent of the desired truth signs, exact row reduction gives
full row rank 2 of 2 (C) and 5 of 5 (E). All held-out explicit
context bags occur in the training scaffold; the bank wording,
marker, and slot variants remain distinct prompts. This is
transfer across templates for already represented context words,
not evidence of generalization to new meanings. For each pair,
an invertible pivot submatrix gives a maximum inverse absolute
row sum 64/5 (using dyadic feature values). Any assignment of
pair gaps +2 or -2 to these distinct contexts is therefore
representable, with each member's logit contribution opposite
and bounded in magnitude by 1. With a pair-group boost of 8 to
both designated logits (weight 32 on the 1/4 indicator), and
all other features ignored by this existence argument, the
two designated logits are at least 7 for each explicit prompt.
The other 70 logits can be zero because the two instrument
pairs are disjoint. Thus the full-vocabulary pair mass can
exceed 0.5 simultaneously with the prescribed gap requirements
(2 > log 4). The inverse calculation uses no expected labels;
no actual head with the specific verdicts was created or used
as an initialization. This is only a capacity witness for
arbitrary signs, not proof of what CE training reaches.

To remove the specific 100-step optimization-budget obstruction,
propose **2,000 scaffold updates at the preexisting candidate
lr=1/8**, selected prospectively as one finite, reviewable budget
(not tuned on any nominal results). Anchor/history updates stay
100. The larger schedule and pair-selective geometry no longer
imply the original mass impossibility; actual attainable mass
at this checkpoint, ordinary and intermediate anchor accuracy,
training transfer and signed force responses remain untested.
The rank argument supplies no guarantee on convergence. The
unchanged full gate must still be used, without exemptions for
the parse, controls, or mass. If this one candidate fails the
predeclared nominal test, record no-go instead of blindly increasing
the schedule. The architecture could still suppress the intended
dynamical phenomena; the original decoder remains available for
separate work. Neither a representability witness nor qualification
of this candidate establishes predictive superiority.

The dyadic arithmetic now accepts a consistent finite width;
it checks the same L1 envelope, full vocabulary, complete row
multiplicities and local error bound. The 2^-38 coordinate
enclosure carries over without change. By the same refined
nonexpansive recurrence after 2,100 preparation and ten force
steps, the replacement's same-seed Frobenius bound is
8.367e-7 and its raw pair scatter from the *unevaluated exact-real
zero-init nominal* is at most 5.240e-5. These bounds are not
coverage of assigned anchors. The rounded common start requires
a matched exact-real step enclosing the realized point before
applying the affine-dose support law. Measured floor, ruler
span, covariance-aware intervals, mass and residual equivalence
must be checked jointly. The largest observed-frame Gram cap
against the withdrawal prefix is 1281/1024; the report records
exact 2*lr*G unit pair-gap caps at all planned rates. There is
still only one withdrawal prefix; small cross-probe variations
may make a shared-force measurement or interpretation fail.

### R49-03/04/05 — Scope decision and preflight budget

The narrow deterministic qualification of a single fixed system
is a **proposal pending the author's consequential scope
decision**. It would be a diagnostic about this instrument,
not a population-level empirical claim. The population is
uniformly concentrated, so its seed-level variation cannot
substitute for replication over different architectures,
prompts, or systems. A single-system run would not promote
CLAIM-005 or support the wider inference by itself. A broader
population requires separately reviewed initialization and
statistical precision. No option is adopted here.

The nonexecuting report counts one fully crossed proposed nominal
preflight from the actual inventory: 2,000 common scaffold
updates; 81 distinct anchor states plus three histories at 100
updates each; 150 force branches (three histories, five rates,
ten doses), 10 updates per branch. Total 11,900 arithmetic steps,
101 complete anchor-cell readings and all 72 shortcut prompts,
with all 8 bank/channel logits at each of 11 force checkpoints.
Conservatively storing repeated initial logits uses 1,013,760
scalars or 8,110,080 bytes as packed int64, excluding weights,
metadata, intervals and scratch. The 8-hour ceiling gives at
most about 2.42 seconds per step before overhead. This is an
inventory count, not an estimate of runtime or total disk usage.
The review's 0.07 s per old-width step on its four-core cloud
container and decoder statistical yardstick cannot establish
throughput on the author's i7-4790 or the revised head.
Any execution proposal must include budget and time-stop accounting
with all partial/failed cases retained; no logging reduction.
The 6 GB RAM / 40 GB footprint / 60 GB actual free SSD /
8-hour CPU / no-paid-compute ceiling remains unchanged.

Before an actual nominal preflight can occur: separate author
approval for its scope and execution, reviewed runner and full
roster/interval/archive safeguards, and prospective go/no-go
against all existing signed reference, shortcut direction/mass,
force domain/floor, calibration/residual and resource requirements.
Use no outcome-dependent changes or retries; failure or inability
to certify is a documented no-go, not empirical falsification.
A nominal pass would still not authorize independent confirmation.
The previous unadopted statistical plan is retained.

**Disposition:** R49-02 corrected; S6.7o-01/02 established and
original candidate excluded; one contextual capacity replacement
constructed without execution, pending independent examination.
R49-03 and architectural adoption remain author decisions.
R49-04/05 actual runtime/complete nominal accuracy unestablished.
R36-07 OPEN, CLAIM-005 PROPOSED, collection LOCKED.
