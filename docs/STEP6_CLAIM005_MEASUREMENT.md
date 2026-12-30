# Step 6.7l — Executable measurement and population-support candidates

**Construction only.** Step 6.7k and its independent reviews have been
accepted (PRs #333 and #334). CLAIM-005 remains PROPOSED. Collection is
locked. Neither the instrument gate, the population mean-residual
estimand, the statistical margins, the governing equations nor an
accepted Lean declaration is changed. This work responds to
Claude:R45-03/04/05 and Astra:S6.7k-01/02; it does not adopt an
architecture, a statistical method, an error budget or a sample size.

The candidate code is in
[claim005_measurement.py](../experiments/claim005_measurement.py) and
[claim005_population_support.py](../experiments/claim005_population_support.py).
The deterministic [report](../experiments/claim005_measurement_report.json)
is reproduced by running
`python -m experiments.claim005_measurement_report` from the repository root.
All inputs to the report are artificial arithmetic fixtures, not models
trained on data.

## 1. Distinguish the uncertainties

| Layer | Candidate construction | What remains unestablished |
| --- | --- | --- |
| Full-vocabulary probability from archived logits | Rational outward enclosure of exact probabilities of the represented numbers | Numerical execution of the underlying real model |
| Fixed bank and reference readings | Complete named roster, hull of readouts, no favorable selection | Correspondence to latent Candature/Exature; generalization beyond these prompts |
| Shared affine ruler | Four population anchor means, eight one-sided Hoeffding events over independent fit blocks | Actual sampling population, prospective error allocation and coverage |
| Paired first-update contrasts | Shared ruler; one summary per independent block/rate/prefix, complete sham/dose inventory | Population support, statistical qualification and replication |
| Bounded linear-head reference | Exact-real CE gradient enclosure and candidate uniform population envelope | Preparation-generation guarantee, float32 backend coverage, actual architecture and power |

An exact archived logit is not an exact observation of cognition.
The numerical calculation specifies the finite-roster readout target,
not a random-prompt sampling scheme. No population inference may count
prompts, tokens, histories, clones or doses as independent blocks.
Widening across banks is a sensitivity envelope, not a confidence
interval for latent truth. The same independent fit data define the
shared ruler for all later arms; it is not refitted after outcomes.

## 2. Numerical and statistical construction

At the stored finite logits z, shift by their maximum. For x >= 0,
enclose exp(-x) by alternating rational Taylor sums after reduction to
[0,1], then repeatedly square with outward 80-bit dyadic rounding.
When x >= 80, use the valid enclosure [0, 2^-80], since e > 2.
The denominator contains the term one; full probability groups use
both the group and complement sums. An increasing group probability
uses group logits at their lower/upper corners and complement logits
at their opposite corners. Final binary64 endpoints are rounded
outward. A large unrelated token must defeat the unconditional mass
gate even if the conditional pair looks decisive. Swapped response
mappings preserve the full vocabulary and the declared semantic labels.

The independent anchor fit uses only ordinary binary anchor cells and
the prescribed probe-fit readouts. Average each complete block first.
For four means, allocate alpha/8 to each of eight one-sided events.
If true block readout X lies in [L,U] for every represented logit,
the population expectations satisfy E[L] <= E[X] <= E[U].
Apply Hoeffding to the lower and upper endpoint samples (unit range):
the common squared radius is log(8/alpha)/(2n). Clamp a population
mean confidence interval only to the known range [0,1], not an
individual observed normalized score. Both endpoints are propagated
through the same affine ruler; the entire resulting rectangle must
satisfy the existing domain and mass requirements. Independent draws
from the defined common population are needed for interpretation as
population mean coverage. Conditioning on successful fit does not
make the unconditional coverage probability a conditional one.

The synthetic exact-binomial coverage fixture crosses all counts of a
shared Bernoulli bit across blocks, retaining dependence among the
four anchor means. At illustrative alpha=.01 and n=16,64,128 the
narrow artificial distribution has zero noncoverage but n=16 never
establishes the span. The deliberately broad no-span null at n=128
has exact noncoverage about 0.00025853 and zero probability of a
qualified span. These are exact calculations for specified artificial
distributions, not coverage studies of the proposed empirical
instrument or a recommendation of alpha or n.

The archive-facing helpers derive interval inventories from the
complete frozen fit cohort, validating the trainer's full archive
shape and digest. They reject missing or mismatched archive IDs.
Instrument verification retains every assigned anchor and shortcut,
including failures, and records independent reference and shortcut
diagnostics. It does not award the accepted independent-block gate
from these diagnostics. For every force block, rate and proposed
prefix the code reconstructs the two measurement clocks and produces
the common-ruler enclosure for the pooled unit response, each history,
each paired history difference, each residual and each direct-C
contrast. The existing complete roster is checked before scoring;
missing/invalid readings make the affected prefix inconclusive,
not a smaller sample. The complete stage remains POINT_ONLY or
INCONCLUSIVE, and no qualification can be promoted from this code.

## 3. A boundary feasibility problem (preserve, do not relax)

Consider the already qualified *mathematical* span represented by
a in [.099,.101] and b in [.899,.901]. At raw .1 or .9, the complete
affine rectangle includes out-of-unit values. These readings must
be reported as invalid under the existing unit-domain contract even
though they match the nominal anchor centers. Raw .12 and .88, on
the other hand, normalize wholly within the unit interval and the
reference .05 margin in this particular fixture.

This is not only finite numerical rounding. Even with the ruler
known exactly, if the absent anchor has nondegenerate symmetric
within-population readings .09 and .11 with mean .10, half of
independent verification blocks at that anchor are below the ruler.
The probability that all n such blocks satisfy the lower endpoint
condition is at most 2^-n; the other reference controls can only
reduce that probability. The example assumes independent identical
draws, with that exact anchor distribution and no measurement error.
The noiseless common-population case with a positive ruler radius fails deterministically.
The particular symmetric numbers are illustrative. A more general
probabilistic bound is given in the corrective reconciliation below.

Do not discard failures, clip observed normalized scores, or use
confidence intervals conditional on qualification to rescue this
example. Before any qualification release, investigate whether the
*unchanged* boundary contract is attainable for the intended
instrument. If it is not, present the maintainer with the explicit
choice to retain an inconclusive qualification or to review a
distinct reference-domain policy that scores signed, un-clipped
anchor deviations without changing the unit/floor requirement for
force trajectories. The latter would be a consequential change and
is not implemented in this construction. The author subsequently authorized
a separately reviewed signed-deviation candidate, not empirical execution
or an automatic change to the accepted scorer.

## 4. Uniform candidate support and per-block replay (R45-04)

Specify the entire fixed feature frame including augmented intercept,
training batch membership and labels, class roster, dose grid, rate,
shared ruler and a rectangular starting-head envelope **for every
history**. For fixed training features and prepared weights ordinary
and withdrawal CE gradients are evaluated at the same initial head.
The pairwise coefficient in the CE gradient is in [-2,2]. Thus the
absolute pair logit displacement from the initial head is bounded
by 2 lr (G_ordinary + u G_withdrawal), with maximum absolute inner
products over the complete frozen training and probe rosters.
Across dose-minus-sham the ordinary term cancels and the affine
unit-dose slope cap is d=2 lr G_withdrawal. The starting-head
rectangle and those displacement bounds give outward bank
probability enclosures at every planned dose. This candidate requires
every history and every included probe reading to establish the
observed floor and unit-domain across the entire ruler rectangle.

The interpolation lemma (Astra:S6.7k-01) then gives

    segment raw floor >= l - d² h²/32,

where l is the raw lower bound r-a at the planned endpoints and h
is the largest dose spacing. This follows from the linear
interpolation remainder with |r''| <= d²/4; the bound 1/4 on |sigmoid
second derivative| is conservative (the sharp value is 1/(6 sqrt 3)).
For l=.0125, d=.0025, h=.4, the exact segment floor is
.01249996875. Only this interior analytical bound is weakened, not
the observed normalized floor. If it is nonpositive, no curvature
support can be used. The unchanged residual mean combines that
curvature term with the within-block history-pooling factor.
The former precision helper and historical report bytes remain
unchanged; the new checked entry point rejects unknown architecture
names (Astra:S6.7k-02). It is not a new scorer.

The complete exact-real reference-block helper rebuilds the uniform
certificate, checks a represented head for every history against the
declared population envelope, and encloses every dose update using
the entire multiclass CE probability and both training means.
Every represented reference-bank reading is checked against the
uniform probability enclosure. The toy narrow envelope produces
conditional support and a complete POINT_ONLY replay; the wide
envelope is inconclusive. A substituted out-of-envelope head makes
the reference-block result inconclusive while retaining every dose
row. The report records the frame and complete envelope, batches,
ruler, endpoint certificates, slope cap and provenance digests.

This provides a *conditional mathematical design*, not a population
guarantee for a prepared model. The generation procedure must enforce
the predeclared envelope over every possible block. Checking sampled
heads does not establish a bounded population, and choosing a range
to fit the observed sample does not validate the Bernstein test.
For actual finite-precision execution one needs either a reviewed
certified-real reference as the estimand's numerical implementation
or an error budget connecting each actual update/logit to the
reference, including full-vocabulary mass and floors. The candidate
does not establish that correspondence or certify float32.
Uniform support for the exact readout target allows a true-contrast
interval to be intersected with that independently proved support;
a disjoint interval is a contradiction, not a clipping opportunity.
This helper is explicitly not called by the existing scorer.
If any uniform premise is unestablished, the narrow bound cannot be
used. The whole prefix may use a predeclared box-support procedure
only if its own unit/floor and multiplicity premises hold; otherwise
it is inconclusive. No per-block range choice after outcomes.

## 5. Completion obligations

| Finding | Disposition |
| --- | --- |
| R44 / Astra:S6.7j-03 | Step 6.7k numerical reciprocal controls accepted; exact reachability deferred |
| R45-03 | Dwell sensitivity to parameter mismatch is an execution prerequisite (parameter resolution on the scale of width, or qualified observable-only feedback); no feedback adopted |
| R45-05 | The sigmoid curvature bound is explicitly conservative; family A matching residuals shrink from 4,096 to 8,192 steps, not an exact matching proof |
| Astra:S6.7k-01 | Segment floor implemented and examined on the exact fixture |
| Astra:S6.7k-02 | Checked candidate entry rejects unsupported identifiers, historical helper preserved |
| R45-04 / R36-07 | Conditional support and complete reference replay built; actual preparation population, backend, coverage and joint power OPEN |
| Measurement gate | Numerical and ruler construction supplied, archive-facing scope POINT_ONLY; boundary feasibility challenge OPEN |
| Calibration and comparative models | Complete independently frozen fits and competing forecasts OPEN |

The next completion-critical work is to evaluate the boundary
feasibility of the instrument, establish a realizable prepared-head
population with numerical correspondence, and demonstrate a joint
resource/power design before registration. Calibration and complete
competing forecasts remain independent obligations. R36-07 is not
closed by either the 5,127 conditional arithmetic of Step 6.7k or
the artificial certificate here. A separate consequential decision
is needed before any change to the measurement acceptance rule or
adoption of a narrower instrument/estimand. There is no empirical
execution authorization. No new optional mathematical exploration
is needed to proceed.


## 6. Review 46 corrective reconciliation

The original report is preserved in
[claim005_measurement_initial_report.json](../experiments/claim005_measurement_initial_report.json)
(SHA-256 `9862bb3161af42f97bd7108f4a3f7ea57c9b140a9fb8bcd4c38e9563713cb709`).

- Astra:S6.7l-01: materialize the dose iterator once before uniform
  certification; reuse the immutable inventory in reference replay.
  Require the ordered history-by-dose roster to match exactly before a
  point diagnostic. The original tuple and one-shot iterator produce
  identical complete 12-row artifacts. Freeze batch and starting-head
  inventories once at the reference boundary too.
- Astra:S6.7l-02: the recorded dose format is binary64. Require exact
  rational round-trip identity for every dose before using that format.
  Existing represented floats are unchanged. A rational that rounds
  onto another identity (including 1 + 2^-55), a nonrepresentable rational
  or an overflowing integer is rejected, not silently rounded. The exact
  rational segment-floor helper remains independent of serialization.

### Anchor qualification bound (Astra:S6.7l-03)

Let X be the absent-anchor raw value averaged within a fit block and Y
the corresponding raw value within a verification block, using
comparable anchor measurements sampled independently from the same
population. Both lie in [0,1] and have equal expected means.
There are n fit blocks and m verification blocks. On complete
qualification the upper absent bound cannot be truncated at one,
because a ruler with that bound cannot qualify positive span.
Hence a_hi >= Xbar + r, with r²=log(8/alpha)/(2n);
outward measurement interval uncertainty can only increase that
necessary bound. Each corresponding verification observation must
be at least a_hi, so Ybar-Xbar >= r. Hoeffding on the independent
summands with ranges 1/n and 1/m gives

    P(complete qualification) <= exp(-2r²/(1/n+1/m))
                              = (alpha/8)^(m/(n+m)).

At alpha=.01, the ceilings for m/n=.5, 1, 2 and 4 are
about 10.77%, 3.54%, 1.16% and .48%. These are probability upper
bounds, not measured qualification rates. The equal-cohort ceiling
persists as both sizes increase. It does not assert zero probability
for every possible instrument or a deliberately different reference
population. The broader bound resolves the structural limitation
under its stated common-population assumptions more precisely than
the symmetric example alone.

The author explicitly authorized construction and independent review
of a signed-deviation reference-anchor policy (separate candidate).
The current gate is unchanged by this corrective amendment.
The policy must preserve all reference accuracy margins,
intermediate-level accuracy, full mass checks, positive ruler span,
complete failure accounting and strict trajectory unit/floor rules.
No method or instrument adoption or collection authorization follows.

R46-03: at alpha=.01 the variance-independent Hoeffding radius
requires at least 133,693 independently drawn fit blocks to reach
.005 even for identical represented readouts (rounding excluded).
An empirical-Bernstein ruler is a candidate for separate review;
its variance, endpoint measurement slack, and joint error budget
must be accounted for. R46-04: the smaller continuous-dose floor
is a validity refinement; not a precision improvement.
