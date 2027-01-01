# Step 6.7t — consolidated readiness screen (construction only)

Scope: conditional analytical sufficiency for the fixed, single-system
candidate. **No collection, attempt 003, adoption, registration, promotion,
or authorization.** R36-07 OPEN; CLAIM-005 PROPOSED. Dependency: #356, efa1819.
The original negative records and all thresholds remain unchanged. No private
archive content or results are supplied in this PR.

## 1. Candidate and independent inputs

The candidate explicitly proposes rho=1/100 in v=rho*u; this is an
outcome-informed design choice for review, not a previously registered or
adopted schedule. The full original grid remains: three histories, five
ordinary rates, ten doses, eleven clocks, four roles, two channels, including
all larger-dose branches. The same original three nested dose prefixes
through 1.4, 4 and 16 are examined. The fixed command anchor would be the
midpoint of the independently fitted E absent interval, not a bank-dependent
or history-dependent fitted conversion. The ordinary operation is the
original neutral-target batch with no CE withdrawal. Follow with the E-only
actuator using the registered training prefix; skip it at zero exposure.
No probe or history identity influences the command. Each ordinary rate
remains assigned; do not drop high doses on the basis of this screen.

The screen accepts the complete certified initial and first-sham readout
triples (no new actuator measurements), fixed ruler rectangles, confirmed
prefix/probe mismatch and independently reconstructed Gram geometry. The
caller must authenticate the inputs and their simultaneous coverage, the
fixed vocabulary, disjoint response rows, the ordinary target being outside
either pair, the single ordinary prefix and augmented-feature norm <2.
A prior archive can inform the candidate's feasibility but cannot qualify a
new execution or be passed off as independent confirmation. This module has
no archive reader, head parameter or trainer.

## 2. Whole-trajectory floor with ordinary drift

At any probe z, the ordinary individual logit change is at most
eta*|x_o.z|, since an ordinary CE coordinate p_j-1_j lies in [-1,1].
The pair gap has the SAME bound, not twice, when neither row is the target
(the difference of their softmax probabilities has magnitude <=1).
Let O_y=t eta |x_o.y| and O_z=t eta |x_o.z|.

On the E training prefix write T_v(g)=logit(a0+(sigmoid(g)-a0) exp(-v)).
It is nonexpansive, and T_v composed t times is T_tv. Therefore the actual
exact-real prefix gap lies within O_y of T_tv(g_initial), including all
intervening ordinary operations. This is a scalar comparison inequality,
not a prediction using the actual ordinary gradients. At the pre-actuation
clock the same argument gives T_(t-1)v(g_initial) +/- O_y.
The domain must be checked there, including numerical padding, at each
nonzero command. The complete tick roster makes the domain proof inductive.

Let D be the sum of nonnegative E prefix gap shifts. Telescoping the exact
pair gap across operations gives

    D = g_initial + ordinary_signed_drift - g_final.
    max(0, gl - T_tv(gl) - 2 O_y) <= D
        <= gh - T_tv(gh) + 2 O_y.

The endpoint substitution uses monotonicity of g-T_tv(g). When v=0, D=0.
Before applying either endpoint, widen the incoming prefix gap interval by
the full score pad on both sides (R58-04). This covers an incoming
computed-state gap rather than assuming it is the exact-real gap. Retain
the separate pre-command pad as well. Use rational outward scalar bounds
for these endpoints. For nonnegative
actuator Gram c_z, subtract between c_z D_lo and c_z D_hi from the E probe
gap after accounting for +/- O_z ordinary drift. The exact conditional C
pair receives no actuator displacement. The probability boxes also include
the complete numerical lineage error. Enforce precisely the old ruler
rectangle rule: lower >= (1-F)a_hi+F b_hi, upper <= b_lo (F=.05 for E, 0
for C). Every tick and probe is examined, even when the smallest prefix
could pass.

## 3. Full vocabulary mass and arithmetic safeguards

At each probe an actuated E logit pair moves by +/- c_z D/2. The other
vocabulary logits have no actuator move. For either own pair the numerator
or complement (but not both) can acquire that extra displacement.
Consequently its log-odds can vary in either direction by at most
2 O_z+c_z D_hi/2. For a general rival subset the corresponding absolute
bound is 2 O_z+c_z D_hi. Apply both directions to the certified initial
group mass interval endpoints with score padding, returning outward
two-sided probability boxes. Above/below the scalar arithmetic domain,
use conservative monotone/support bounds. Require own lower mass >=.5
AND rival upper mass <.5; all component gates and the combined sufficiency
predicate are strictly Boolean (Astra:S6.7t-01).
This argument preserves the full denominator, even for C. The synthetic
floor and mass counterexamples remain as regression controls; a failure of
the sufficient bound is not a new observation or an impossibility proof.

For classes K and width n, ROOT=ceil(sqrt(K*n)). Separate the ordinary and
actuator local errors; each <=2^-38. With fixed command and nonexpansive
ordinary (eta<=1/8) and actuator, Frobenius error <=ROOT*N*2^-38. The max
anchor lineage remains 5000; force lineage is 4000+100+10+10=4120,
including both operations at every clock (zero can skip). Logit error is
<=2ROOT*N*2^-38 relative to the exact-real zero-initialized execution of
the same frozen preparation and specified ordinary/actuator maps at the
same clock. A computed scorer endpoint includes one further such
uncertainty shift; relative odds require 8ROOT*N*2^-38 padding versus that
exact state. The screen's force pad uses 4120, conservatively at all clocks,
also widening the initial prefix and first-sham prefix gap bounds. When
the supplied hull already encloses its exact-real gap, this extra initial
widening is conservative.

Existing dyadic exp bounds and scorer: each reduced [0,1] exponential has
width <=1/24! plus two outward 2^-80 cuts; at most seven successive squarings
for x<80, width at most doubled plus two such cuts per squaring since terms
are in [0,1]. For x>=80 the exp interval width <=2^-80. Thus each term
width <2^-64; at most 72 terms, one exactly 1 at the represented maximum.
With the required log-odds pad <=.01, the decay is above .99. Denominator
lower bounds in the full/group or pair calculation are at least .99
(up to these already bounded term errors). Quotient sensitivity and
binary64 outward rounding are conservatively covered by a raw absolute
1e-12 pad. The helper restricts gap enclosures to the supported +/-32
domain and uses probability-support intersections, not clipped readouts.

Local actuator acceptance: require pre-command probability and target
probability inside [1/500,499/500] and pre-probability above the fixed
anchor by >2^-64. The sigmoid and target scalar enclosures each have
width <2^-64 (at most five squarings for |gap|<=32, one for v<=2);
the buffer ensures endpoints in [.001,.999] despite outward cuts.
Logit derivatives there are <2000 and delta(p) is monotone with derivative
<=1/(p(1-p)). Bounding both scalar shift endpoints, target enclosure
and the 24-term atanh log tail (at most 20 powers of two for the odds
ratio in this buffered domain) yields total gap-shift interval width
<2^-48. Coordinate factor |64Y_j|/(2 sum Y^2)<=1/2. Nearest 2^-40
weight rounding adds <=2^-41; the factor times the half-width plus that
rounding is <2^-38. These conservative precision premises suffice;
their failure is inconclusive. Zero initialization and each ordinary
coordinate change <=1/8 give prep coordinate magnitude <=625 plus local
rounding; ten bounded nonzero actuator steps add <65 (the buffered
pre-command and target probabilities give shifts < 2 log(499)). This is far
inside the int64/2^40 domain. No actual coordinate update or readout is
performed by this module.

## 4. Complete first-update measurement budget

For each history the existing ordinary-only first-sham readouts furnish
outer gap endpoints for each independent bank. The true bank midpoint
gap and midpoint of the Gram range give an analytic center, with the
original mismatch certificate. Before bounding the shift, expand the
inferred prefix gap on both sides by the score pad. Use
delta <= v/(1-p_prefix,max), the worst Gram ratio and all permitted anchors to bound point transfer. The
log-hull radius uses half the full bank gap range, half the Gram range
times the shift cap, the complete score pad, and the absolute raw pad
divided by the raw offset floor. The derivative factor is bounded by
(1-p_min)(1+a_hi/l) along the expanded path. Ruler-excess arithmetic
from Step 6.7s uses coefficient l1 <=max(4,2+2u_max) and every possible
common anchor. All original positive-dose residuals, unit and pairwise
contrasts use the unchanged sufficient budget. Although direct conditional
C equality is built in, its independent interval scorer can still fail:
the complete padded C sham hull width divided by minimum ruler span
bounds the direct-C interval, with outward allowance.

The screen checks exactly 13,200 trajectory readout assignments and all
15 rate/prefix cases. It requires all 24 initial and 120 first-sham
readout triples, and records failures rather than deleting branches.

Astra:S6.7t-02: independently assess all 144 supplied triples (including
probe-fit, both banks and reference) under the original strict unit/floor,
own-pair and rival-mass rules. Preserve each failure with its assignment
identity; every initial failure disallows every row, and each first-sham
failure disallows all three prefixes at its rate. Also compare all three
supplied first-sham intervals against their respective two-sided
analytical enclosures for the same zero-dose first tick, with the full
numerical allowances. Disjoint intervals, or an unavailable analytical
enclosure, fail consistency. Overlap is necessary, not authentication or
proof of simultaneous coverage. Never narrow a failed supplied interval
by intersecting with an analytical enclosure.

Report **analytical_sufficient** (trajectory envelopes and first-update
budgets, the latter still conditional on the supplied sham hulls),
**supplied_measurement_eligible**, **sham_compatible**, and
**operational_sufficient** separately. The legacy **sufficient** flag is
their conjunction; even this is conditional screen sufficiency, never
qualification of the future run. All supplied failures and conflicts
are retained in the returned record with assignment identities. An
arithmetic premise failure is not qualified; minimum/maximum summary
values on an incomplete arithmetic row are not coverage claims.
Do not use a passing first-update result to replace the all-tick gate.

## 5. Resource and comparator decision

Candidate work inventory: same 235 tasks, 86,800 ordinary operations,
at most 1,500 extra actuator operations, 14,080 readouts (1,013,760
logit scalars). No extra experimental cohort is proposed. The existing
8 h / 6 GB / 40 GB / 60 GB free limits remain. Historical stopped/complete
attempt resource logs may inform a revised estimate, together with
reviewer's artificial local-actuator timings. Even a 0.1 s per-actuation
illustration adds only 150 s; that is not a guaranteed host runtime.
A future separately reviewed runner must enforce the original hard limits,
bind the separate operation receipts and archive all assignments, failures,
cost counters and a terminal seal. Actual integration, host storage and
runtime remain unmeasured for this mechanism.

The required same-actuator mechanics null is specified without free theory
parameters: given the identical prepared head, ordinary neutral batch,
ordinary rate, prefix y, anchor a0 and command v, first apply the exact
ordinary gradient update, then exactly the rank-one E-pair actuator,
with the same dyadic enclosures and measurement/scoring pipeline. Keep
all schedules, observations, numerical uncertainty and information
available to competing forecasts identical. No history-dependent fitting,
bank feedback, or separate force adjustment. Direct conditional E response
and direct C invariance are built in; weak or null emergent C response is
expected for this frozen readout. Neither is independent evidence.

There is a fundamental predictive boundary: given the complete exact
initial state and the full deterministic transition, this null already
computes the apparatus evolution. No independent theory can outperform
that exact prediction on observables of that apparatus. If the downstream
forecast uses only limited registered calibration/readout information,
the mechanics comparator must use that SAME information rather than
privileged weights, and may have nontrivial uncertainty. Freeze both
forecast protocols before any downstream outcomes; use same joint scoring,
and retain the previously required rival families. No distinct,
information-matched discriminating forecast is demonstrated by this
construction. This prevents an instrumentation success from being promoted
as CLAIM-005 evidence. Review 58 confirms that an exact-state matched
mechanics null leaves no independent discrimination for this apparatus:
the imposed E response and direct C invariance cannot establish the
theory. The recommendation is to stop before attempt 003 unless the
maintainer explicitly identifies a separate qualification-only purpose.
A restricted-information predictive-compression study would require a
new, explicitly approved estimand and frozen forecast protocol; it is not
authorized or proposed as a change to this plan. Preserve the negative
records, all instrument progress and this inadequate-discrimination
finding. Do not manufacture a downstream win merely to justify another
attempt.

This submission is a consolidated mathematical readiness screen and
decision boundary, not the runtime adapter, a frozen execution plan or a
new data collection. All original thresholds, claim statuses and locks stand.
