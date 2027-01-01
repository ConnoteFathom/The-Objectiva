# Step 6.7r — A prospective prefix-local force actuator

**Design only.** No trajectory, archive readout, calibration fit, population
registration, execution authorization, change to CLAIM-005, or change to the
governing model is made by this construction. This document proposes a
separate control instrument; the original CE withdrawal mechanism and its
historical qualification records are retained. The alternative is not
adopted. It does not establish R36-07.

## 1. Why this construction is worth considering

A commanded withdrawal dose and the measured logarithmic activation contrast
are distinct. A CE withdrawal gradient and the transformation from logits to
activation can both depend on the state of the learner. Choosing a different
learning rate or rescaling each history to make it agree is not a general
solution to that confound.

Consider an actuator calibrated at exactly **one training prefix**, using a
single anchor obtained by the existing independent fit procedure, without
access to scored measurement banks, held-out targets, history identifiers,
post-intervention observations, or Objectiva trajectories. This is a control
intervention, not a claim that an ordinary learner spontaneously implements
the required force. No other preparation, architecture, ruler, measurement
threshold or comparison is changed. Changing the intervention changes the
instrument population; inference must be scoped accordingly.

The question is whether training-prefix control transfers to independently
observed activation with the original measurement and force criteria intact.
A successful construction check gives no evidence for the very property that
the actuator imposes. The original learning-mechanics rival remains, and the
exact **new** actuator plus ordinary training and rehearsal becomes an
additional mandatory comparator supplied with the same actuator as the
Objectiva. The original downstream predictions and their joint comparisons
are not replaced by qualification.

## 2. Exact finite-dose map, not a fitted gain

Use augmented feature vectors, the E-pair rows indexed by + (yes) and -
(no), and a single withdrawal training feature y. First apply the same fixed
ordinary stateless SGD update to sham and all dose arms. Let W be this common
post-ordinary head; for sham the following actuator is the identity.

Write s_y = (W_+ - W_-) y and p_y = sigmoid(s_y). Choose a single anchor
a0 from the independently fitted ruler according to a prospectively fixed rule
(e.g. the center of the absent-anchor enclosure). It is not selected for
favorable transfer, and its uncertainty is retained by the independent
measurement. Require 0 <= a0 < p_y < 1.

Let v >= 0 be the **commanded exposure**, fixed across histories. A possible
parameter convention is v = rho*u with dose u and the same common candidate
rate rho. This convention must be separately registered; it is not selected
or validated by this document. Apply

    p_y^+ = a0 + (p_y-a0) exp(-v)
    delta = logit(p_y) - logit(p_y^+) >= 0
    W_+^+ = W_+ - delta*y/(2 ||y||^2)
    W_-^+ = W_- + delta*y/(2 ||y||^2)

and leave every other row unchanged. The added weight change is the
minimum-Frobenius-norm perturbation confined to these two E rows that changes
the training-prefix pair gap by -delta: Cauchy-Schwarz on the projection
along the vector (y,-y) proves this. It is a finite attenuation command in
log-offset probability, not an infinitesimal gradient approximation. No
per-history conversion coefficient is fitted. The state dependence is explicit
feedback internal to the command; no measurement from scored probes is used
to choose delta.

The logarithmic training-prefix contrast relative to the sham is exactly
v/dt when measured against a0. This is **BUILT_IN / QUALIFICATION_ONLY**.
It cannot count as evidence for CLAIM-005. At every tick the ordinary
component and the actuator must be recorded separately. We do not impose any
target trajectory or schedule contingent on measured C or A. In particular,
this operator is not the old CE withdrawal objective. Neither its calibration
nor its exact no-direct-C pair-logit displacement deserves independent
predictive credit.

If the command is outside the certified prefix domain, report the affected
assignment as a failure/inconclusive case according to a reviewed complete
inventory rule; do not clamp, drop, or adjust it by history.

## 3. Transfer to independent probes

For any fixed E readout z, put c_z = y.z / ||y||^2 and let s_z be its
post-ordinary sham pair gap. The actuator changes s_z to s_z - c_z delta.
The independent readout uses the original ruler with absent anchor a and
established anchor b, E=(sigmoid(s_z)-a)/(b-a). For a positive command,
define f_a(g)=p(1-p)/(p-a), p=sigmoid(g). Exact real arithmetic gives

    D_z = (1/dt) integral_0^delta c_z f_a(s_z-c_z*t) dt
    v   =        integral_0^delta     f_a0(s_y-t) dt

provided both paths stay in the positive domain. Thus the independent
conversion D_z/(v/dt) is a weighted average of

    R(t) = c_z f_a(s_z-c_z*t) / f_a0(s_y-t).

This equals one exactly for identical gaps, c_z=1 and a=a0; it need not
equal one otherwise. The actuator does not read or correct this discrepancy.
The full vocabulary mass and the original strict trajectory floor remain
independent and may fail. Even though the conditional C pair gap is unchanged
by the ideal rank-one intervention, unconditional C and E pair masses can
change through the shared denominator.

The fixed contextual encoder in the reviewed candidate (ordinary role
wording; source geometry only, no heads) gives y.y = 2563/2048. The Gram
ratios for probe_fit, bank1, bank2 and reference respectively are 5123/5126,
5123/5126, 2562/2563, 2562/2563. These can be independently recomputed from
the signed hash buckets and the fixed task and augmented-bias coordinates.
This proximity to one is a useful geometric opportunity, **not** a
guarantee of small prefix-to-probe logit mismatch; preparation and actual
numerical correspondence still determine the latter.

### A rational sufficient transfer certificate

Suppose over each complete relevant path and its intervening values:

* c_z > 0;
* |s_z-s_y| <= m, 0 <= delta <= d;
* |a-a0| <= B, 0 <= a,a0 <= A < 1;
* sigmoid(g)-max(a,a0) >= l > 0 for every interpolated gap g.

Both path endpoints suffice for this final analytic floor if the gaps vary
affinely and the same maximal absent anchor is used; actual registered
measurement points must satisfy the unchanged floor and unit domain too.

Differentiate log f_a:

    partial_g log f_a(g) = -p-a(1-p)/(p-a)
    partial_a log f_a(g) = 1/(p-a).

Hence |partial_g log f_a| <= 1+A/l and |partial_a log f_a| <= 1/l.
With |log c_z| <= |c_z-1|/min(c_z,1), we have

    |log R| <= S
    S = |c_z-1|/min(c_z,1) + (1+A/l)(m+|c_z-1|d) + B/l.

For S<1, exp(S)<=1/(1-S) and exp(-S)>=1-S give the uniform relative
transfer error epsilon=S/(1-S). For S>=1 this helper returns no useful
certificate. A failed sufficient certificate is not an impossibility proof.

If every relevant exact contrast for dose u lies inside
k*u*[1-epsilon, 1+epsilon], k=v/(u*dt)>0 fixed, then the true pooled
unit conversion lies in k*[1-epsilon, 1+epsilon]. Both the history
unit separation and the residual from proportionality have enclosing
absolute radii 2*epsilon*k and 2*epsilon*k*u, respectively. The fixed
margins therefore have a sufficient exact-real condition

    2*epsilon <= 0.1*(1-epsilon)  (epsilon <= 1/21)
    2*epsilon*k*u_max <= 0.05.

This constructs conservative mathematical bounds; it does **not**
automatically guarantee that the existing interval scorer passes.
Numerical enclosure excess, simultaneous coverage and actual per-assignment
domain/mass requirements remain, and the actual reviewed gate must be applied
without change. For example, artificial inputs c_z=5123/5126, m=0.001,
d=1, B=0.0001, A=0.01, l=0.04 meet these sufficient inequalities at k=1
and u_max=1.4, but not at u_max=16. All values other than the geometry are
illustrations, not estimates or design choices for a prepared population.
Large prefix/probe gap mismatch supplies an explicit counterexample: the
calibrated training prefix can coexist with substantially different probe
conversion. The arithmetic tests retain this counterexample.

## 4. Numerical and statistical feasibility

A finite-dose map has a useful nonexpansive property. Write r=exp(-v),
q=r*p+(1-r)*a0 and T(s)=logit(q). Then

    T'(s) = r*p(1-p) / [q(1-q)].

Concavity of p(1-p) gives q(1-q) >= r*p(1-p)+(1-r)*a0(1-a0),
so 0 <= T'(s) <= 1. This is exact real arithmetic on the full scalar
interior, also at v=0. The rank-one actuator is identity in orthogonal
parameter directions and contracts the pair-gap direction, hence is
nonexpansive in Frobenius norm for fixed y,a0,v. Composition with an
appropriately nonexpansive ordinary SGD map preserves this property. A
certified local numerical error in each of the two separate operations
would therefore accumulate additively, not geometrically. We have not
implemented or certified the actual dyadic head update. At a future
construction it must enclose exp/logit and the rounded pair-row update,
bind independent ruler provenance, check the domain at the quantities
actually used, and regenerate a complete numerical error budget.

Nonexpansiveness does **not** itself provide a small force-displacement
support. If the sham prefix probability is bounded uniformly above by
p_max<1, the exact gap shift satisfies

    delta <= v/(1-p_max)

because the instantaneous gap derivative along the attenuation path has
magnitude (p-a0)/(p(1-p)) <= 1/(1-p_max). Without a positive separation
from one, no such uniform bound follows. Neither that separation nor the
prefix/probe mismatch, independent anchor error, probability mass, or
activation floor is established for the proposed population. No sample
size or power claim is made. Two endpoint branches may also have
very different denominator mass despite identical conditional target
calibration. The original population confidence gate remains unpassed.

## 5. Decision and stopping criteria

This is one candidate for explicit adversarial examination, not a commitment
to pursue endless actuator variations. It preserves the observable force
contrast, fixed histories, signed reference policy candidate and acceptance
thresholds. It changes the intervention mechanics, and any resulting
scientific conclusions are scoped to that intervention. Whether downstream
features remain meaningful against exact actuator-plus-learning comparators
needs examination **before** building another runner.

Review obligations:

- Claude: check the finite-dose map, minimum-norm update, nonexpansiveness,
  transfer and displacement-support calculations; identify feasible
  geometry, anchor and mismatch requirements prospectively.
- Astra: try to falsify the transfer bounds, especially floor, mass,
  anchor mismatch, and interval excess; assess whether qualification
  would be manufactured even at independent probes.
- Gemini: determine whether this is a scientifically adequate new
  intervention, precisely which relations are built in or potentially
  emergent, and which claims and comparisons remain admissible.

Only continue to a separate executable design if (i) the original downstream
questions remain discriminating against frozen same-actuator comparators,
(ii) relevant support/measurement coverage and a credible numerical plan
can be specified without fitting or selecting favorable histories, and
(iii) the instrument can plausibly fit the established resource limits.
Otherwise record this intervention as unestablished or inadequate, not
a reason to weaken the gate or promote the claim.

The arithmetic module and synthetic tests intentionally have no trainer,
archive reader, empirical runner, authorization writer, or dependencies on
model outcomes. No state-dependent control based on the scored bank
observations is proposed. Adoption, any empirical sample registration,
execution, and status changes remain separately gated by the maintainer.
