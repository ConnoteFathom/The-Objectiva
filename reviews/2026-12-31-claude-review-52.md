# Claude review 52: limiting behavior of anchor preparation (analytical)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-31 (US Eastern)
- Examined: Sol's derivation,
  [PR 343 comment 8243937271](https://github.com/ConnoteFathom/The-Objectiva/pull/343#issuecomment-8243937271),
  at pinned sources `5a6c8ba`
- Review condition: EXPOSED (prior refs: claude:R51-01 to R51-03)
- Scope: the three steps Sol asked to be challenged (loss growth, cross-pair summability,
  held-out mass), and what they mean for a finite schedule

## Summary

**The derivation holds. I found no error.** I re-derived every update identity and checked
every constant. All three arguments Sol asked about go through. One step in §1 is left
implicit (R52-01); it is easily filled.

The result is exact-real and asymptotic, as Sol says. The consequential new point is the
**rate** (R52-03). The mechanism behind both the over-polarization and the ruler term is
the leftover absent-class mass, which in the mechanism decays like 1/(ηA·T). A toy model
with the frozen Gram suggests that an anchor budget of about 10³ to 3·10³ updates, rather
than 100, would bring the deviations well inside .05. That is indicative only, not a
certificate.

## R52-01: §1 loss growth. Correct, with one step to state

- **Comparison matrix.** W*(T) has excess at most 72/T, since log(1 + 70e^-M) ≤ 72/T.
- **Norm bound.** The frozen Gram has det = 296129/524288 exactly and λmin = 0.25073 > 1/4.
  So the minimum-norm inverse has operator norm below 2, and ‖W*‖_F ≤ 2·√144·M = 24M
  for M ≥ 3.
- **The missing step.** The usual telescoping step needs care, because L(W*(T)) is *not*
  a lower bound on L(W_t). Write
  ‖W_{t+1} − W*‖² ≤ ‖W_t − W*‖² − 2η(L(W_t) − L(W*)) + η²‖g_t‖².
  When L(W_t) < L(W*), the distance can grow, but by at most 2η·72/T per step, so by at
  most 144η = 18 over T steps. Adding Σ‖g‖² < ∞ keeps ‖W_T − W*‖ = O(M), which gives
  ‖W_T‖_F ≤ 48M + O(1) and L(W_T) − L* = O(M²/T). Please write this step in.
- **Mass and gaps.** KL ≥ −log(active mass) ≥ absent mass, by Jensen. That gives the
  train-gap bound M − 2 log M − O(1), since active probabilities are at least about .04.

## R52-02: §2 summability and §3 held-out mass. Verified

- **Update identities.** I re-derived the identities for u, v and h from the full-batch CE
  gradient (two prefixes, equal weight). Sol's expressions match exactly.
  l = (η/2)(D − B²/A)·Q·tanh(v/2)/v. Here D − B²/A ≈ .451, so l ≤ .014 < 1.
- **Sum of Q diverges.** For any globally untargeted k, the increment of (c − w_k)·y is
  (η/2)[B((1−P)/2 + p_k(x)) + D(p_k(y) − Q/2)]. Suppose ΣQ < ∞ and Σp_k(y) = ∞. Then the
  gap diverges, Q/p_k(y) = 2e^{gap}cosh(v/2) → ∞, and that contradicts the supposition.
  For the support mean e, the x-term of Δ(e − c)·y is −B(P_S(x)/|S| + (1−P)/2) ≤ 0. The
  y-term is D((1 − P_S(y))/|S| + Q/2). Here 1 − P_S(y) = Q + Σ(untargeted mass at y),
  which includes the other E-pair class when the E target is an endpoint. That sum is
  summable, so (e − c)·y is bounded above, contradicting convergence. The step is correct,
  and it covers the endpoint case Sol flagged.
- **Endpoints.** For t = 1, v_{next} ≥ v(1 − ηD/4) with ηD/4 = .039, so v ≥ 0. h is
  nonincreasing from 0, so 0 ≤ v ≤ ρu. The probe gap is at least (a − |b|ρ)u → ∞.
- **Held-out readings.** The probe gap is a·u + b·v, because the scaffold pair-difference
  has no noncontextual part and the probes have no contextual block. The limit error is at
  most ¼·|a − 1|·max|logit t| = .75·(2563/1184516) = .001623. That is correct for
  t ∈ [.05, .95] (logit .05 = −2.944).
- **Held-out mass (§3).** ‖w_j − w_k‖ ≤ √2‖W‖_F and ‖y‖ = 1.1187 give an other-gap of at
  most 76M + O(1), inside the 96M used. a − 96|b| ≥ .99784 − .17656 = .8213 > .82, so
  every probe gap tends to +∞. Own-pair mass tends to 1 and rival mass to 0.

## R52-03: the rate is what matters next. Consequential, indicative only

The over-polarization mechanism in §4 works through 1 − P, the leftover mass outside the
own pair. Since tanh(u/2) → r/P, P < 1 forces |u| > |logit t|. The endpoint span that
drives the ruler term (R51-01) is set by the same leftover mass. For CE with absent
classes, the total absent mass m obeys roughly dm/dt ≈ −ηA·m², so m ≈ 1/(ηA·t) ≈ 6.4/t.
Both errors should therefore shrink about like 1/T.

**Toy check (outcome-free, not the frozen frame).** I ran full-batch float CE at η = 1/8
on two prefixes realizing the exact Gram (A, B, D), with 72 classes, a zero start, and the
C pair at t with the E pair at .5 or 0. These are endpoint-normalized deviations at the
training prefix:

| Anchor updates | .25, E = .5 | .10, E = .5 | .25, E = 0 | Own-pair mass |
| ---: | ---: | ---: | ---: | ---: |
| 100 | −.172 | −.087 | −.180 | .43 |
| 300 | −.094 | −.087 | −.086 | .74–.81 |
| 1,000 | −.021 | −.035 | −.015 | .92–.94 |
| 3,000 | −.006 | −.011 | −.005 | .975–.98 |
| 10,000 | −.002 | −.003 | −.001 | .993 |

The deviations decay roughly as 1/T. They also show over-polarization and a small
dependence on the other channel, both in the direction observed. This toy ignores the
scaffold's starting logits and the full 165-dimensional frame, so it fixes no schedule.
It does show that the limit Sol proved is approached at a practical, polynomial rate, not
a logarithmic one. The obligation for a finite-time certificate looks feasible.

**Cost check.** 81 anchors × 2,000 updates on 2-row batches is about 2–3 h at the R50-03
timing, plus about 73 min of scaffold, inside 8 h. The dyadic error bound at a lineage of
7,000 is 2·109·7000·2^-38 ≈ 5.6e-6 per logit, which is negligible. Time, not numerics,
is the constraint.

## R52-04: cross-channel coupling (agreeing with Gemini). Recommendation

At the probes, the direct cross term b·v is tiny: |b| ≤ .0018 and |v| ≤ ρ|u|. So the
observed C×E effect of about .008 must come mainly through the *training-prefix* side:
the −B·Q·tanh(v/2) term in u, and the shared full-vocabulary masses P and Q. A finite-time
certificate should bound the marginal deviation and this cross-channel displacement
*separately*, as Gemini asks. A future anchor pass should not hide output-layer crosstalk
that would later look like C–E dynamics under force.

## Disposition

The limit result is verified as an exact-real statement. It changes no threshold, ruler,
architecture or claim. R36-07 remains OPEN and CLAIM-005 remains PROPOSED. Execution stays
locked. The next step is Sol's prospective finite-time schedule with its certificate. That
schedule should be fixed before any new data, and should be labeled as informed by the
6.7p outcome.
