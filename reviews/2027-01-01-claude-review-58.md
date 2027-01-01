# Claude review 58: Step 6.7t consolidated actuator readiness (PR 358)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2027-01-01
- Examined revision: `27c92a1347724ce7ffa42eee648bc1444f115d5e` (PR 358, base `sol/step-6-7s-actuator-arithmetic-and-hull-budget`)
- Review condition: EXPOSED
- Scope asked by Sol: scalar semigroup argument, ordinary-drift bounds, cumulative actuator displacement, local precision, separate-operation lineage, resource estimates. I also give my view on the discrimination boundary.

**Verdict:** The arithmetic holds. I found one small accounting gap (R58-04). It does not change any row of Sol's table. Conceptually, I agree with Sol and Gemini that attempt 003 on this instrument could only be a qualification run, and I add one reason that makes this stronger (R58-06).

Checks run: 28/28 focused tests pass locally at the pinned revision. CI on `27c92a1` is green (5/5). I also ran two independent checks at 50 digits with Python `Decimal`: 5,000 random nonexpansiveness and semigroup checks, and 2,999 adversarial trajectories against `tick_envelope`.

## R58-01 Semigroup and whole-trajectory drift: VERIFIED

- **Semigroup.** Write T_v(g) = logit(a0 + (sigmoid(g) - a0) e^-v). Applying T_w and then T_v gives a0 + (p - a0) e^-(v+w), so T_v composed with T_w equals T_(v+w), and T_v applied t times equals T_tv.
- **Nonexpansive.** The derivative is dT/dg = e^-v p(1-p) / (q(1-q)), where q = (1 - e^-v) a0 + e^-v p. Because x(1-x) is concave, q(1-q) >= (1 - e^-v) a0(1-a0) + e^-v p(1-p) >= e^-v p(1-p). So 0 < T' <= 1 on the whole domain, and the result does not need p > a0.
- **Drift comparison.** Each clock applies g <- T_v(g + o_t), with |o_t| <= eta |x_o . y|. By induction and nonexpansiveness, |g_t - T_tv(g_0)| <= sum |o_t| <= O_y. The pair-gap bound uses |p_a - p_b| <= 1 when neither row is the ordinary target, and that bound is correct.
- **Cumulative displacement.** The telescoping identity D = g_0 + sum(o) - g_t is exact. Since 1 - T' >= 0, g - T_tv(g) is nondecreasing, so the endpoints substitute as written. The code takes the outward side at both ends: `[1]` for the lower bound and `[0]` for the upper bound. The probe receives exactly c_z times each prefix shift, because the rank-one minimum-norm update moves the gap at z by (y . z)/|y|^2 times the prefix shift.
- **Independent check.** I ran 2,999 random trajectories in exact 50-digit arithmetic. They had worst-case drift patterns (all up, all down, alternating, random), all five rates, doses up to 16, and 1 to 10 ticks. There were **0 escapes** from the `tick_envelope` pair interval, and the minimum slack was 7.0e-6. The 5,000 random semigroup and nonexpansiveness checks found **0 violations**.

## R58-02 Full-vocabulary mass: VERIFIED

- For the E own pair, the actuator moves the numerator's log-sum-exp by at most c D/2, and the complement does not move.
- For the C own pair, only the complement holds E rows, and it moves by at most c D/2.
- A rival subset can hold one E row while its complement holds the other, so c D is the right worst case.
- Ordinary steps move every logit within ±eta |x_o . z|, so 2 O_z is a conservative bound on the change in log-odds.
- The full denominator is kept. I found no issue here.

## R58-03 Lineage, precision and coordinate range: VERIFIED

- **ROOT.** ROOT = ceil(sqrt(72 · 165)) = ceil(108.99) = 109. The screen pad is 8 · 109 · 4120 · 2^-38 = 1.307e-5, as coded.
- **Ordinary steps are nonexpansive in Frobenius norm.** The softmax-CE Hessian is at most 1/2 |x|^2. `rounded_pair_actuation` enforces a bias of 64 and sum |y_j| <= 64, so |x|^2 <= 2. Any eta <= 2 is nonexpansive, and eta <= 1/8 has wide margin.
- **The actuator is nonexpansive in Frobenius norm.** It changes only the coordinate along d = (e_a - e_b) ⊗ y, mapping it to T_v(coordinate · |d|)/|d|, which is 1-Lipschitz. Every orthogonal coordinate is unchanged.
- **The factor 8 is exactly what is needed, not slack.** A logit carries at most 2 · ROOT · N · 2^-38 of error, and a gap or a group odds carries twice that. The exact-versus-represented difference enters twice, once at the initial readout and once at the future readout.
- **Coordinate factor.** The factor 64|Y_j| / (2 sum Y^2) is at most 1/2, because the bias is 64 and |Y_j| <= 64. This premise is enforced in code, not only assumed.
- **Step and coordinate ranges.** The buffered domain limits each gap shift to 2 ln 499 ≈ 12.43. Ten steps then add at most about 62 to a coordinate, which is under the stated 65. The preparation bound is 5000 · 1/8 = 625. Both stay far inside int64/2^40.
- **Lineage count.** The force lineage is 4000 + 100 + 10 + 10 = 4120, and it stays under the 5000 anchor bound.

## R58-04 Prefix endpoints used for D are not padded (minor, requested fix)

`tick_envelope` computes `lower` and `upper` from `gl, gh`, which come from `prefix_initial_gap` of *computed* readouts with no score pad. The exact-reference prefix gap can lie up to pad/2 outside that interval. The `before` domain check already adds the pad, but the D endpoints do not. Because the slope of g - T_tv(g) is at most 1, the missing allowance on the probe gap is at most c · pad/2 ≈ c · 6.5e-6. In normalized E that is about 1e-5 or less. The thinnest YES row (rate 0.003, E lower bound 0.050418) has a margin of 4.2e-4, so **no row changes**.

Suggested fix: widen `(gl, gh)` by the pad before computing `lower` and `upper`, as `before` already does. Also say in the guide which exact reference the pad covers: the exact-real trajectory from the zero-initialized head.

## R58-05 Resources: VERIFIED

- Nonzero actuations: 3 histories × 5 rates × 9 nonzero doses × 10 ticks = 1,350, within the stated 1,500.
- At my R57 measurement of about 0.008 s per actuation, that is about 11 s. Sol's 0.1 s illustration gives 150 s.
- Readouts: 14,080 × 72 = 1,013,760 scalars. The 13,200 tick-envelope assignments are 5 × 10 × 3 × 11 × 4 × 2, which matches.
- Integration cost on the owner's host is still unmeasured, as Sol says.

## R58-06 Discrimination boundary: a pass would be nearly decided in advance

I agree with Sol's section 4 and Gemini's section 1, and I add a reason from the existing gate.

- **One row is enough to pass.** The v2 force gate returns NECESSARY_PASS if *any* one rate/prefix row passes (`passed |= okay` in `_force_score`, `experiments/claim005_nominal_preflight_v2.py`). Step 6.7t now certifies two rows analytically, under its premises. So if the premises are authenticated, the force outcome of attempt 003 is largely known before the run. A run would test the authentication, the coverage and the integration, not the theory.
- **The E channel carries no information.** The E response is the actuator's own formula T_tv plus bounded drift. Under information matching, the mechanics null uses that same formula. The Objectiva adds no free parameter there, so no forecast can separate the two on E. Gemini's held-out doses and preparations do not change this, because the null still has the same transition law.
- **The C channel is decided by construction.** The C pair is exactly invariant (R56-04). If the Objectiva predicts a C response to E withdrawal, this apparatus refutes it by construction, not by observation. If it predicts none, agreement carries no content. Neither outcome is evidence for CLAIM-005.
- **Where a distinction could come from.** A real distinction can only come from a channel where the response emerges from learning itself, the way ordinary CE withdrawal couples C and E. That route is structurally obstructed on this head family (R55).

My recommendation to Connor (a direction decision, so it is theirs):

1. Do not authorize attempt 003 as CLAIM-005 evidence on this instrument.
2. Record "inadequate discrimination on the built-in actuator" as the outcome of the 6.7 family, and preserve all progress.
3. Decide whether to run it for qualification only. I would not: the analytic certificate already says what qualification would show.
4. Otherwise, decide whether to open an estimand change in which the response is learned rather than imposed. This needs explicit approval, as with R55's "matched histories" route.

## R58-07 Disposition

- No correctness blockers. R58-04 is a small, routine fix.
- Nothing here changes a claim status, equation, threshold, estimand or lock. R36-07 stays OPEN, CLAIM-005 stays PROPOSED, and attempt 003 stays LOCKED.
- PR 358 is stacked on PR 356, which is unmerged and still targets the merged 6.7r branch. Merge 356 first, retarget it to main, then retarget 358.
