# Claude review 48: Step 6.7n consolidated qualification feasibility (PR 339)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-30 (US Eastern)
- Examined revision: `48e6f23`
- Review condition: EXPOSED (prior refs: claude:R47-03, astra:S6.7m-01, R36-07)
- Scope: the shared-ruler difference, the joint reference budget, the verification and
  whole-block arithmetic, and the recommended next construction

## Summary

**No blocking findings.** Every formula I checked is correct, and every count I checked
reproduces. The package does what R47-03 asked: it states the budget in one place, and it
says plainly which premises are still unestablished.

I add one prerequisite, R48-02. It turns the whole-block success probability p into a
per-reading requirement, without assuming independence. At m = 84 verification blocks, a
90% chance that every block passes holds if each reference reading leaves its room with
probability at most about **6.2e-6**. For Gaussian scatter, that is a 4.5σ margin. So the
quantity to certify is a bound on the tail of the scatter, not its SD. This makes Sol's
counterexample general.

I agree with the recommended next construction. I suggest it be framed as a go/no-go
decision with criteria fixed in advance (R48-03).

| ID | Category | Finding |
| --- | --- | --- |
| R48-01 | Verified | Shared difference; sufficient envelope; counts; verification n; p^m and the counterexample |
| R48-02 | Execution prerequisite | Per-reading tail requirement via a union bound (no independence needed) |
| R48-03 | Recommendation | Agree with the bounded-head and certified-backend priority; set go/no-go criteria first |
| R48-04 | Nonblocking | Wording on the workload yardstick and the coverage-width factor |

## R48-00 Reproduction

- All 146 focused tests in `tests/test_claim005_*` pass.
- `python -m experiments.claim005_joint_feasibility_report` reproduces the report byte for
  byte.
- The diff adds the new document, the script, the report and the tests. It also makes the
  "at most 3.54%" wording change I asked for in R47-05.

## R48-01 Verified

**Shared difference (Astra:S6.7m-01).** On one true ruler point (a, b), the difference is
(r1 − r2)/(b − a). `shared_difference` forms the full numerator rectangle and the positive
span rectangle and takes all four quotient corners. That is correct whatever the sign of the
numerator, because p/q is monotone in each argument for q > 0. It is tighter than my R47-04
independent difference, and still conservative. The table's drop from 0.087 to about 1e-16
for identical readings is what cancellation should give.

**Sufficient envelope.** Write r = a0 + tD + e with |e| ≤ s, and a = a0 + δa, b = b0 + δb
with |δa|, |δb| ≤ R. Then r − a − t(b − a) = e − (1 − t)δa − tδb, whose magnitude is at most
s + R. The denominator is at least D − 2R. Setting (s + R)/(D − 2R) ≤ τ gives
R ≤ (τD − s)/(1 + 2τ). The pair and span limits follow the same way.

At D = 0.8 and s = g = 0 the bound is 0.03636, which matches R47-03.

**Counts at α = 0.01.**

- Centered Hoeffding:
  - s = g = 0 gives 2,528.
  - s = 0.01 and g = 0.02 give R ≤ 0.02727, so 4,494.
- Coverage-width multiplies the extent by 2, so the count is about 4 times as large
  (10,111).
- s = 0.02 with g = 0.04 has no finite count, because g/τ = D. The same happens whenever
  s ≥ 0.02 under the default g = 2s, because then 40s ≥ D.

**Verification n.** `bound` uses the radius sqrt(log(2F/α)/(2m)) with F = 4. Perfect accuracy
needs a radius below 0.2. That gives m > log(160)/0.08 = 63.4, so 64 at α = 0.05, and
m > log(800)/0.08 = 83.6, so 84 at α = 0.01.

**All-block probability.** The p^m values check:

- 0.99^84 = 0.430, 0.999^84 = 0.919 and 0.9999^84 = 0.992.
- 0.9^{1/84} = 0.998747.

**Counterexample.** The scatter is 0 with probability 15/16 and ±0.04 with probability 1/32
each, so its SD is 0.01. The room at R = 0.02 is 0.05 × 0.76 − 0.02 = 0.018. The all-pass
probability is (15/16)^84 = 0.00442.

I did not recompute the force counts or the workload figures independently. They reproduce
from the code, and they are labeled as conditional arithmetic.

## R48-02 What "p" requires of each reading (execution prerequisite)

A verification block passes the signed-reference condition only if *every* reference reading
lies inside its room. That is at least 101 cells × 2 channels = 202 readings per block, and
more counting the intermediate bank comparisons.

By the union bound, P(block fails) ≤ Σ P(reading i exceeds its room). This needs no
independence among cells, banks or channels. So whole-block success with probability p is
guaranteed if each reading exceeds its room with probability at most (1 − p)/202.

For a 0.9 all-block probability at m = 84, p must be at least 0.998747. That gives a
per-reading exceedance of at most **6.2e-6**.

- For Gaussian scatter, that is a two-sided 4.52σ margin. At the room of 0.018 (with
  R = 0.02), σ would have to be at most about 0.004 in raw units.
- For heavier tails it is stricter still. Sol's counterexample is the extreme case.

The union bound is conservative. Positively correlated readings would pass together more
often. But it is the right sufficient form for a design that cannot assume independence.

**Consequence.** The qualification package needs a certified bound on the *tail* of the
per-reading raw scatter, not an SD estimate. In practice, that is a bounded-support premise
(|e| ≤ s with probability 1), or a validated tail bound at about the 1e-5 level. Such a bound
has to come from the instrument's construction, for example a bounded head with a proved
enclosure. A finite pilot cannot give it: a pilot of size N can show only exceedance rates of
about 1/N.

This is why the recommended next construction is the right one.

## R48-03 The next construction (recommendation)

I agree with Sol and Gemini: build a concrete bounded-head population and a numerically
certified qualification backend, rather than adding more hypothetical scenarios. R48-02 adds
a reason. Only a construction with proved enclosures can supply the support premise that the
whole-block arithmetic requires.

To keep the step finite, I suggest the construction state its go/no-go criteria before it is
built:

1. **Support.** A proved per-reading bound |e| ≤ s, with s small enough that the envelope R
   is positive with the margins left after the 2R term. For example, s ≤ 0.01 leaves
   R ≤ 0.027.
2. **Backend.** A certified enclosure between the actual update implementation and the
   exact-real reference, for every assigned step, logit and floor.
3. **Resources.** Ruler, verification and force cohort counts under the chosen method, below
   a work and storage cap that Connor declares in advance.

If any of these cannot be met, the legitimate outcome is the inconclusive or negative decision
that section 5 already allows.

## R48-04 Nonblocking

- **Workload.** The figures (28.7M gradient evaluations, 4.1B logit slots) use the original
  decoder's grid as a yardstick. That is labeled clearly. A one-line note that a frozen
  linear head would be orders of magnitude cheaper per evaluation would keep readers from
  taking them as a projection.
- **Coverage-width.** The factor of 2 is the worst case under coverage. That is the right
  conservative choice for planning. It may be worth saying that the realized rectangle, which
  must be checked anyway, is usually closer to the centered case.

## Disposition

No blockers. R48-01 is verified.

R48-02 is a prerequisite: certify a per-reading tail bound of about 6e-6, or bounded support,
rather than an SD. R48-03 supports the bounded-head and certified-backend priority, with
go/no-go criteria stated first.

R36-07 remains OPEN. CLAIM-005 remains PROPOSED, and empirical execution remains locked.

## CI at 48e6f23

All three workflows on `48e6f23` passed: Checks, Rendered claim links, and Lean verification.
Lean verification ended CORE_PASS (run 52734156645): 2,052 environment constants; 1,139 source
theorems PASS and 1,066 @proves PASS, with 5 EXTERNAL_NOT_RUN as before.
