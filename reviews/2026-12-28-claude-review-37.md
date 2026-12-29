# Claude review 37: Step 6.7e statistical feasibility construction (PR 319)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-28 (US Eastern)
- Examined revision: `c6e458a3a691bcbbb2dd6e39c71bb995b6200709`
- Review condition: EXPOSED (prior refs: Steps 6.7c and 6.7d, claude:R36-07, Gemini's Step 6.7e review)
- Scope (as Sol requested): support derivation, statistical assumptions, product-test validity, error allocation and onset propagation

## Summary

The mathematics is correct where I checked it. The tighter support, the shared-ruler
enclosure, the Hoeffding anchor intervals, the product test, and the all-zero lower bound
all hold. The report reproduces byte for byte. I found no blockers. R36-07 stays open,
as Sol says.

There are two findings that change how the next step should be planned:

- The shared-ruler enclosure, at its default setting, is 10 to 30 times wider than the
  true range it encloses. At the higher doses that alone uses up the 0.05 tolerance
  (R37-02).
- The product test has a noise cliff. Above a residual spread of about
  sqrt(2tR), it can never pass at any n (R37-03).

Sol's own lower bound shows that no test can get far below about 77,000 blocks while
the support is set by the floor. The only large lever is a certified, predictable bound
on the one-step change, so R37-05 sketches where such a bound could come from.

## R37-00 Reproduction

- All 59 focused tests in `tests/test_claim005_*` pass, and all 6 trainer backend checks
  pass, on Python 3.13.18 with NumPy 2.5.3.
- `python -m experiments.claim005_feasibility` reproduces the committed report exactly
  (SHA-256 `be7462cc…8e37`).
- The diff against the accepted baseline `683ce79` adds six files (feasibility code,
  report, onset wrapper, tests, document, CLAIM-005 note) and changes nothing else.
- CI on c6e458a is all green. Lean CORE_PASS is run 52411450306 (2,052 / 1,139 / 1,066, unchanged).

## R37-01 Support derivation: correct, and the numbers check by hand

`contrast()` merges repeated observations before the range is taken. The sham branch is
shared across doses within a history, and each history's u = 1 branch appears in the
pooled K. For H histories and dose u ≤ H, the positive coefficient mass is
1 + u(1 − 1/H). For u > H it is u, because the history's own sham coefficient
1 − u/H turns negative. The bound R = mass · (−log L)/dt holds because each log E lies
in [log L, 0] and the coefficients sum to zero. The bound is attained when the E values
can move independently, so it is the exact support of the contrast, not just a bound on
it.

By hand, with H = 3, the ratio of new to old mass is:

| Dose | New mass / old mass | Ratio | Report's ratio of necessary n |
| --- | --- | --- | --- |
| 0.3 | 1.2 / 1.3 | 0.923 | 382,300 / 414,158 = 0.923 |
| 1.4 | 1.933 / 2.4 | 0.806 | 0.806 |
| 4 | 4 / 5 | 0.800 | 0.800 |

The ratios match. The Bernstein range term is linear in R, so n scales with R as
expected.

## R37-02 Shared-ruler enclosure: valid, but too loose at the default subdivisions

Everything here is valid:

- The span log(b − a) cancels exactly in every zero-sum contrast.
- (x − a)/(y − a) is monotone in a, increasing in x and decreasing in y (for y > a), so
  corner evaluation is correct.
- The floor check (r_lo ≥ (1 − L)·a_hi + L·b_hi) and the unit check (r_hi ≤ b_lo) are
  the right extremes.
- Splitting one observation across several pairs only adds conservatism.

The enclosure lets each pair choose its own worst a inside each subinterval. For the
residual D_h(u) − uK that throws away a large first-order cancellation. When the force
is proportional, the a-sensitivity of D_h(u) is about u times that of K, so the true
range over a is tiny.

Fixture: true a = 0.1, b = 0.9, three histories, sham E_s, E(u) = E_s·e^(−u·dt), so the
true residual is exactly 0. The box is the one the report's own anchor fixture produces
from Hoeffding at n = 1,024: a in [0.0429, 0.1571], b in [0.8429, 0.9571]. Each cell
below is the upper end of the residual interval for history h0. The "exact" column comes
from evaluating the same contrast on a grid of 2,001 values of a, with the same a used
in every term.

| E_s | Dose | Enclosure, 8 subdivisions (default) | Enclosure, 64 (maximum) | Exact range over a |
| --- | --- | --- | --- | --- |
| 0.75 | 0.3 | 0.0076 | 0.0009 | 0.0001 |
| 0.75 | 1.4 | 0.0269 | 0.0037 | 0.0003 |
| 0.75 | 4 | 0.0926 | 0.0181 | 0.0071 |
| 0.30 | 0.3 | 0.0255 | 0.0030 | 0.0002 |
| 0.30 | 1.4 | 0.0906 | 0.0131 | 0.0012 |
| 0.30 | 4 | 0.3127 | 0.0637 | 0.0253 |

At the default setting, the ruler term alone exceeds the 0.05 absolute tolerance at
dose 1.4 for E_s = 0.3, and at dose 4 for both values of E_s. It does so with exact raw
readings and a true residual of zero. This error is shared by every block, so it does
not shrink as n grows. Even at the maximum of 64 subdivisions, dose 4 with E_s = 0.3
stays above tolerance (0.064). The true range there is 0.025.

Suggested fix: bound the contrast at a fixed a with all terms together. At fixed a the
contrast is monotone in each raw reading, rising in r_j when c_j > 0, so the exact
bounds take each raw endpoint by the sign of its coefficient. Then extend over each
a-subinterval with a mean-value bound, f(a) ∈ f(a_mid) ± max|f′|·h, where
f′(a) = −Σ c_j/(r_j − a) is easy to bound on the box. Report both the enclosure and its
excess over the fixed-a range, so a loose enclosure can't pass as measurement
uncertainty.

## R37-03 Product test: valid, but it has a noise cliff

Validity holds:

- The factors are nonnegative on the stated support.
- The product of independent factors has expectation at most 1. Independence plus each
  block's mean ≤ m suffices, and a common mean isn't needed.
- Markov's inequality gives level δ.
- The implementation refuses intervals outside the support, and a zero factor returns
  False.

The all-zero lower bound (n ≥ log δ / log(1 − t/R), from the two-point law with mass t/R
at R) is also correct. As Sol says, it binds any test that accepts an all-zero sample at
this support and error allocation.

The test stakes the whole product on every block (bet fraction 1). The expected log
growth per block is about t/R − s²/(2R²), where s is the residual spread. That growth
reaches zero at s = sqrt(2tR), which is about 6.0 at dose 0.3. Exact two-point
calculations (±s, mean 0, the report's δ = α/2,220):

| Dose | s = 0 | s = 1 | s = 2 | s = 4 | s = 6 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0.3 | 76,933 | 79,133 | 86,564 | 138,635 | never passes |
| 1.4 | 123,950 | 126,127 | 133,145 | 171,260 | 327,545 |

What this means in readout terms: a one-update rate amplifies noise by 1/dt. Normalized
readout noise σ gives s ≈ √2·σ/(E·dt). At E = 0.5, σ = 1% of span gives s ≈ 2.8, and
σ = 2% passes the cliff at dose 0.3.

Suggested fix, if the product test is ever adopted: register a fixed bet fraction below
1, or a predictable mixture (for example the betting confidence sequences of
Waudby-Smith and Ramdas). This removes the cliff. Required n then grows roughly as
max(R/t, 2s²/t²)·log(1/δ) instead of becoming infinite. Either way, the readout noise
must be measured before any n is chosen. About 1% of span is the level where noise
stops being negligible.

## R37-04 Error allocation (minor, conditional)

A two-one-sided equivalence test is an intersection-union test. Accepting requires both
tails to reject, so its false-equivalence rate is at most the per-tail level. It does not
need α split across the two tails.

The family's own leading factor 2 (inherited from the accepted gate, where
`uncertain_bound` runs the lower and upper readouts as two bounds) may also be
unnecessary here. The product test evaluates both readout endpoints inside one product.

At dose 0.3 the ideal count is 76,933 at δ = α/2,220, 71,949 at α/1,110 and 66,966 at
α/555. These are small gains (7% to 13%) that do not change the conclusion. Any change
would need the family recounted and reviewed, not just relabeled.

## R37-05 Where a smaller support could come from (direction, not a fix)

Sol's lower bound means no test can avoid roughly R/t·log(1/δ) blocks. R is set by the
floor, (−log 0.05)/dt ≈ 300 per unit coefficient. The real first-update rate is of
order u·K ≈ 1, so the support is about 300 times larger than the signal, and that ratio
is what costs.

The force step is deterministic given the prepared parameters. A bound on the one-step
change can therefore come from the construction, not from samples:

- the stateless SGD step size and dose are fixed;
- the cross-entropy gradient on logits is bounded;
- the prepared weights give a computable bound on how far one step can move the readout
  logits.

Such a bound is computed per block before any force outcome is seen. A predictable
per-block support is still valid in the product test: use (h_i − X_i)/(h_i − m) with
h_i fixed before X_i. It's a population definition that is legitimate only if registered,
and it is not sample extrema.

Scale check at dose 0.3, worst-case floor and span: n ≈ 10,000 needs a raw gap cap of
about 0.006. The expected true displacement is about u·K·E·dt·span ≈ 0.0012. A certified
bound within about five times the signal would reduce the count by roughly eightfold. A
bound within two orders of magnitude of the signal buys little.

Whether a rigorous bound that tight exists, given the network's nonlinearity over one
step, is an open construction question. It is the one route I can see that changes the
order of magnitude without changing the estimand.

## R37-06 Onset provenance: correct, with the expected limits

- `PreparationDraw` requires a draw ID, a nonempty `calibration:` resample and an explicit
  positive-duration history.
- `propagate_onset` replays through the existing checkpoint path, and rejects a positive
  coordinate that would underflow on conversion.
- `reconcile_onsets` demands the complete roster, rebuilds every onset and compares
  digests. A bare `JointDraw` is refused.

This closes the gap I noted in review 36 addendum 2 for the new path. As Sol says, the
historical planner still accepts bare draws, and the wrapper is not yet on an
archive-facing path. Two limits remain:

- The replay proves internal consistency, not that the draw came from a fit to the
  calibration blocks.
- The resample check (same length, subset of the roster) allows any multiset of those
  blocks, so it does not show the resample was drawn as registered.

Both are fine at construction stage.

## R37-07 Statistical assumptions and boundaries

- The Hoeffding anchor radius, sqrt(log(8/α)/(2n)), is right for four two-sided means
  of [0,1] variables under a union bound (0.05713 at n = 1,024, α = 0.01). Clipping to
  [0,1] is valid. It covers population means only, as the code says.
- The fixed-gap bound log(1 + G/(L·span))/dt and the (1 + u) triangle factor are correct.
- The work inventory reproduces: 76,933 × 3,400 = 261.6 million gradient evaluations, and
  76,933 × 950,400 = 73.1 billion logit scalars.
- The document keeps every boundary I would ask for: POINT_ONLY, POWER_NOT_ESTABLISHED,
  no registered n, the existing gate unchanged, and pass fractions ruled out.

## Disposition

No blockers. R36-07 remains open. For any later design that uses the shared ruler or the
product test:

- R37-02 (enclosure looseness) should be fixed, or its excess reported.
- R37-03 (noise cliff) should be addressed.
- The readout noise should be measured.

R37-04 is minor. R37-05 is offered as a direction, not a requirement. CLAIM-005 remains
PROPOSED, and collection remains locked.
