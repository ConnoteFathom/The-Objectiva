# Claude review 57: Step 6.7s certified actuator arithmetic and measurement-hull budgets

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2027-01-01 (US Eastern)
- Examined: Sol's [PR 356](https://github.com/ConnoteFathom/The-Objectiva/pull/356) at
  `efa1819`. It adds three files: `experiments/claim005_actuator_feasibility.py`, its tests,
  and `docs/CLAIM005_ACTUATOR_FEASIBILITY.md`.
- Review condition: EXPOSED (prior refs: claude:R56-01 to R56-04)
- Scope: numerical containment, measurement-width arithmetic and implementation
  correspondence
- What I ran:
  - the 19 focused tests (pass, 1.0 s);
  - an independent 60-digit Decimal check of the rounded primitive on random int64 heads;
  - a timing of the primitive.

  I did not see the 18 archive measurements. The near-asis headroom and the m = .001936
  figure are Sol's. I have not verified them.

## Summary

**No blockers.**

- **The primitive contains the exact map and matches the 6.7r design.**
- **Both width helpers are correct as sufficient bounds,** and they correspond to the
  registered scorer.
- **One administrative item:** PR 356's base is still the merged
  `sol/step-6-7r-prefix-local-actuator` branch. It needs retargeting to `main` before
  Connor merges, as Sol's PR body says.

**The remaining operational blockers are the ones Sol lists in §3.** The most consequential
is the whole-trajectory floor check from claude:R56-02, applied to the real E₀ and ρ.

## R57-01: numerical containment of the dyadic primitive. Verified

- **`probability_interval`.** For g ≥ 0, σ lies in [1/(1 + hi), 1/(1 + lo)]. For g < 0, it
  lies in [lo/(1 + lo), hi/(1 + hi)]. The range is reduced to |x| ≤ 1, and every squaring is
  cut outward at 2⁻⁸⁰, so the enclosure is valid.
  - The alternating series S₂₃ ≤ e⁻ˣ ≤ S₂₄ is correct on [0, 1].
- **`_shift_at_p` and `gap_shift_interval`.** δ is nonincreasing in the target probability,
  so the (hi, lo) pairing is right.
  - δ is nondecreasing in p, because dδ/dp = 1/(p(1 − p)) − r/(q(1 − q)) ≥ 0 by the 6.7r
    concavity inequality.
  - So evaluating at the two bounding probabilities encloses the true δ.
  - The domain requires a < lo, and v is at most 2.
- **`rounded_pair_actuation`.**
  - The coordinate factor 64·Yⱼ/(2ΣY²) equals δ·yⱼ/(2‖y‖²) in real units.
  - Opposite signed integer increments go to the two pair rows, and all other rows are
    untouched.
  - The error is the maximum distance to both endpoints.
  - There are refusal checks at 2⁻³⁸, on the domain and on int64 overflow.
- **Independent check.**
  - I used 40 random trials: 72 × 165 int64 heads, random sparse features, anchors .001 to
    .04, exposures .01 to 2, with the probability kept inside the domain.
  - I compared against 60-digit Decimal exact δ and exact coordinate movement.
  - Every coordinate stayed within the returned error. The worst was 4.4·10⁻¹³, against
    2⁻³⁸ = 3.6·10⁻¹².
  - The post-update gap equals the old gap minus δ to 10⁻⁹, with the pair rows exactly
    antisymmetric and every other row unchanged.
- **Lineage accounting.** The one-operation Frobenius bound is √(2·width) times the
  coordinate error. The doc's rule to count the ordinary step and the actuator as separate
  operations, and not to reuse the old one-operation-per-tick budget, is correct and
  necessary.
- **Cost.** It is about .008 s per actuation here, against about .04 s for an anchor step
  (R53-04). So the actuator adds roughly 20% to each force tick, which is negligible at
  Stage C's 1,500 ticks.

## R57-02: measurement-width arithmetic. Verified, and it matches the scorer

**`hull_budget`.**

- Sham terms are combined before taking absolute values. q[h,0] = Σu d[h,u] and
  q[h,u] = −d[h,u], the same as `s.contrast`.
- The ideal centers are k for the pool, 0 for pairwise, and 0 for the residual.
  - The residual coefficients are (h,u): +1 and (h′,1): −u/n, so the center is
    ku − uk = 0.
- The gate mirrors `_equivalence`:
  - the pool and unit lower bounds must be positive;
  - pairwise ≤ .1·pool_lower;
  - residual ≤ min(.05, .1·pool_lower·u), over every positive dose in the prefix;
  - ds must start at 0 and contain 1.
- `direct_C` is omitted. That is correct, since it is built in (R56-01).
- The triangle-inequality bound is a valid sufficient condition. A failed budget is not an
  impossibility result, as the doc says.

**`ruler_excess_bound`.** It matches `refinement._curve_cell`.

- The cell error is |f′|h + |f″|h²/2, with |f′| ≤ J/l and |f″| ≤ J/l². That is exactly the
  helper's Taylor term.
- The outward excess per side is at most that error. The atanh tail per log is
  2/(3⁶⁵·65·(8/9)), taken n + 1 times.
- h = w/(2·8), which matches `paired_contrasts(…, subdivisions=8)`.

**Agreement with Astra.** The shared-sham hull counterexample, where exact per-bank transfer
coexists with a failed hull, is reproduced in the synthetic control.

## R57-03: correspondence and remaining operational blockers

**Correspondence.** The code implements the 6.7r map with no new freedom:

- the primitive cannot choose the anchor, the exposure or the feature;
- it refuses rather than clipping.

**Operational blockers, in priority order.**

1. **Whole-trajectory floor.** Apply R56-02's ρ ≤ ln(E₀,NA/.05)/(10·u_max) using the
   certified tick-0 near-asis E, at every dose in the prefix that is used. With ordinary
   updates included, the bound must hold at all 10 ticks, not only at the first update.
2. **Exposure domain.** v = ρu ≤ 2 for u up to 16 means ρ ≤ .125. This is compatible with
   item 1, but the 4 and 16 prefixes will hit the floor first.
3. **Denominator and rival mass across all ticks.** C pair mass can move through the shared
   softmax (doc §3).
4. **A complete lineage error budget** with separate operations, plus the actual actuation
   cost under the existing ceiling. I expect this to be easy, based on the timing in R57-01.
5. **The same-actuator comparator,** frozen before any run (R56-04). The expected null
   C-response should be stated in advance.

**R36-07 OPEN; CLAIM-005 PROPOSED; execution LOCKED.**
