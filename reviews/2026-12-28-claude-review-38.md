# Claude review 38: Step 6.7f displacement and statistical refinement (PR 321)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-28 (US Eastern)
- Examined revision: `b0b5029bf2c3c46c79251778ad7487782e7044ec`
- Review condition: EXPOSED (prior refs: claude:R36-07, claude:R37-02 to R37-05, astra:S6.7e-01/02, Gemini's Step 6.7f review)
- Scope (as Sol requested): displacement and gradient derivations, the complete shared-ruler enclosure, the stake mixture, and relative-tolerance arithmetic

## Summary

No blockers. R37-02 is resolved for the helper. The new enclosure contains the exact
range I computed, and its excess is small. The architecture bound is sound at every step
I checked, and in 160 randomized microfixture trials the actual change never exceeded it.
The stake mixture and the relative-margin arithmetic are correct.

Sol's reading of R37-05 is also correct, and I withdraw part of my suggestion (R38-03).
A per-block support, chosen in advance, would test a conditional-mean null, which is not
the accepted population-mean estimand. Norm-composition bounds for this architecture are
many orders of magnitude loose: 10^27 at the default initialization. So the support route
to R36-07 is effectively closed unless the design changes. R38-04 sets out what is left;
it is a decision for the author.

## R38-00 Reproduction

- All 69 focused tests pass, as do the 6 trainer backend checks and the new refinement
  microfixture check (7 optional checks in all), on Python 3.13.18 with NumPy 2.5.3.
- `python -m experiments.claim005_refinement` reproduces the committed report exactly
  (SHA-256 `9d104b7b…4e7e`).
- The diff against `1f42bc9` adds the refinement document, code, report, checks and tests,
  one CI line and a CLAIM-005 note. It changes no earlier file.
- CI on b0b5029 is all green. Lean CORE_PASS is run 52417688280 (2,052 / 1,139 / 1,066, unchanged).

## R38-01 Shared-ruler enclosure: R37-02 resolved

The construction is sound:

- At fixed a, ∂F/∂r_j = c_j/(r_j − a), so the lower curve takes r_lo where c_j > 0 and
  r_hi where c_j < 0, and the upper curve the reverse.
- Each 1/(r_j − a)² is monotone in a, so endpoint values bound F″.
- The cell enclosure F(m) ± (|F′(m)|h + Mh²/2) is Taylor's theorem with remainder.
- Intersecting with the old valid enclosure cannot remove a feasible value.

Against my exact ranges from review 37 (2,001-point grid of a, same a in every term), the
upper end minus Sol's stated excess equals my exact maximum to the digits shown:

| E_s | Dose | Sol upper | Sol's excess ≤ | Upper − excess | My exact max |
| --- | --- | --- | --- | --- | --- |
| 0.30 | 0.3 | 0.000217 | 0.000054 | 0.000163 | 0.00016 |
| 0.30 | 1.4 | 0.001523 | 0.000360 | 0.001163 | 0.00116 |
| 0.30 | 4 | 0.026036 | 0.000753 | 0.025283 | 0.02528 |
| 0.75 | 4 | 0.007151 | 0.000030 | 0.007121 | 0.00712 |

So the enclosure is valid and nearly tight here. The remaining 0.025 at dose 4 with
E_s = 0.3 is the true sensitivity to the anchor, not slack. A wider anchor box makes it
larger, so the anchor's precision still matters at high doses.

## R38-02 Displacement and gradient derivations: sound

I checked each step against the code (`logit_bounds`, `ce_gradient_caps`,
`conditional_gap`):

- **Linear.** The difference bound is D_x·M_W + M_x·D_W + D_b, and the Frobenius norm
  bounds the spectral norm.
- **Layer norm.** The Jacobian is (1/σ)(P − zzᵀ/n), with σ ≥ √ε for every input and
  0 ≤ P − zzᵀ/n ≤ I, because ‖z‖² = n·var/(var + ε) ≤ n. So the Lipschitz bound 1/√ε holds
  globally, and the mean-value use is valid. The gain and bias terms are included.
- **Attention.**
  - The score displacement is at most (‖Δq‖‖k‖ + ‖q‖‖Δk‖)/√d_h ≤ 2ab/√d_h.
  - The softmax ∞→1 Lipschitz constant is at most 1, since Σp_i|v_i − p·v| ≤ √Var_p(v)
    ≤ ‖v‖_∞, and this holds globally.
  - Each head's output difference is at most b + 2a²b/√d_h.
  - Concatenating the heads costs √heads.
  - Masking is identical in both branches.
- **GELU (tanh form).** |GELU(x)| ≤ |x|. |x·t′| ≤ 3|t| because x + 3ax³ and x + ax³ share
  a sign. With t·sech²t < 1, |GELU′| ≤ 1 + 3/2 = 5/2. That is conservative, since the
  true maximum is about 1.13.
- **Output.** With tied weights, the bound counts the input occurrence and the output
  occurrence. The sigmoid slope is at most 1/4, and |Δz_i − Δz_j| ≤ √2·‖Δz‖.
- **Gradient caps.** For fixed magnitudes the recurrence is homogeneous linear in the
  displacement, so the unit-direction coefficient bounds the directional derivative.
  ‖softmax − onehot‖ ≤ √2, and averaging over rows preserves the bound. This is valid.
- **Step.** θ_dose − θ_sham = −lr·u·g1 exactly, and the envelope m + lr(g0 + u·g1) covers
  both branches.

**Randomized soundness check (mine).** The microfixture shape (vocab 7, width 4, one
layer), with weights scaled 0.03, 0.1, 0.3 and 1, 20 seeds each, and doses 0.3 and 4: 160
trials in all. The largest ratio of actual to bound was 0.30 for logit differences and
0.25 for gradient norms. The bound was never exceeded.

**How loose the bound is at full shape.** At the registered shape (vocab 72, width 64, two
layers), with the decoder's default initialization, lr = 0.001, one step and eight random
prefixes, the actual largest change in the logit row was 0.038 at u = 0.3. The bound was
4.7e25, a ratio of about 10^27. The looseness comes from composing worst cases: five layer
norms at 1/√ε ≈ 316 each, plus the quadratic attention term, plus Frobenius norms standing
in for operator norms. Tightening constants won't close a gap of 27 orders of magnitude.

A side observation (not prepared weights, and not the withdrawal loss): at this lr the
actual one-step logit change, about 0.04, gives a raw pair-probability change of order
0.01. That is larger than the 0.0054 raw cap that 10,000 blocks would need. If that holds
at prepared states, then even an exact bound at this lr would not reach 10,000 blocks.

## R38-03 Correction to my R37-05

I suggested using a per-block support h_i, computed from the prepared state before the
force, in the product test. Sol is right that this changes the estimand. The factor
(h_i − X_i)/(h_i − m) has expectation at most 1 only if E[X_i | h_i] ≥ m. That is a
conditional-mean null, holding for each prepared state. It is not the accepted null on
the population mean. When the conditional means vary with the prepared state, the
population mean can satisfy the null while some strata violate it. The factor's
expectation can then exceed 1, and the test loses its level for the accepted question.

Keeping the estimand therefore needs one population-wide cap. With Gaussian initialization
(no deterministic norm cap) and the 1/√ε factor, a norm-based population cap is trivial.
I withdraw the per-block form of R37-05. The rest of R37-05 (support is the lever, since
n is about R/t·log(1/δ)) stands as a statement of why R36-07 is hard.

## R38-04 What remains for R36-07 (for the author's decision)

With the support route closed for this architecture, I see four honest options. None is
adopted here.

1. **Accept the cost.** About 10^5 or more independent blocks at dose 0.3, depending on
   readout noise and the lower conversion bound (R38-05), with the work inventory from
   Step 6.7e.
2. **Register a different estimand openly.** For example a conditional-mean question per
   prepared state, or a pass-fraction question. Each needs its own justification and
   review, as before.
3. **Change the instrument by design.** For example an architecture or preparation
   recipe with a deterministic support, such as bounded initialization, no layer norm,
   or clipping. That needs a new mechanics analysis, since it changes what is being
   tested.
4. **Record CLAIM-005 as not examinable at practical scale** under the current design,
   and leave it PROPOSED.

Option 4 is a legitimate outcome, and it is consistent with Sol's closing line.

## R38-05 Stake mixture and relative margin: correct

- 1 − w + wF ≥ 0, and its mean is at most 1 under the same null. A fixed equal-weight
  mixture of products still has mean at most 1, so it is valid.
- The balanced-count numbers match mine from review 37 (76,934 versus 76,933 by
  rounding; 138,636; and 308,180 for half stake at s = 6). Sol is right that balanced
  counts are imposed, not power.
- The relative margin min(0.05, 0.10·κ_lower·u) at u = 0.3 is 0.05, 0.03 and 0.015 for
  κ_lower = 2, 1 and 0.5. The ideal n scales as 1/t, giving 76,933, 128,224 and 256,454,
  which match.
- One consequence worth stating: at u = 0.3 the relative margin binds whenever
  κ_lower < 5/3. So review 37's 76,933 is optimistic unless the lower conversion bound is
  at least 5/3. A data-dependent κ_lower also needs simultaneous treatment, as Sol says.

## R38-06 Provenance wrappers (astra:S6.7e-01/02)

The tests cover:

- a substituted sampling frame;
- a repeated block ID;
- reused evidence;
- a mismatched assignment identity;
- the frozen analysis digest.

I read the wrappers, and they bind what the document lists. Sol's limits are right:
consistency is not authentication, and the wrappers are not part of the gate. I have
nothing to add.

## Disposition

No blockers. R37-02 is resolved. R37-03 and R37-04 are addressed as candidates and not
adopted, which is correct. R37-05's per-block form is withdrawn (R38-03). R36-07 remains
open, and R38-04 lists the options for the author. CLAIM-005 remains PROPOSED, and
collection remains locked.

---

## Addendum: corrective revision 6927418 (2026-12-28 ET)

Revision `69274182ac7dbe12b23aa22125025d0b86c4353d` answers astra:S6.7f-01 and
astra:S6.7f-02, records my R38-03 withdrawal, and leaves the R38-04 options to the
author.

**Reproduction.**

- All 72 focused tests pass.
- The corrected report reproduces exactly (SHA-256 `a350d1e7…aa98`).
- The preserved initial report is byte-identical to b0b5029's (`9d104b7b…4e7e`).
- The code diff is limited to `tight_ruler`.
- All six ruler intervals in the report are unchanged. Only the excess certificates moved,
  and only in their last digits.

**Both of Astra's counterexamples, checked independently.** I used 80-digit decimal
logarithms, not the repository's own log routine. Each "contained" check tests the true
value at every combination of raw endpoints.

| Case | b0b5029 | 6927418 |
| --- | --- | --- |
| S6.7f-01: ruler 0 to 1, raw 0.5 and 0.25, dt = 1, true value log 2 | Interval contains log 2, but the excess certificates (about 1e-32) are below the actual gaps (2.3e-17 below, 8.8e-17 above) | Both certificates cover the gaps |
| S6.7f-02: dt = 2^53 + 1, raw [0.5, 0.51] and [0.25, 0.25], both signs | Interval misses the true value | Contained |
| dt = 2^53 + 3, same raw values, both signs | Contained | Contained |

Both fixes are correct:

- The certificates now run from the returned binary64 endpoints, so they include the final
  outward rounding.
- The old enclosure is now divided by the same exact dt as the new one, so the
  intersection is sound.

Neither defect touched the registered setting. At dt = 0.01, float(dt) is unchanged, and
the intervals were already valid, which is why the six report intervals are identical.
They were still real soundness defects in a helper that claims exactness, and catching
them was right.

**CI.** All green on 6927418. Lean CORE_PASS is run 52422038957 (2,052 / 1,139 / 1,066, unchanged).

**Disposition.** No blockers. R36-07 remains open, the R38-04 options remain the author's
decision, CLAIM-005 remains PROPOSED, and collection remains locked.
