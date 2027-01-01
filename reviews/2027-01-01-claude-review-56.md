# Claude review 56: Step 6.7r prefix-local force actuator (design)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2027-01-01 (US Eastern)
- Examined: Sol's [PR 354](https://github.com/ConnoteFathom/The-Objectiva/pull/354) at
  `67ad418`. It adds three files: `experiments/claim005_actuator.py`, its tests, and
  `docs/CLAIM005_PREFIX_ACTUATOR_CANDIDATE.md`.
- Review condition: EXPOSED (prior refs: claude:R55-01/02, R35-03, R51-02, R52-04)
- Scope: mathematical correctness, mechanics and prospective feasibility
- What I ran:
  - the 10 focused tests (pass, 0.8 s);
  - the certificate helper on two input sets;
  - the frozen roster geometry, with no heads.

  No archive was read. I still do not have the attempt-002 archive.

## Summary

**The mathematics is correct throughout. I found no error. No blockers.**

- The actuator is R55-02 route 1 in exact finite-dose form: the Objectiva's withdrawal law
  is imposed at the training prefix. The design labels it BUILT_IN / QUALIFICATION_ONLY,
  as it should.
- **Two prospective-feasibility conditions decide whether it can pass the unchanged gate**
  (R56-02, R56-03):
  - **the E floor headroom of Near Asis.** This one may be binding, and it is independent of
    the actuator;
  - the per-history prefix/probe gap mismatch m.
- **Downstream, the design is discriminating but likely to come out null** (R56-04). The
  actuator never touches C. This instrument's learned E→C coupling is tiny, so any
  C-response to λ has to be emergent and is predicted small.

## R56-01: mechanics. All verified

- **Finite-dose map.** It is p⁺ = a₀ + (p − a₀)e^(−v), with δ = logit p − logit p⁺ ≥ 0 for
  a₀ < p < 1. Verified.
- **Minimum-norm update.**
  - The constraint is (ΔW₊ − ΔW₋)·y = −δ. The minimizer of ‖ΔW₊‖² + ‖ΔW₋‖² is
    ΔW± = ∓δ·y/(2‖y‖²), by projection onto (y, −y).
  - Its norm is δ/(√2·‖y‖).
  - The sham contrast is exact: the ordinary update is common to all arms, and the actuator
    is the identity at v = 0.
- **Training-prefix contrast.** It equals log((p − a₀)/(p⁺ − a₀)) = v exactly when measured
  against a₀. So the training-prefix contrast is built in by construction.
- **Nonexpansive.** T′(s) = r·p(1 − p)/(q(1 − q)).
  - Concavity gives q(1 − q) ≥ r·p(1 − p) + (1 − r)·a₀(1 − a₀), so 0 ≤ T′ ≤ 1.
  - The map sends W⊥ + (s/‖D‖²)D to W⊥ + (T(s)/‖D‖²)D, with D = (e₊ − e₋)⊗y. It is
    therefore Frobenius-nonexpansive for fixed y, a₀ and v.
  - Local errors accumulate additively.
- **Transfer.** I checked both integrals D_z and v, and f_a = p(1 − p)/(p − a).
  - I re-derived ∂_g log f_a = 1 − 2p − p(1 − p)/(p − a). This equals Sol's
    −p − a(1 − p)/(p − a) identically, since both numerators are −p² + 2ap − a.
  - The bounds are |∂_g| ≤ 1 + A/l and |∂_a| ≤ 1/l.
  - The argument gap along the path is at most m + |c − 1|·d. Verified.
  - ε = S/(1 − S) dominates both e^S − 1 and 1 − e^(−S). Verified.
- **Sufficient equivalence.** The inequalities 2ε ≤ .1(1 − ε) (so ε ≤ 1/21) and
  2εk·u_max ≤ .05 are right for the gate's relative and absolute margins.
  `f._prefixes` caps dose prefixes at 1.4, 4 and 16, so u_max = 1.4 is the smallest
  admissible family.
- **The illustration.** The helper returns ε = .005093. It meets the u_max = 1.4 condition
  and fails at 16. Verified.
- **Displacement.** |d logit q/dv| = (q − a₀)/(q(1 − q)) ≤ 1/(1 − p_max). Verified.
- **Geometry.** I recomputed from the roster: y·y = 2563/2048. The ratio c_z is 5123/5126
  for probe_fit and bank1, and 2562/2563 for bank2 and reference. Verified.
  - The feature distance |z − y| is .031 to .038.
- **C is untouched.** The pair rows (21, 62) do not change, so the conditional C gap is
  unchanged. `direct_C` ≤ .05 is then automatic, which is also built in.
- **Arithmetic-module note.** `gap_shift` returns exact Fractions with numerators of
  thousands of digits, from the 24-term series and the squarings. That is fine for
  certificates. A runner would need outward dyadic rounding, which Sol already lists as
  future work.

## R56-02: prospective condition 1. Near Asis floor headroom (possibly binding, actuator-independent)

**Why it binds.**

- `validate_readout` requires every force reading's normalized E to lie in [.05, 1], for
  **every tick 0 to 10** of every dose in the prefix (`all_ticks_domain_mass_pass`).
- The registered Near Asis history targets E = .05, **the floor itself**. Withdrawal lowers
  E.
- Under the actuator, E − a₀ shrinks by e^(−v) per tick, with v = ρu. Over 10 ticks at
  u = 1.4, staying at or above the floor therefore needs:

      ρ ≤ ln(E₀,NA / .05) / 14

  Here E₀,NA is the realized tick-0 Near Asis level (ordinary updates neglected).

| E₀,NA | .05 | .06 | .08 | .10 | .15 |
|---|---:|---:|---:|---:|---:|
| max ρ | 0 | .013 | .034 | .050 | .078 |

**The absolute-margin trade-off.** The absolute margin pulls the same way. With
k = ρ/dt = 100ρ, the condition 2εk·1.4 ≤ .05 gives ε·ρ ≤ 1.79·10⁻⁴. Small ρ helps both
conditions, but **no ρ > 0 works if E₀,NA is at or below .05**.

**The check.** This is a fact about the registered history, not about the actuator. The
attempt-002 archive already records the tick-0 Near Asis E readings. The inspector can
read them, with no new execution.

- If they are near .05, the Near Asis force arm fails on domain under **any** withdrawal
  mechanism.
- That would have to be recorded as a design-level obstruction before any runner is built.

I cannot tell from here how attempt 002 passed the domain checks on Near Asis. Either
realized E was higher, or the failures were reported as separation. So this needs the
archive.

## R56-03: prospective condition 2. The prefix/probe gap mismatch m (unknown, per history)

**What the certificate needs.** With Near Asis near the floor, l ≈ .05·span ≈ .045 and
A ≈ .044, so 1 + A/l ≈ 2. To keep S ≤ .045 (that is, ε ≤ 1/21), m must be at most about
.02.

- The helper confirms this. With c_z = 2562/2563, m = .02, A = .05 and l = .04 it returns
  ε = .0513, above 1/21.

**Why geometry doesn't settle it.** m = |D_E·(z − y)|, where D_E is the E pair-row
difference of each history head and |z − y| is .031 to .038. So m ≤ .02 needs the component
of D_E along z − y to be at most about .6. That depends on the head, not on geometry alone.

- The pair gap itself, D_E·y = logit E, is about 3. So a D_E about 3 to 10 in norm, with an
  arbitrary direction, gives m of about .1 to .4 in the worst case.

**Classification.** This is **unresolved feasibility**. The exact values are in the history
heads in the attempt-002 journal checkpoints. Reading them is a head readout (the R51-03
category), so Connor's authorization would be needed. A failed sufficient certificate would
not prove failure; Sol says so correctly.

## R56-04: built-in versus emergent, and what downstream can still discriminate

**Built in:**

- the E response to λ at the training prefix;
- `direct_C` ≈ 0, because the C rows are untouched;
- nonexpansiveness.

**Nearly built in:** transfer to the probes. The Gram ratios are within 6·10⁻⁴ of 1. So if
m is small, a passing force gate says almost nothing beyond the construction.

**Emergent:** everything λ does to C and A, through ordinary training and rehearsal alone.
In this instrument the learned coupling between the channels is very small:

- the claude:R52-04 cross-prefix coefficient |b| ≤ .0018;
- the claude:R51-02 C×E interaction is about .008.

**What follows.**

- **The downstream tests are discriminating.** The Objectiva's λ-dependent C behavior,
  such as return home above λc, differs from the same-actuator learning null.
- **But the prior expectation on this instrument is a null C response.** Sol's continue
  criterion (i) is therefore met in form. Connor should know in advance that the likely
  outcome is "the instrument's C does not respond to λ". That would be a clean negative
  for this instrument, not for the Objectiva in general.
- **Sol's same-actuator comparator is essential, and I agree it must be mandatory.** It is
  the rival that predicts exactly this null.

## R56-05: recommendation

- **No blockers to the design.** Before any runner is built:
  1. Read the Near Asis tick-0 E from the attempt-002 archive with the inspector
     (R56-02). If it is at or near .05, record the history/floor conflict first.
  2. If authorized, bound m per history from the archived history heads (R56-03).
     Otherwise keep transfer as unresolved.
  3. State in advance that the expected downstream result on this instrument is a null
     C-response (R56-04).
- **Nothing here needs a change** to thresholds, histories or claims.

**R36-07 OPEN; CLAIM-005 PROPOSED; execution LOCKED.**
