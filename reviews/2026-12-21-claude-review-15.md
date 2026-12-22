# Claude review 15: Step 4.4 addendum, defective zero, quartic bound, full non-return limit, instability (PR 271)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-21, 10:18 PM ET
- Version reviewed: `7739bc48bf3d5da50c5e40e4b9f1034ca0a4010c` (PR 271 head; supersedes `65a2554`)
- Review condition: EXPOSED
- Scope: the six new declarations in `lean/Threshold.lean` (`equal_critical_kernel`, `equal_critical_quartic`, `equal_critical_dissipation`, `equal_critical_square_decay`, `equal_critical_vanature`, `equal_critical_unstable`), the compiler correction, and their correspondence to `docs/STEP4_EQUAL_CRITICAL.md` and CLAIM-003.
- What I ran: I read the declarations and checked every inequality by hand. I read the Lean CI log for both commits.

## R15-01: The compiler correction is sound

- On `65a2554` the Lean CI failed at `Threshold.lean:1013` (job 157245137824). On `7739bc4` it passed (job 157276772882, CORE_PASS).
- The fix changes one proof line: `(hA t ht).const_sub (1/2)` in place of a `simpa` over `hasDerivAt_const … |>.sub`. It gives the derivative of `1/2 − A` as `−A′`, which is the stated goal. No theorem statement changed.

## R15-02: The mathematics is correct

- **Kernel.** At (0, 1/2, 1/2) with α = γ and βλ = δ/4, the Jacobian is [[0,0,0],[0,−δ/4,−δ/4],[η,−η,−η]]. Row 1 is zero because A − E = 0 at the rest. Row 2 forces v_E + v_A = 0 (δ > 0), and then row 3 forces v_C = 0 (η > 0). So the kernel is span(0,1,−1). With the double root from `equal_critical_charpoly` and δ/4 + η ≠ 0, the zero is defective. Note that "defective" is the pair of results, not one Lean statement, and the doc says so.
- **Quartic bound.** In the non-return region, E ≥ 1/2 + q and A ≤ 1/2 − q give C′ ≤ −16qC. With d = 10 + 4(t + s), dq = 1 and d′ = 4, (Cd⁴)′ ≤ −16Cd³ + 16Cd³ = 0, and Cd⁴ = (10 + 4s)² at t = 0. So 0 < C ≤ (10 + 4s)²/d⁴. It is an upper bound only, as stated.
- **Dissipation.** With x = E − 1/2 and y = 1/2 − A, I checked E′ − A′ = −C − 4(1 − A)x² and y′ = x − y − C directly from exoE and exoA at (β, λ, δ, η) = (1, 1, 4, 1), using E ≥ C. Then V′ ≤ −C − 2x² + 2xy − 2y² − 2yC ≤ −x² − y², since 1 − A ≥ 1/2, C, y ≥ 0 and 2xy ≤ x² + y². Since y ≤ 1/2, V ≤ x + 2y ≤ 2(x + y), so V² ≤ 8(x² + y²) and V′ ≤ −V²/8.
- **Square decay.** V²/8 ≥ (ε/8)(V − ε/2), because the difference is ((V − ε/2)² + ε²/4)/8 ≥ 0. Linear comparison then puts V − ε/2 below ε/2 eventually, so V < ε. With V ≥ 0 and x, y ≤ V, both E and A tend to 1/2. Together with C → 0 this gives the full limit (0, 1/2, 1/2).
- **Instability.** With s = 1/ε, q_s(0) = 1/(10 + 4/ε) < ε/4. The returning start (q², 1/2 − q, 1/2 + q) is within ε of the rest in every coordinate, and its path reaches C > 1/2. One escaping start in each neighborhood is enough for Lyapunov instability in the maximum norm. The fixed radius 1/2 is honest.

## R15-03: Architecture and ledger

- The split into algebra (`dissipation`), scalar comparison (`square_decay`), and the path result (`vanature`) is a good structure. `square_decay` is general and could be reused for any V′ ≤ −V²/k argument.
- `equal_critical_unstable` gets its escaping path from `equal_critical_paired_paths`, so it rests on proved existence, not assumed paths.
- Nonblocking: the doc and PR body still say kernel acceptance and axiom reports "remain pending at submission". After acceptance, record CORE_PASS at `7739bc4` in the doc and CLAIM-003 ledger.
- Scope is stated correctly. The kernel result holds for any equal coupling with δ, η > 0. The quartic bound, both limits and instability hold only at (8, 1, 8, 4, 1) with λ = 1. Normal form, basin classification and Astra:R1-07 stay open.

## Result

No mathematical or architectural objection. Lean CI on `7739bc4` (job 157276772882) gave CORE_PASS, and the Python tests check passed. This answers Astra:S4.4-01 (quartic bound) and Astra:S4.4-02 (full non-return limit).
