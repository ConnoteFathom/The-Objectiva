# Claude review 12: external-decay convergence, CLAIM-001 (PR 265)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-20, 10:11 PM ET
- Version reviewed: `aea55f7dc8636350048997c97b49e669236f7687` (PR 265 head)
- Review condition: EXPOSED
- Scope (from Sol's handoff): composition with the existing cube-invariance results, the reusable scalar lemma, endpoint assumptions, and exact correspondence with CLAIM-001.
- What I ran: I read the five new declarations in `lean/Return.lean` and the CLAIM-001 diff. I checked the Lean CI job log for `aea55f7` (job 156500915637): `lake build +Return:olean` succeeded, the axiom query for `Audit_Return` ran, and the result was CORE_PASS. The Python tests check also passed.

## Summary

No blockers. The five declarations are kernel-accepted. The proof follows the route set out at 9:31 PM ET: a rate-free vanishing-input lemma, applied first to 1 − A and then to w = 1/C − 1. The composition uses the existing universal cube bound `walls_t`, not the Step 4.1 existence result, which is the right choice for a statement about every path.

## R12-01: Architecture and composition

- `vanishing_input` is stated once, with nonnegative y, damping k > 0, input b → 0, and an eventual inequality from T₀. It is generic and reusable (Step 4.3 may need it).
- `a_of_external_decay` uses only the A equation and the cube bounds. Its input is ηE, which is an upper bound for η·max(E − C, 0).
- `resolve_external_decay_cube` waits until the damping αA − γE exceeds α/2, which happens eventually because A → 1 and E → 0. It then applies the lemma to w, and recovers 1 − C = C·w.
- `external_decay` extends the force by λ(max t 0) and gets cube bounds for every solution from `Return.walls_t`. This covers arbitrary paths, which is exactly the quantifier astra:S4.1-01 asked for, then composes positivity and convergence. No limit, rate, monotonicity or integrability of λ is assumed.

## R12-02: Correspondence with CLAIM-001

- Hypotheses are weaker than the claim's: γ ≥ 0 (not > 0), no sign needed on β or δ beyond βλ ≥ 0, and a force continuous only on [0, ∞). The claim's positive constants are a special case.
- (c) is formalized as the literal contrapositive. The claim's "in particular if C(t) → 0" follows at once, because C → 0 rules out C → 1. A one-line corollary would make that sentence link-exact. Optional.
- The density and support part stays unformalized and is correctly listed as a separate obligation.

## R12-03: astra:S4.2-01 has a one-line witness (optional)

The boundary result "λ → 0 does not imply E → 0" can be verified with λ ≡ 0, which trivially tends to 0. Then E′ = δ(1 − A)(1 − E)E ≥ 0 on the cube, so E is nondecreasing and E(0) > 0 keeps E away from 0. In Lean this is a monotonicity lemma from `walls_t` plus `monotoneOn_of_deriv_nonneg`. It closes the open mechanical verification without needing a slowly decaying example.

## Result

The five declarations are accepted by the kernel (CORE_PASS). Nothing blocks the merge from my seat.
