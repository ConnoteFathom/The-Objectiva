# Lean proofs

Machine-checked statements about The Exonegalysis, written with the
[Lean 4](https://lean-lang.org) proof assistant.

| File | What it proves | Needs |
|---|---|---|
| `Knot.lean` | Knot negation swaps the two records, so "not" leaves a knot a knot; double "not" changes nothing; withdrawing a knot leaves "told true". | Lean only |
| `Asis.lean` | From the paper's three equations: Asis (1, 0, 1) is a resting point; near it the equations' straight-line part is the matrix `asisJ`; its stability numbers are exactly -α, -βλ, -η; all three are negative for positive constants and force. | Mathlib |
| `Eclipse.lean` | At rest, an Eclipse (self still held, C ≥ 0, with the outside "not" above it, E ≥ C) satisfies A = 1 − (E − C), αA(1−C) = γE, δ(E−C)(1−E) = βλ; and such a state can rest only when βλ(α+γ)² ≤ δαγ, i.e. λ ≤ λc. | Mathlib |
| `LetGo.lean` | Let go (C = 0, δE(1−E) = βλ, A = 1 − E) is a resting point, and from its upper level (E ≥ 1/2) the self cannot come back exactly when the force is below λc = (δ/β)αγ/(α+γ)² (for α > γ). | Mathlib |

Not proved here: the textbook step that a negative straight-line part makes
the full system settle back (linearised stability). The `max (E - C) 0` term
is handled on the side E ≤ 1 + c, which holds near Asis.

## Lean is the rulebook

Each theorem here has a matching check in `tests/test_lean.py`, run against the
engine's own code. The app will not install an update whose engine fails one of
these checks: it keeps the version you have and says which check failed.

| Theorem | What it says | Engine check (`tests/test_lean.py`) |
|---|---|---|
| `knot_survives_not` | "not" leaves a knot a knot | `Knot.test_knot_survives_not` (`~B == B` in `logic.py`) |
| `not_not` | "not" twice gives back what was there | `Knot.test_not_not` (all four verdicts) |
| `withdraw_knot` | withdrawing a knot leaves "told true" | `Knot.test_withdraw_knot` |
| `withdraw_twice` | withdrawing twice changes nothing more | `Knot.test_withdraw_twice` |
| `asis_is_rest` | Asis (1, 0, 1) is a resting point | `Asis.test_asis_is_rest` (`rhs` is exactly 0 there) |
| `expand_C`, `expand_E`, `expand_A` | near Asis: straight-line part plus small products | `Asis.test_expansions` (`rhs` near Asis matches the expansions) |
| `linear_part_is_asisJ` | the straight-line part is the matrix `asisJ` | `Asis.test_linear_part_is_asisJ` (the engine's own Jacobian at Asis equals `asisJ`) |
| `charpoly_at_asis` | the stability numbers are exactly -α, -βλ, -η | `Asis.test_charpoly_at_asis` (and the engine's eigenvalues are those three) |
| `asis_stable` | all three are negative: Asis returns to balance | `Asis.test_asis_stable` |
| `eclipse_rest_equations` | at a resting Eclipse the three equations reduce to three simple ones | `Eclipse.test_eclipse_rest_equations` (the engine's `eclipse_equilibria` satisfy them, and `rhs` is 0 there) |
| `eclipse_needs_weak_force` | an Eclipse can last only when λ ≤ λc | `Eclipse.test_eclipse_needs_weak_force` (the engine finds no Eclipse above the bound, and every one it finds is under it) |
| `letgo_is_rest` | Let go, (0, E, 1 − E) with δE(1−E) = βλ, is a resting point | `LetGo.test_letgo_is_rest` (`rhs` is 0 at both let-go levels the engine finds) |
| `letgo_trap_iff` | from let go the self stays let go exactly when λ < λc | `LetGo.test_letgo_trap_iff` (the engine's own Vanature stability matches λ < `lambda_c`) |

Proofs use exact numbers, the engine uses computer decimals, so a check covers
the defaults (α=5, β=27, γ=1, δ=7, η=1) and a few hundred random positive
values to within rounding, not every number.

**Adding a proof.** Put the theorem in a `.lean` file here, then in
`tests/test_lean.py` write a check marked `@proves("File.theorem_name")` and add
a row to the table above. `LeanCoverage` fails until both are done, so no proved
theorem can be left without a check.

## Checking them

1. Install VS Code and its Lean 4 extension.
2. `Knot.lean`: open it on its own; no red lines means it is checked.
3. `Asis.lean`: create a project with Mathlib (∀ menu → New Project →
   Create Project Using Mathlib…), copy the file into it, and open it. The
   first load of Mathlib takes a few minutes.

`LetGo.lean` and `Eclipse.lean` go in the same Mathlib project, next to `Asis.lean`.

`Knot.lean` and `Asis.lean` were checked on the owner's PC on 2026-11-26/27,
`LetGo.lean` and `Eclipse.lean` on 2026-11-27 (0 errors). The withdrawal theorems in `Knot.lean` were added after that check.
