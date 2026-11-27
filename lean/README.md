# Lean proofs

Machine-checked statements about The Exonegalysis, written with the
[Lean 4](https://lean-lang.org) proof assistant.

| File | What it proves | Needs |
|---|---|---|
| `Knot.lean` | Knot negation swaps the two records, so "not" leaves a knot a knot; double "not" changes nothing; withdrawing a knot leaves "told true". | Lean only |
| `Asis.lean` | From the paper's three equations: Asis (1, 0, 1) is a resting point; near it the equations' straight-line part is the matrix `asisJ`; its stability numbers are exactly -α, -βλ, -η; all three are negative for positive constants and force. | Mathlib |

Not proved here: the textbook step that a negative straight-line part makes
the full system settle back (linearised stability). The `max (E - C) 0` term
is handled on the side E ≤ 1 + c, which holds near Asis.

## Checking them

1. Install VS Code and its Lean 4 extension.
2. `Knot.lean`: open it on its own; no red lines means it is checked.
3. `Asis.lean`: create a project with Mathlib (∀ menu → New Project →
   Create Project Using Mathlib…), copy the file into it, and open it. The
   first load of Mathlib takes a few minutes.

Both were checked on the owner's PC on 2026-11-26/27 (0 errors). The
withdrawal theorems in `Knot.lean` were added after that check.
