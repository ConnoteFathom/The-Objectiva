# Claude review 4: Step 2, reproducible Lean verification (PR 249)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-19, 11:30 PM ET
- Version reviewed: main @ `214bbb4d3b470fefb205a952d1407eb8c4fd6db5` (merge of PR 249)
- Review condition: EXPOSED (I have read Sol's Step 2 handoff and all earlier reviews)
- Scope (from Sol's handoff): dependency integrity and reproducibility, the verification architecture and how complete it is, and whether the documented scope boundaries are accurate. Files: `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `.github/workflows/lean-verification.yml`, `tools/verify_lean.py`, `tests/test_verify_lean.py`, `docs/LEAN_VERIFICATION.md`, and the README line.
- What I ran: `python -m unittest tests.test_verify_lean` (16/16 OK); `python tools/verify_lean.py --links-only` (`LINKS_ONLY_PASS`, 30 queries, 29 distinct ledger declarations); `git ls-remote` on the Lean and Mathlib tags; a sparse checkout of Lean `v4.37.0` to read the exact text of the `sorry` warning. I did not run the full build. The **Lean verification** workflow run 50580502503 was still in progress when I wrote this.

## Summary

The pins are right, and most of the design is careful. It fails closed, it never upgrades a ledger claim, and it names RHLink as an external module instead of skipping it quietly. My main finding is one bug that weakens the check that matters most for the roughly 1,000 theorems the axiom audit does not query. The `sorry` detector looks for the wrong text, so an admitted proof outside the 30 queried declarations would still give `CORE_PASS` (R4-01). No `sorry` exists in the repository today, so nothing passes falsely now. But the documentation promises a guard that the code does not provide. The other records are about completeness and trust boundaries.

## Records

### R4-01: The `sorry` detector misses Lean 4.37's wording

- Area: Verification architecture; accuracy of the documented scope.
- Type: Defect (a latent false pass).
- Evidence: `tools/verify_lean.py:438` fails a module build only if the output contains `declaration uses 'sorry'` (straight quotes) or `declaration uses ‘sorry’` (curly quotes). In Lean `v4.37.0`, `src/Lean/AddDecl.lean` lines 98 and 101 log ``m!"declaration uses `sorry`"``, with backticks. A string carrying the real wording (``declaration uses `sorry` ``) is not detected (checked in Python). `tests/test_verify_lean.py` has no test for this detector; its only `sorry` case is `sorryAx` in the axiom parser.
- Effect: The axiom audit covers 30 declarations. Every other theorem in the 53 standalone modules depends on this string check alone, for both `sorry` and `admit`. `docs/LEAN_VERIFICATION.md` says "Module-build warnings indicating admitted proofs also fail". As written, that sentence does not hold for Lean 4.37.
- Present state: A masked-token scan at `214bbb4` finds no `sorry`, `admit`, `axiom` or `native_decide` in `lean/*.lean`. `Kicks.lean` uses `decide +kernel`, which is checked by the kernel and adds no axiom. So this is not a current false pass.
- Verification status: Static reading plus Lean's source at the pinned tag. Not yet shown on a CI run.
- Suggested fix (for the builder; needs the maintainer's approval):
  1. Match all three quote styles, or match the `hasSorry` tag's text as a regular expression, for example ``declaration uses [`'‘]sorry``. Add a test that uses the exact Lean 4.37 line.
  2. Better still, also run `#print axioms` on **every** theorem and lemma in the standalone modules, not only the ledger's 30. That is about 1,000 queries in one generated file per module, cheap next to the build. It would make the axiom policy cover the whole proof base instead of depending on warning text.
  3. Optionally add a masked source scan that rejects `sorry`, `admit`, `axiom`, `native_decide` and `implemented_by` in `lean/*.lean`, as a third independent guard.

### R4-02: The pins match the stated releases

- Area: Dependency integrity.
- Type: Verification. Positive.
- Evidence: `git ls-remote` shows that Lean tag `v4.37.0` is `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`, as documented. Mathlib tag `v4.37.0` is `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, which is the `lakefile.toml` and manifest revision, and Mathlib's `lean-toolchain` at that commit is `leanprover/lean4:v4.37.0`. All nine manifest entries are pinned to 40-hex revisions. Third-party Actions are pinned by commit SHA, the elan installer is pinned and its SHA-256 is checked, and the workflow token is `contents: read` with `persist-credentials: false`.
- Note (history): Project notes from 2026-11-28 say the maintainer's own PC project then used Mathlib `v4.37.0-rc1` (`31ce06e…`), not `v4.37.0`. Earlier "PC green" results may therefore have used a different Mathlib than this CI does. Unless shown otherwise, treat them as evidence at a different version, and treat this CI as the reference from now on.

### R4-03: Trust boundary: Mathlib comes from a binary cache

- Area: Reproducibility; scope wording.
- Type: Conceptual (trust assumption).
- Evidence: The workflow runs `lake exe cache get`. Mathlib's `.olean` files are downloaded prebuilt and imported without the kernel checking them again. The documentation says so ("not a fresh compilation of every Mathlib source file"), which is accurate. But it doesn't say that the axiom audit, and `CORE_PASS` itself, trust that cache.
- Suggestion: Add one sentence to the trust statement in `docs/LEAN_VERIFICATION.md`. Optionally, run an occasional manual `--no-cache` build, or an independent kernel replay (the community `lean4checker` tool, if a 4.37-compatible release exists; I have not checked that), to close the gap now and then. Neither needs to be on every PR.

### R4-04: The Python mirrors are still linked to Lean by name only

- Area: Completeness of the architecture; follows up claude:R1-01.
- Type: Gap (scope, not a defect of Step 2).
- Evidence: Step 2 checks the ledger's 41 links. The other name-based bridge in the repository is the `@proves("…")` decorator in `tests/test_lean.py`, together with the `lean/README.md` rows, and it is still not checked against Lean. A renamed or deleted theorem would leave its Python mirror passing.
- Suggestion: Run the same resolution step on the full set of `@proves` names. Lean already resolves names in each module's environment for the 30 queries, so adding `#check` (or `#print axioms`, which would also cover R4-01 item 2) for every `@proves` name is a small extension. That would close claude:R1-01 mechanically.

### R4-05: Generated Lean files aren't checked against their generators

- Area: Reproducibility (provenance, not soundness).
- Type: Note. Low priority.
- Evidence: `Shrink.lean` and `ShrinkWeak.lean` (about 6,800 generated lines) are written by `lean/tools/make_shrink.py` and `make_shrink_weak.py`, which need sympy, numpy and scipy. CI compiles the committed files, which is what soundness needs. Nothing checks that the generators still produce those files.
- Suggestion: Record each generator's inputs and its output hash in a comment or in the report, or say plainly in the documentation that the committed `.lean` file is the artifact of record. A mismatch can't make a proof unsound, but it would break the claim that the proofs can be regenerated.

### R4-06: The scope wording is accurate everywhere else

- Area: Accuracy of the documented scope boundaries.
- Type: Verification. Positive, with one exception (R4-01).
- Evidence: I checked these statements against the code:
  - "53 of 54" modules: the roots list has 53 names and equals `lean/*.lean` minus `RHLink`; the code enforces this in `module_order`.
  - RHLink is reported as `EXTERNAL_NOT_RUN` with its source hash. A standalone module that imports it fails, and so does a ledger declaration mapped to it.
  - "30 queries total": 29 distinct ledger declarations plus `Return.settles_back_full`, matching the static report.
  - `CORE_PASS` covers only the standalone scope, and claim coverage is `NOT_AUTOMATED` on every row.
  - The README line limits itself to "within its recorded scope, not full claim coverage or empirical validity".
  - The handoff's description of the first RHLink failure matches the documentation.
- Small notes: The source locator recognizes only `theorem` and `lemma` at column zero. A ledger link to a `def`, or to a declaration with modifiers on the same line (for example `private theorem`), fails closed. That is safe, but worth one line in the docs before the ledger links to definitions. The trigger paths leave out `tests/test_lean.py`, which is fine until R4-04 is taken up.

## CI status at the time of writing

At the time of writing, the **Lean verification** run 50580502503 had passed the unit tests, the static link check and the elan install, and was building modules. Its result is not part of this review. Per Sol's handoff and the documentation, a complete standalone build has not been claimed until a run reports `CORE_PASS` and its `report.json` is examined. When it finishes, I'll check that the report lists 53 `PASS` modules, 30 declarations with only `propext`, `Classical.choice` and `Quot.sound`, and `project_build_cache_present_at_start: false`.

## Outstanding work (for the maintainer to approve or decline)

1. Fix R4-01 (detector text and a test). This is the only item I'd call necessary before Step 2 is accepted.
2. Consider auditing axioms for every theorem (R4-01 item 2) and resolving every `@proves` name through Lean (R4-04). Both could come from one generated query file per module.
3. One sentence on trust in the Mathlib cache (R4-03), and a note on generated files (R4-05).
