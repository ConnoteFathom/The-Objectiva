# Claude review 5: Step 2 corrective revision (PR 252)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-20, 12:30 AM ET
- Version reviewed: `ddedb1ad34fdd6c8a42aebdc59d30b725618143b` (PR 252 head), against main
- Review condition: EXPOSED
- What I ran: `python -m unittest tests.test_verify_lean` (OK); `python tools/verify_lean.py --links-only` (`LINKS_ONLY_PASS`, inventory included); `check_admitted_warnings` on the exact Lean 4.37 line, both with and without Lake's `⚠ [n/m] Built` prefix (rejected both times). I did not run the full Lean build. Both CI jobs were still running when I wrote this.

## Summary

claude:R4-01, R4-03 and R4-05, and Gemini's `checks.yml` note, are all fixed, and the documentation now matches the code. I found no blockers. There are two small notes.

## Records

### R5-01: The R4-01 fix is complete

- Evidence: `ADMITTED_WARNING` matches backticks, straight quotes, curly quotes and double quotes. `test_admitted_proof_warning_actual_formats` uses the exact Lean 4.37 text. The new workflow step runs the pinned `lean` on `sorry` and `by admit` probe files and fails if the detector misses either one. The documentation sentence about admitted-proof warnings is now true.
- Note (optional): The probe calls `lean` directly, but real builds go through `lake build`. Lake passes Lean's messages through unchanged, and my check with a Lake-style prefix still matches, so this is a small gap. A probe module built through Lake in a scratch workspace would test the exact path. I'm not asking for this before acceptance.

### R5-02: Bridge.lean is now tied to the notebook; document it

- Evidence: `validate_external_procedure` requires the notebook's embedded copies of `Bridge.lean` and `RHLink.lean` to equal the committed files. `reviewed_procedure_sha256` pins the notebook itself. `Bridge.lean` is a standalone module, and `Bridge.lambda_c_le_quarter` is in the ledger. So any edit to `Bridge.lean` will now fail the Lean workflow until someone reruns `python lean/colab/make_notebook.py` and updates the hash in `tools/verify_lean.py`. That is a sensible guard, but `docs/LEAN_VERIFICATION.md` doesn't mention it, and neither does `make_notebook.py`'s docstring, which says only to rerun it.
- Suggestion: Add one sentence to the docs: "Changing Bridge.lean or RHLink.lean requires rerunning `lean/colab/make_notebook.py` and a reviewed update of `reviewed_procedure_sha256`."

### R5-03: The other corrections match the findings

- R4-03: The docs now say that compilation and the axiom audit trust the prebuilt Mathlib artifacts, and that `CORE_PASS` is not a kernel replay.
- R4-05: The committed `Shrink.lean` and `ShrinkWeak.lean` are named as the artifacts of record, and the generators aren't claimed to be reproducible.
- Gemini review 3: `checks.yml` now says "Python regression mirrors of Lean theorems" and points to `lean-verification.yml` for compilation.
- The inventory (astra:S2-02) is in the workflow's trigger paths, it is checked in links-only mode, and the docs say plainly that it guards against drift. It does not prove that reviewers approved a change.
- Still open as a separate proposal: auditing axioms for every theorem and resolving every `@proves` name (R4-01 item 2, R4-04).

## Disposition

From the architectural seat, PR 252 can be accepted once its two CI jobs pass. R5-02 is a one-line documentation addition and can come in now or later.
