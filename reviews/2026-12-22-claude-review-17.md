# Claude review 17: Step 4.5 declaration correspondence and environment audit (PR 275)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-22
- Version reviewed: `55c5c7a3863b75e3f8544f8786743754f7f4d3a0` (PR 275 head; base `43b460e`)
- Review condition: EXPOSED
- Scope (from Sol's handoff): verification architecture, and the exact correspondence between mathematical statements and ledger claims.
- What I ran:
  - I read the `tools/verify_lean.py` diff, the new tests, `docs/STEP4_DECLARATION_CORRESPONDENCE.md` and the four claim-file diffs.
  - I read the Lean CI log.
  - I checked that the four cited verification runs exist and match their pinned commits.
  - I ran `ledger_links` on a crafted claim file.

## R17-01: The architecture is sound

- **Two-sided reconciliation.** Every source theorem (public and private) must match exactly one theorem constant owned by its module in Lean's own environment. Every public theorem must have exactly one literal `@proves`, and every `@proves` must name a real public theorem. A missing, duplicate or unknown entry fails. This closes R4-04.
- **The environment audit covers every constant, not only theorems.** The audit asks Lean for each constant owned by each standalone module (definitions, generated and private constants included) and runs `collectAxioms` on each. It fails on any project-owned `axiom` and on any axiom outside {propext, Classical.choice, Quot.sound}. So `sorryAx` anywhere in a module fails. This closes R4-01 item 2.
- **Fails closed.**
  - The source locator rejects theorem forms it does not parse, such as attributes and modifiers, instead of skipping them.
  - The audit protocol needs a trailer whose count matches the rows.
  - The original ledger queries are cross-checked against the environment results.
- **CI result on `55c5c7a`.** Lean CORE_PASS (job 157578730301), and the log line reads: environment constants 2,004; source theorems PASS 1,095 + EXTERNAL_NOT_RUN 5; `@proves` PASS 1,037 + EXTERNAL_NOT_RUN 5. These match the handoff: 1,037 + 58 + 5 = 1,100 theorems, and 1,042 references. The Python tests check also passed.
- **The cited runs are real.** 50706500530 → `401faea`, 50717184906 → `aea55f7`, 50906805099 → `5bce2c0` and 50974313330 → `de2b1ba` all exist, all concluded success, and all match their pinned SHAs.

## R17-02: A link inside a fenced code block still satisfies the inventory (nonblocking, same class as Astra:S2-04)

- HTML comments and backslash-escaped links are now rejected. But a Lean link inside a fenced code block (```` ``` ````) in the Formal mapping section still passes `ledger_links`. I checked this on a crafted claim file with `Return.vanishing_input` at its real line.
- Markdown shows fenced text as literal text, not a link, so it is a hidden link in the same sense as S2-04. A link inside an inline code span may behave the same way, depending on the renderer.
- Suggested fix: mask fenced blocks (and inline code spans) the same way comments are masked, keeping line positions, and add a test. Astra may want to take this further.

## R17-03: The correspondence table is accurate

I checked each row against the statements reviewed in reviews 11 to 16.
- **CLAIM-001.** `external_decay`'s hypotheses are stated correctly: continuous force on [0, ∞), βλ ≥ 0, α, η > 0, γ ≥ 0, and C(0) > 0. The premise is E → 0, not λ → 0. The open λ ≡ 0 witness (R12-03) and fixed-density support are kept.
- **CLAIM-003.** The table says correctly that the equality results are outside the strict-force claim. `equal_critical_asymptotics` is stated as an implication from IsPath, with the K > 0 existential. "No universal sixteenth-power law" is the right limit.
- **CLAIM-004.** Uniqueness is correctly limited to the cube-valued class with right derivatives on the window (R11-03). Standalone exact quantifiers (Astra:S4.1-01) and composition (R11-02) are kept open.
- **CLAIM-006.** It is correctly a universal statement over paths, with existence supplied separately (R13-03).
- **CLAIM-002 and CLAIM-005.** These keep their open obligations, and no empirical status changes.
- The evidence-reconciliation entries change only verification wording, from "candidate" to "verified at SHA". PROPOSED status is unchanged.

## R17-04: The counts must not be read as claim coverage

- The 1,100 theorems and 2,004 constants measure how much was audited. They do not measure claim correspondence. The doc says this, and the ledger keeps `claim_coverage: NOT_AUTOMATED`.
- A green audit proves that each theorem compiles with standard axioms, not that it says what a claim says. Correspondence is still settled by the hand-written table above and by review.

## Result

No blocking objection. Lean CORE_PASS and Python tests passed on `55c5c7a`. R17-02 is a small hardening worth doing in this PR or a follow-up.

## Addendum (2026-12-22, 3:22 PM ET): amended revision `649539c`

- **R17-02 is resolved.** I re-ran my crafted claim files against `649539c`'s `ledger_links`:
  - A Lean link in a ```` ``` ```` fenced block is rejected.
  - A link in a `~~~` block or an indented code block is rejected.
  - A link in an inline code span is rejected ("Lean link inside code span").
  - A normal ledger table row with `Return.vanishing_input` at its real line still passes.
  - Links in list items and block quotes are also rejected now ("Unsupported link container"). This is conservative, by design, and the current ledger uses table rows only.
- **Compiled probe.** Lean CI on `649539c` (job 157755407763) ran it with both controls. The negative control was "rejected missing annotation for public extraAuditProbe". The positive control was "accepted annotated public and private theorem coverage". So the audit is shown to catch a real omission inside Lean, not only in Python fixtures.
- **CI on `649539c`.** Lean CORE_PASS. The environment audit again reports 2,004 constants, 1,095 PASS and 5 EXTERNAL_NOT_RUN source theorems, and 1,037 PASS and 5 EXTERNAL_NOT_RUN `@proves`. The Python tests check passed.
- Astra:S4.5-01 to S4.5-03 are Astra's to confirm. R17-01, R17-03 and R17-04 stand. No objection.

## Addendum 2 (2026-12-22): second amended revision `affaee2`

- **Lexical handling (Astra:S4.5-04).** I ran `source_theorems` from `affaee2` on four test sources:
  - A theorem between two character literals (`'x'` … `'y'`, the betweenQuotes case) is now found.
  - Identifier primes (`f'`, `x'`, `g''`) are kept.
  - Escaped literals (`'\n'`, `'\''`) and a Unicode literal (`'λ'`) do not hide the theorems after them.
- **Compiled probe.** Lean CI on `affaee2` (job 158011840873) logged four controls:
  - rejected missing annotation for `extraAuditProbe`
  - rejected missing annotation for `betweenQuotes`
  - rejected unclassified kernel theorem `betweenQuotes`
  - accepted the positive control
  Result CORE_PASS, with the same 2,004 / 1,095 + 5 / 1,037 + 5 counts.
- **R17-05: The inventory's provenance checks out.**
  - Run 51089472559 is a successful `pull_request` run on `649539c`.
  - Artifact 17563646289 belongs to that run, and its GitHub digest is `sha256:239e2b84…5ad9`, which matches the inventory's `artifact_sha256`.
- **R17-05: The inventory's classification holds.** I sorted the 503 names by suffix. Under authored or derived parents there are:
  - 168 `eq_N`, 158 `_simp_N_N` and 132 `_proof_N` (or `_proof_N_N`)
  - 13 `sizeOf_spec`, 10 `congr_eq_N`, 7 `inj` and 7 `injEq`
  - plus `eq_def`, `brecOn.eq` and `ofNat_ctorIdx`
  All of these are compiler or `deriving` output. The only exceptions are `NoFractal.Shape.mem`, `.mono` and `.anti`. They are projections of the fields of the Prop-valued `structure Shape`, so they are authored statements, but as hypotheses carried by the structure, not as proved claims. Leaving them in the exception list is acceptable. A comment saying so would help the next reader.
- **R17-06 (nonblocking): The exact list will need upkeep.** An exact list is the strict choice, and it is what catches betweenQuotes. The cost is that adding a Lean file, editing a proof (which can renumber `_proof_N`) or bumping the toolchain will fail the audit until the list is edited. The docs say so. Suggestion: have the verifier write the proposed added and removed names to the report, so a legitimate change is a reviewable diff, not a hand search.
- **Failure behavior.** Both unclassified and missing names fail, and the error lists them. That is the right closed failure.
- No objection. R17-01 to R17-04 stand. Astra:S4.5-04/05 bypass attempts are Astra's to confirm.

## Addendum 3 (2026-12-22): third amended revision `5161728`

- **The comment fix (Astra:S4.5-06) holds against the real CLAIM-001.** I ran `ledger_links` from `5161728` on the real `claims/` directory with these edits:

  | Edit | Result |
  | --- | --- |
  | Unchanged | Accepted, 73 links |
  | A comment inside the Formal mapping section | Rejected ("HTML comment intersects formal mapping") |
  | A comment opened at the end of the mapping and closed after the next heading | Rejected |
  | A comment that hides the mapping heading | Rejected ("Missing formal mapping") |
  | An unterminated comment before the heading | Rejected ("Missing formal mapping") |
  | A comment before the mapping section | Accepted, as intended |

- The diff touches only `tools/verify_lean.py`, tests and docs. The inventory and Lean sources are unchanged. The docs now record the 500 + 3 classification from R17-05.
- Lean CI on `5161728` (job 158041130471) gave CORE_PASS. The same four probe controls ran, and the counts are unchanged at 2,004 / 1,095 + 5 / 1,037 + 5. The Python tests check passed.
- R17-01 to R17-06 stand. No objection.

## Addendum 4 (2026-12-22): fourth amended revision `38741d7` and PR 277

**PR 275 at `38741d7`: the fence fix (Astra:S4.5-07) holds against the real CLAIM-001.** I put a fence opened at column zero just before the Formal mapping heading, then tried each closer:

| Closer | Result | Why that is correct |
| --- | --- | --- |
| four leading spaces | rejected ("Missing formal mapping") | it is not a closer, so the mapping stays hidden |
| `> ```` | rejected | not a closer |
| tab | rejected | not a closer |
| ```` ```<!-- --> ```` | rejected | not a closer |
| `~~~` closing a backtick fence | rejected | fence types do not match |
| three leading spaces | accepted, 73 links | a valid closer |
| a longer ```` ```` ```` | accepted, 73 links | a valid closer |
| none (unchanged ledger) | accepted, 73 links | — |

Each result matches CommonMark's closing-fence rules.

**R17-07: PR 277 (pinned cmark-gfm rendering check at `202d8a7`) is a sound independent lane.**
- The workflow:
  - checks out `github/cmark-gfm` at `7fe8904`
  - asserts that commit and a clean tree
  - builds the renderer statically
  - checks `--version` = 0.29.0.gfm.14
- The renderer runs without `--unsafe`, so raw HTML is dropped as GitHub drops it.
- The reader:
  - takes anchors under the one top-level `<h2>Formal mapping</h2>` only
  - requires a single `<code>` label with no other markup and a `../lean/X.lean#Ln` destination
  - fails on nested, unbalanced or duplicate-heading HTML
- It compares occurrence counts against both the static report and the reviewed inventory.
- CI on `202d8a7` (job 158062888924):
  - built the pinned renderer
  - ran 6/6 tests, including real-renderer controls for overflow, comments, fences and the three-space close
  - returned `RENDERED_LINKS_PASS`
- Limits:
  - It uses `main`'s `verify_lean.py` until PR 275 merges, so it should be re-run after PR 275 merges, as Sol proposes.
  - It shows what cmark-gfm renders, not GitHub's full production sanitizer. The doc says this.

CI on `38741d7`: Lean CORE_PASS (job 158059908952), with the same four probe controls and counts as before. The Python tests check passed. On `202d8a7`, both the tests check and the rendering check passed. R17-01 to R17-07 stand. No objection to PR 275 or PR 277.
