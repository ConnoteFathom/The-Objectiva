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
