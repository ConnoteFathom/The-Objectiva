# Architectural and conceptual review 1: The Objectiva

19 December 2026 · Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer · Maintainer: Connor M. Craven

Review condition: BLIND (no output from Sol, Astra or Gemini had been seen when this review was written). Version: main @ `1af9c5d`.

## Scope and method

This is the first architectural and conceptual review under the participant protocol (`docs/OBJECTIVA_REVIEW_PROTOCOL.txt`). The reviewer is Claude (Opus 5.5), in the role of architectural and conceptual reviewer. It is review only: no code was changed. (The maintainer later asked for this file to be added to `reviews/`.)

- **Version reviewed:** `ConnoteFathom/The-Objectiva`, branch `main`, commit `1af9c5d` (19 Dec 2026, “Add files via upload”, which added the protocol). The previous merge is PR 236.
- **Read:** `README.md`, `AGENTS.md`, `docs/HANDOVER.md`, `docs/GUIDE.md`, `docs/write-up.html`, `docs/exonegalysis.html` (the typeset paper), `lean/README.md`, the Lean definitions that carry the core (`Return`, `Eclipse`, `Words`, `Join`, `Logic`, `Knot`), and the Python core (`dynamics.py`, `text.py`, `certify.py`, `predict.py`, `lexicon.py`, `web.py`) plus `tests/test_lean.py`.
- **Run:** the reader on the anchor sentences and on a handful of probe sentences (shown in the records), the equilibrium finder at the app’s defaults, and the full Python test suite.
- **Not done:** no Lean build. The repository has no `lakefile` or `lean-toolchain`, so Lean cannot be rebuilt from it (see R1-02). No prior Astra or Gemini verdicts were read, to avoid anchoring.

**How to read the records.** Each finding follows the protocol’s claim-record format. Formal status and empirical status are kept in separate fields and are never read as steps toward each other. Severity is the reviewer’s judgment: *high* means a public claim or a core design rule is affected, *medium* means a real inconsistency with limited reach, *low* means hygiene. Record IDs are `R1-nn` (review 1), so later reviews can refer back to them.

## Summary verdict

The mathematical core holds together; the layers around it drift. The paper’s three equations are written identically in the paper, in `dynamics.rhs` and in Lean’s `exoC`/`exoE`/`exoA`, and λc matches in all three. The problems sit at the joints: where words become numbers, where a finite simulation becomes a named ending, and where a Lean theorem is said to be “checked against the code”.

The five findings that matter most:

1. **The rulebook link is nominal** (R1-01, R1-02). CI never runs Lean, and the repository cannot rebuild the Lean project. The `@proves` tests are Python behaviour checks tied to theorem names, not to theorem content.
2. **“Eclipse” means at least six different things** (R1-03). The app’s “Defined by what it is not” is a finite-horizon label that the certifier itself returns as *Undecided*, while the proved “lasting Eclipse” is never used to certify it.
3. **The reader contradicts a maintainer ruling** (R1-04). “I used to be kind” becomes an attribute called *used kind* that ends in Asis on the main input path, though the ruling, the Terms page and `Words.lean` all say it is an Eclipse.
4. **“The app’s constants” has two values of β** (R1-05). Some Lean files use β = 1, others β = 27, and the calibrated β has no effect on any app prediction.
5. **The Lexomorphia layer does not feed the dynamics** (R1-07). Only three counts per cell cross from words to equations; four of the five axioms are labels.

None of these makes a proved theorem false. They affect *semantic adequacy* and *implementation correctness* in the protocol’s sense, and two public claims (“every theorem has a matching check against the engine’s code”; “nothing assumed beyond Lean’s standard foundations”) are stronger than what an outside reader can currently verify. All 713 Python tests pass on this commit (run on 2026-12-19, about 12 minutes); that is implementation evidence only.

## Architecture as built

Words become three counts, the counts become a start state, and the paper’s equations run from there. Lean proves facts about the same equations, and Python tests carry the theorems’ names. The equations themselves agree everywhere checked; every drift found sits at a joint between layers.

![Drift sits at the joints, not in the equations](figures/2026-12-19-claude-review-1-architecture.png)

Read top to bottom on the left for one sentence’s path through the app; the right column is the formal side. The dotted two-way line is the only place where code and proof were compared term by term in this review, and they match.

## Claim records

Thirteen records, highest severity first. Every record names the claim under review as the project states it, so Sol can act on it and Astra can attack it without this review’s reasoning.

### R1-01 · “Every Lean theorem has a matching check against the engine’s code” (high)

| Field | Entry |
| --- | --- |
| Claim | Lean is the rulebook: each theorem has a check in `tests/test_lean.py`, so an update that breaks one is not installed (`docs/GUIDE.md`, `docs/HANDOVER.md` §5). |
| Source / version | `tests/test_lean.py` (349 `@proves` tags), `.github/workflows/checks.yml`, `objectiva/update.py`; main @ `1af9c5d`. |
| Type | Implementation correctness; traceability. |
| Assumptions | A Python test named after a theorem tests what the theorem says. |
| Evidence | CI runs only `python -m unittest` on Python 3.13; it never invokes Lean. `@proves(name)` writes `PROVED[name] = test name` and nothing else: the link is by name. Example: `Words.left_behind_eclipse` is mirrored by a test on “I am no longer kind”, while the Lean file’s own example sentence, “I used to be kind”, reads as Asis in the engine (R1-04). The mirror passes; the drift is invisible to it. |
| Reviewer / date | Claude Opus 5.5, 2026-12-19. |
| Objections | The mirrors are valuable regression tests and catch many real breaks. The overclaim is in the wording “matching check”, not in the tests’ existence. |
| Verification status | UNDER REVIEW. The Python tests are implementation tests; they verify no theorem. |
| Empirical status | Not applicable. |
| Outstanding work | Reword the public claim to “each theorem has a named regression test of the engine”. Add a Lean CI job (needs R1-02). For each mirror, state in one line which hypothesis of the theorem it samples and which it does not. |

### R1-02 · “No gaps, nothing assumed beyond Lean’s standard foundations” (high)

| Field | Entry |
| --- | --- |
| Claim | 54 files, 1,068 theorems, no `sorry`, only Lean’s three standard axioms (`docs/write-up.html` line 176; `docs/GUIDE.md` line 342). |
| Source / version | `lean/*.lean`, `lean/README.md` build log; main @ `1af9c5d`. |
| Type | Formal verification; reproducibility. |
| Assumptions | Anyone can rebuild the proofs from the public repository. |
| Evidence | No `sorry`, `admit` or `axiom` found by search. But the repository has no `lakefile.toml`, `lean-toolchain` or `lake-manifest.json`; the project lives on the maintainer’s PC (`objectiva-lean`), and its `roots` list is edited by hand. Many cloud checks in `lean/README.md` ran “with the statements it uses copied in word for word” as extra axioms; the full builds were on the maintainer’s PC. `RHLink.lean` needs a separate external build. No `#print axioms` output is committed. |
| Reviewer / date | Claude Opus 5.5, 2026-12-19. |
| Objections | The PC build log is detailed and dated, and no reason to doubt it was found. The issue is independent reproducibility, which the protocol’s Lean role requires (toolchain versions, dependencies, axiom report). |
| Verification status | FORMALLY VERIFIED per the maintainer’s own builds; independently INCONCLUSIVE until reproducible. |
| Empirical status | Not applicable. |
| Outstanding work | Commit the lakefile, toolchain and Mathlib manifest. Add a CI job that runs `lake build` and writes a `#print axioms` report for every listed theorem. Keep `RHLink` as a separate optional target. |

### R1-03 · “Eclipse” is one concept across paper, Lean and app (high)

| Field | Entry |
| --- | --- |
| Claim | The app’s third ending, “Defined by what it is not”, is the paper’s Eclipse and the Lean files’ lasting Eclipse. |
| Source / version | Paper Step 1 §1 and Step 2 (iii); `lean/Eclipse.lean`, `Lasting.lean`, `LastingAny.lean`; `objectiva/dynamics.py` `classify`; `objectiva/certify.py`. |
| Type | Semantic adequacy; terminology. |
| Assumptions | A label shown in the app refers to a proved property of the path. |
| Evidence | At least six operational meanings (see the terminology table). The app labels a cell “eclipse” when E > C at t\_end = 400 (`classify`), a finite-horizon test. Algorithm 1 has only Asis, Vanature and Undecided verdicts. Run: `python -m objectiva text "You are what I say to be."` ends at (0.729, 0.995, 0.735) “eclipse”, **certified Undecided**. The proved lasting-Eclipse box (`LastingAny`) is not used to certify anything. The paper says a state with C = 0 < E is both Vanature and Eclipse; `classify` calls it Vanature only. |
| Reviewer / date | Claude Opus 5.5, 2026-12-19. |
| Objections | At the app’s defaults and λ = 0.01 the anchor does sit near a stable resting Eclipse (0.729, 0.995, 0.735), which the equilibrium finder confirms. So the label is right in this case, but for an unproved reason. |
| Verification status | Lasting Eclipse: FORMALLY VERIFIED (within stated constants and windows). App label: not linked to it. |
| Empirical status | Not supported: no outside test has shown that a marked Eclipse in people’s words matches. |
| Outstanding work | Name the variants (transient, resting, lasting). Add a certified Eclipse verdict to `certify.py` that checks the enclosure is inside a `LastingAny` box, and show “not certified” otherwise. |

### R1-04 · “I used to be X” reads as an Eclipse (high)

| Field | Entry |
| --- | --- |
| Claim | Maintainer ruling: “I used to be X” and “no longer” are Eclipse (left behind: +1 told true, +2 told false). Stated in `lean/Words.lean` header and line 169, `objectiva/concepts.py` (Terms page), HANDOVER §3. |
| Source / version | `objectiva/text.py` lines 219–231; `objectiva/ingest.py` line 232; `objectiva/caption.py` line 229. |
| Type | Implementation correctness; semantic drift. |
| Assumptions | One canonical reader serves every input path. |
| Evidence | The core reader handles only “no longer”. `python -m objectiva text "I used to be kind."` gives attribute **“used kind”**, told true, start (0.5, 0, 1), certified **Asis**. The app’s ready-lines path (`web.run_lines(["Ana: I used to be kind."])`) gives the same. Only the importer and the captioner rewrite “used to be” into “no longer”. “I used to be kind, but not anymore” yields a second cell called “anymore” that lets go. The Lean theorem is about record arithmetic and is correct; the sentence-to-record step is not formalized. |
| Reviewer / date | Claude Opus 5.5, 2026-12-19. |
| Objections | None found. |
| Verification status | Record arithmetic: FORMALLY VERIFIED. Sentence reading: REJECTED as implemented (contradicts the ruling on the main path). |
| Empirical status | Not applicable until fixed. |
| Outstanding work | Move the rewrite into `text.py` so every path shares it; add “I used to be kind” to the `Words` mirror test. Decide what “I was kind” means (it reads as Asis today). |

### R1-05 · “The app’s constants” and "β ≈ 27 is the only calibrated constant" (medium)

| Field | Entry |
| --- | --- |
| Claim | Results “at the app’s constants”; β ≈ 27 is calibrated (HANDOVER §3, `docs/GUIDE.md` line 383). |
| Source / version | `objectiva/text.py` `DEFAULT_PARAMS = (5, 1, 1, 7, 1)`; `lean/Shrink.lean`, `Kink.lean`, `NoLoop.lean` (β = 1, λc = 35/36); `lean/Lasting.lean` line 12 (β = 27). |
| Type | Terminology; semantic adequacy. |
| Assumptions | “The app’s constants” names one parameter vector. |
| Evidence | Two vectors are in use. β enters only as βλ, so the results transfer by rescaling λ, and no theorem is wrong. But prose quotes raw λ ("λc ≈ 0.97", "λ below about 0.03"), valid only with β = 1. The app uses β = 1 and treats λ as a unitless dial, so the calibrated β changes no app output. |
| Reviewer / date | Claude Opus 5.5, 2026-12-19. |
| Objections | β ≈ 27 matters inside the language-model experiment’s time units; that use is legitimate there. |
| Verification status | Theorems: FORMALLY VERIFIED. Terminology: REVISED proposed. |
| Empirical status | β ≈ 27: supported only within the Pythia withdrawal runs; carries nothing into the app. |
| Outstanding work | State every theorem in the effective force βλ. Define “app constants” once as (α, γ, δ, η) = (5, 1, 7, 1). Either give λ a measured unit or drop “calibrated” from app-facing text. |

### R1-06 · The anchor sentences end where they should (medium)

| Field | Entry |
| --- | --- |
| Claim | “I will be what I am”, “God Object, Man Subject” and “You are what I say to be” end in Asis, Vanature and a lasting Eclipse. |
| Source / version | `README.md` (“Defaults … chosen so those three anchor sentences end in Asis, Vanature and a persistent Eclipse”); `Words.anchor_*`. |
| Type | Calibration; risk of circularity. |
| Assumptions | The anchors are evidence that the reader and equations work. |
| Evidence | The reader’s start points for the anchors were placed by the maintainer, and the constants and λ = 0.01 were then chosen to give the three endings. From the Eclipse anchor’s start, λ = 0.02 ends Eclipse and λ = 0.03 ends Asis. So the anchors are fitted, not tested. |
| Reviewer / date | Claude Opus 5.5, 2026-12-19. |
| Objections | The docs do say “chosen so”; the issue is that the anchors are also shown as demonstrations. |
| Verification status | FORMALLY VERIFIED that the anchors start where placed (a definition check). |
| Empirical status | None: fitted by construction. |
| Outstanding work | Label anchor results “calibration targets” wherever shown. Use held-out sentences for any demonstration. |

### R1-07 · Lexomorphia is the layer that reads words into the Exonegalysis (medium)

| Field | Entry |
| --- | --- |
| Claim | Lexomorphia Objectiva’s five axioms (Vanature, Omniture, Candature, Exature, Ambiture) are the reading layer of the engine (README “A speaker”; `lexicon.py`). |
| Source / version | `objectiva/lexicon.py`, `objectiva/text.py`, `lean/Join.lean` (`reading rs we`). |
| Type | Architecture; semantic adequacy. |
| Assumptions | The axiom a clause is sorted into affects where the self goes. |
| Evidence | A cell’s start depends only on three counts: told true, told false and “we” (`Join.reading`). Of the five axiom tags, only Omniture changes routing (it reaches every cell). The others are shown beside each line and counted, but feed no equation. The word lists count function words (“is”, “the”, “was”, “of”) as axiom words, and that profile is not used downstream. |
| Reviewer / date | Claude Opus 5.5, 2026-12-19. |
| Objections | Lexomorphia may be intended as an interpretive frame, not a numerical input. If so, the prose should say so. |
| Verification status | `Join.lean`: FORMALLY VERIFIED that the count-level join holds. The axiom-level join: not formalized. |
| Empirical status | None. |
| Outstanding work | Maintainer decision: is Lexomorphia an annotation layer or an input? Options are in “Alternative architectures” (A3). |

### R1-08 · One name per concept across layers (medium)

| Field | Entry |
| --- | --- |
| Claim | Terms carry stable meanings across the frameworks, app and proofs. |
| Source / version | Papers, `lexicon.py`, `dynamics.py`, app text, Lean docstrings. |
| Type | Terminology; conceptual coherence. |
| Assumptions | A reader can map each term to one object. |
| Evidence | Several terms name objects at different levels. “Vanature” is an axiom (“It cannot”, Object/Subject roles), the empty set V₀, and an ending (C = 0). “Ambiture” is an axiom (“we”), the operator 𝔄 and the coherence variable A. The ending names come in four registers (paper, app, Lean prose, informal). The anchor “God Object, Man Subject” is tagged with the Vanature *axiom* and ends in the Vanature *ending*, which hides that these are two different things. See the terminology table. |
| Reviewer / date | Claude Opus 5.5, 2026-12-19. |
| Objections | Shared names may be the author’s deliberate claim that the axiom and the ending are one. If so, that is a substantive thesis needing its own record, not a naming convention. |
| Verification status | PROPOSED: a glossary with level-qualified names. |
| Empirical status | Not applicable. |
| Outstanding work | Maintainer to rule whether the shared names assert identity. Sol to add a glossary to `docs/` and use qualified names in Lean docstrings. |

### R1-09 · Theory checks test Lean results against the maintainer’s marks (medium)

| Field | Entry |
| --- | --- |
| Claim | More → Research → Theory checks tests three predictions from Lean results against marks in My pieces (`objectiva/predict.py`). |
| Source / version | `predict.py` `check_pieces`, `order_rule`; `lean/Return.lean` (Kamke), `SharedRivals.order_broken`. |
| Type | Scope; empirical method. |
| Assumptions | Kamke’s order applies to any two cells. |
| Evidence | The order rule pools every cell from every piece into one list, whatever each piece’s force, constants, rivals, ω or κᵣ. Kamke’s order holds only for paths under the same equations with the same or ordered force, and `SharedRivals.order_broken` proves rivals break it. So most compared pairs are outside the theorem. Prediction 2 (a marked Eclipse starts with C > 0 and E > 0) follows from the reader’s design. Memory records that pieces were marked with predictions visible. |
| Reviewer / date | Claude Opus 5.5, 2026-12-19. |
| Objections | The shuffle baseline is a sensible control within the pooled set. |
| Verification status | Implementation: REVISED proposed (scope filter). |
| Empirical status | INCONCLUSIVE: the pooled test cannot support or refute the theorem. |
| Outstanding work | Compare only pairs from the same piece, same settings, rival-free cells. Report n per stratum. Label prediction 2 as a consistency check. |

### R1-10 · Interpretive Lean files count as results about the framework (medium)

| Field | Entry |
| --- | --- |
| Claim | The theorem count and proof map include the frameworks’ philosophical extensions (“I” as one, play, stances, prepositions, objective judgment, physics links, Step 4 links, the Riemann bridge). |
| Source / version | `Ones`, `Play`, `Stances`, `Prepositions`, `Game`, `Objective`, `Physics`, `Synthesis`, `Bridge`, `RHLink`. |
| Type | Semantic adequacy; protocol §5. |
| Assumptions | A formalized statement establishes the philosophical reading attached to it. |
| Evidence | These files are checked, but what they show is that a chosen definition has a property. `asis_is_one` proves a property of the definition called “one”; whether that captures “I as one” is a philosophical claim. Protocol §5: a proposition “must not be presented as an empirical finding merely because it has been formalized”. The public headline count mixes these with the dynamics results. |
| Reviewer / date | Claude Opus 5.5, 2026-12-19. |
| Objections | The docs already call the Riemann, CH and fractal links analogies. The issue is the shared count and map placement, not the wording of each file. |
| Verification status | FORMALLY VERIFIED within their definitions; semantic adequacy UNDER REVIEW. |
| Empirical status | Not applicable. |
| Outstanding work | Split the count: core dynamics; at fixed constants; numerical certificates; optional extensions; interpretive formalizations. Mark the last group on the proof map. |

### R1-11 · The published theorem count (low)

| Field | Entry |
| --- | --- |
| Claim | 1,068 theorems in 54 files. |
| Source / version | README, GUIDE, write-up, start-here; `objectiva/proofmap.py`. |
| Type | Traceability. |
| Assumptions | The count is reproducible by a stated rule. |
| Evidence | A search for `theorem`/`lemma` declarations (including `private`) finds 1,013 in 54 files. The proof map counts 1,068 by its own rule, which is not written down. Many theorems are instances at fixed constants or exact-fraction runs (for example `Kicks.lean`). |
| Reviewer / date | Claude Opus 5.5, 2026-12-19. |
| Objections | The difference may be legitimate (for example `def … : Prop` proofs or namespaced duplicates). |
| Verification status | UNDER REVIEW. |
| Empirical status | Not applicable. |
| Outstanding work | Document the counting rule in `lean/README.md` and print it with the count. |

### R1-12 · One set of equations in Lean (low)

| Field | Entry |
| --- | --- |
| Claim | Every Lean file is about the same system (`Join.lean` §5). |
| Source / version | `exoC`/`exoE`/`exoA` defined separately in 8 files (Asis, Certify, Eclipse, LetGo, PathExists, Regions, Return, Settle); `Verdict` in both `Knot` and `Logic`. |
| Type | Architecture; maintainability. |
| Assumptions | Copies stay identical. |
| Evidence | `Join.lean` proves the copies agree. That proof is the only guard, and it holds only if `Join` is rebuilt after any edit. The duplication exists so each file can be checked on its own on a memory-limited PC. |
| Reviewer / date | Claude Opus 5.5, 2026-12-19. |
| Objections | A reasonable workaround for the maintainer’s hardware. With CI building Lean (R1-02) it is no longer needed. |
| Verification status | FORMALLY VERIFIED (agreement proved in `Join`). |
| Empirical status | Not applicable. |
| Outstanding work | Once R1-02 lands: one `Core.lean` with the equations and verdicts, imported everywhere. |

### R1-13 · The reader describes real people (context record)

| Field | Entry |
| --- | --- |
| Claim | Implied by the app’s output for people’s words: Holds, Let go or Defined by what it is not. |
| Source / version | `experiments/README.md`; persona, relapse and prediction-4 runs (Dec 2026). |
| Type | Empirical validity. |
| Assumptions | Word counts of told true / told false / “we” track a person’s self-description over time. |
| Evidence | Every outside test failed. Persona drift r = −0.05; relapse AUC 0.50, then 0.51 with reader v3 (pre-registered); prediction 4 failed three times in language models. The public pages already state “the mathematics is proved; whether the reader describes real people is not shown”. |
| Reviewer / date | Claude Opus 5.5, 2026-12-19. |
| Objections | None; recorded so formal and empirical status sit side by side. |
| Verification status | Not applicable. |
| Empirical status | Not supported (three outside tests at chance). |
| Outstanding work | Architectural only: keep the reader swappable (A1) so a better reader can be tested without touching proved code. |

## Terminology: one term, many meanings

The same word names different objects at different levels. A proposed qualified name is given for each, so prose, Lean docstrings and app text can say which one they mean. The maintainer decides whether any shared name is meant to assert that two levels are the same thing (R1-08).

| Term | Where | What it means there | Proposed qualified name |
| --- | --- | --- | --- |
| Eclipse | Paper Step 1 §1 | Sets: C ⊆ E | set Eclipse |
| Eclipse | Paper Step 2 (iii) | Densities: c ≤ e almost everywhere; scalar strict form E > C | graded Eclipse |
| Eclipse | `Eclipse.lean` | A rest with C > 0, E > 0, C ≤ E | resting Eclipse |
| Eclipse | `Lasting.lean`, `LastingAny.lean` | A stable rest whose box is never left | lasting Eclipse |
| Eclipse | `dynamics.classify`, app “Defined by what it is not” | E > C at t\_end = 400, not certified | Eclipse at horizon |
| Eclipse | Reader (`text.py`) | Records “imposed” (1, 2) and “left behind” (1, 2) | Eclipse reading |
| Eclipse | Maintainer | “A linguistic wound left when perception defines itself by what it is not” | Eclipse (concept) |
| Vanature | Lexomorphia axiom | “It cannot”; Object/Subject roles | Vanature axiom |
| Vanature | Paper Step 1 | V₀ = ∅, the empty internal set | Vanature set |
| Vanature | Dynamics and app | C = 0 at the end; app “Let go” | let-go ending |
| Ambiture | Lexomorphia axiom | “We will be what we are”; “we” clauses | Ambiture axiom |
| Ambiture | Paper Step 1 | The operator 𝔄(u, w) = u ⊗ w | Ambiture operator |
| Ambiture | Paper Step 3 | Coherence A and its equation | coherence A |
| Asis | Paper | (C, E, A) = (1, 0, 1) | Asis rest |
| Asis | App, Lean prose | “Holds”, “comes home” | home ending |
| Asis | Lexomorphia anchor | “I will be what I am” | Asis anchor |
| app constants | `Shrink`, `Kink`, `NoLoop` | (5, 1, 1, 7, 1) | use βλ |
| app constants | `Lasting.lean` | (5, 27, 1, 7, 1) | use βλ |
| unresolved / Undecided | `classify` vs `certify` | No named end at horizon vs no certificate | keep both, never merge |

Two things stand out. First, “Eclipse” ranges from a set inclusion to a stable attractor to a felt wound; only the lasting form is a long-run ending, and the app shows the horizon form. Second, three Lexomorphia axioms share names with Exonegalysis objects (Vanature, Ambiture, and Asis via its anchor). That is either a deliberate thesis or a collision, and the documents do not say which.

## Alternative architectures

Five options, each aimed at one or more records. A1, A2 and A4 are recommended; A3 needs a maintainer ruling first; A5 is optional. None changes the paper’s equations.

| Option | What changes | Fixes | Cost and risk | Recommendation |
| --- | --- | --- | --- | --- |
| A1 · One canonical reader | Every input path (text, speak, Bath, ready lines, importer, captions, Talk) calls one `read(sentence) → records` function. The importer’s rewrites (“used to be” → “no longer”) move into it. A versioned reader-rules table lists each pattern and its record, with a test per row. | R1-04, part of R1-13 | Small code change. Some saved pieces will re-read differently; old results need a reader version stamp. | Do first. |
| A2 · Reproducible Lean, and tests that compare against Lean | Commit `lakefile.toml`, `lean-toolchain` and the Mathlib manifest; one `Core.lean` holds the equations and verdicts; CI runs `lake build` with a Mathlib cache and publishes a `#print axioms` report. Where a theorem is about a computable quantity (λc, rest points, Algorithm 1 steps, kick sizes), Lean emits exact test vectors with `#eval` that the Python mirror must match. | R1-01, R1-02, R1-12 | CI minutes rise, and the billing limit already blocked Actions once. The maintainer’s PC stops being the only builder, which also removes the bus factor. | Do second. |
| A3 · Lexomorphia as an input, or as an annotation | Either the axiom tag becomes part of the record (for example Exature always routes to E, Ambiture always sets a ω link, Vanature always zeroes candature), formalized in `Join`; or the docs say plainly that the five axioms annotate a reading and the dynamics see three counts. | R1-07, R1-08 | The input route is a framework change and needs the maintainer’s ruling. The annotation route is wording only. | Maintainer to choose. |
| A4 · Certified endings only | `certify.py` gains a third verdict: the enclosure is inside a `LastingAny` box, so the path stays a lasting Eclipse. The app shows a badge (“proved” vs “simulated to t = 400”) and flags when the constants leave the proved range. | R1-03, R1-05 | Needs the box half-width from `LastingAny` in computable form. More results will read “not certified”, which is honest but less tidy. | Do third. |
| A5 · Machine-readable claim registry | A `claims/` folder of records in the protocol’s format, each linking prose anchors, Lean names, tests and both statuses. Counts and status lines on public pages are generated from it. | R1-10, R1-11, protocol §4 | One more file per claim. Pays off once Sol, Astra and Gemini all write records. | Optional; useful if the protocol is kept. |

A larger alternative was considered and not recommended: splitting the repository into a “core” package (equations, certifier, core Lean) and an “interpretations” package (reader, app, interpretive Lean files). It would make the formal/empirical boundary visible, but the maintainer works without git and the app’s self-updater assumes one repository. The proof-map grouping in R1-10 gets most of the benefit for little cost.

## Outstanding work

The maintainer decides what enters the repository; the owners named here are the protocol’s roles.

**For the maintainer (decisions)**

- [ ] Rule on R1-08: do shared names (Vanature axiom and ending; Ambiture axiom, operator and coherence) assert identity?
- [ ] Rule on A3: is Lexomorphia an input to the dynamics or an annotation layer?
- [ ] Rule on “I was kind” (simple past): Asis as today, or left behind like “used to be”?
- [ ] Approve or decline A1, A2, A4 for Sol to build.

**For Sol (building, once approved)**

- [ ] A1: one canonical reader; add “I used to be kind” and “I used to be kind, but not anymore” to the reader tests (R1-04).
- [ ] A2: commit the Lean build files, add a Lean CI job and an axiom report (R1-01, R1-02).
- [ ] Reword “matching check against the engine’s code” and “nothing assumed beyond Lean’s standard foundations” until A2 lands (R1-01, R1-02).
- [ ] State theorems in βλ and define “app constants” once (R1-05).
- [ ] Restrict Theory checks’ order rule to comparable pairs (R1-09).
- [ ] Write down the theorem-counting rule and split the count by kind (R1-10, R1-11).

**For Astra (adversarial checks worth running)**

- [ ] Try to find a sentence the maintainer would call an Eclipse that the reader sends to Asis, beyond “used to be” (R1-04).
- [ ] Check whether any theorem marked “at the app’s constants” silently depends on β rather than βλ (R1-05).
- [ ] For three `@proves` mirrors chosen at random, find an engine change that breaks the theorem’s meaning but passes the test (R1-01).
- [ ] Test whether the anchors still end correctly under constants fitted without them (R1-06).

**For the next review (Claude)**

- Re-run this review after A1 and A2, and check the Lean build directly if the build files are committed.
