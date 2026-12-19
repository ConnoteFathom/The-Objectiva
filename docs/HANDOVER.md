# Handover guide for a new AI collaborator

This guide is for an AI agent (written with ChatGPT Astra in mind) taking over work on *The Objectiva*. It was written on 19 December 2026 by Claude Opus 5.5. Claude built the code, the app and the Lean proofs between October and December 2026, under the author's direction. Read this first, then `README.md`, `docs/GUIDE.md` and `lean/README.md`.

## 1. What the project is

*The Objectiva* is a research project by Connor M. Craven (ConnoteFathom). It has three parts:

- **Two frameworks written by the author.** *Lexomorphia Objectiva* is a one-page framework about how self-statements are read. *The Exonegalysis* is its formal core: three numbers per self-description, C (told true, the self's hold), E (told false, the outside "not") and A (wholeness, or coherence), driven by a force λ. The papers are archived on Zenodo at doi.org/10.5281/zenodo.25364336.
- **An app** (`objectiva/`). It is plain Python with no outside libraries, plus a local web page. It turns words into C, E and A, runs the paper's equations, and predicts one of three endings: **Holds** (Asis), **Let go** (Vanature) or **Defined by what it is not** (Eclipse).
- **Lean 4 proofs** (`lean/`). At the time of writing there are 1,068 theorems in 54 files (34,807 lines), with no `sorry` and no extra axioms.

The honest status, which every public page uses, is: **the mathematics is proved; whether the reader of words describes real people is not shown.** Every outside test against real people came out at chance. The tests were an AI persona-drift ruler and relapse badges on a sobriety forum (see `experiments/README.md`). Outside tests are paused until there is data where reading from words alone clearly works.

## 2. How the author works (please keep these)

- **The author directs and merges; the AI builds.** Work happens on a branch and goes to `main` through a pull request. The author merges every PR themselves. Never push to `main`.
- **Step by step for anything on the author's computer.** They use Windows with PowerShell and Python 3.15, without git. They are not experienced with terminals. Give one command at a time and say what they should see. They also have Lean 4 and Mathlib in VS Code (project `objectiva-lean`). For model runs they use Colab with A100 or L4 GPUs.
- **Native only.** The app must never call an outside AI or API. Everything it does comes from its own built-in rules, on the user's computer.
- **American spelling** in app and doc text.
- **Plain language.** The docs say "the author" (not "you" or "the owner"). They use the app's plain names (Holds, Let go, Defined by what it is not) beside the paper's terms.
- **No half pieces.** Do each item as completely as possible, most necessary first. Don't ship "solid partial" steps.
- **Be honest about limits.** Report failed tests as failures. Call analogies analogies (for example, the Riemann, continuum-hypothesis and fractal links). Don't let the theorem count stand in for evidence about people.
- **The author's readings may be used.** The author has a standing OK for the AI to work their readings and findings into the project where they help. Mark which readings are the author's and which are the AI's.

## 3. Rulings the author has made (do not reopen without asking)

| Topic | Ruling |
|---|---|
| Anchor sentences | Asis = "I will be what I am". Vanature = "God Object, Man Subject". Eclipse = "You are what I say to be". |
| "You must be what I am" | This is passing on a shared form, **not** an Eclipse. The reader follows that rule. |
| Eclipse, in the author's words | "A linguistic wound left when perception defines itself by what it is not". "I used to be X" and "no longer" read as Eclipse. |
| Equations | The paper's equations stay unchanged. β ≈ 27 (in calibration units) is the only fitted constant. The app's defaults are α = 5, γ = 1, δ = 7, η = 1. |
| Extensions | Rivals κ (strength 2 when rivals are used), rehearsal ρ, shared "not", the "we" coupling ω and shared hold κᵣ. They are not in the paper and are set under Advanced → Constants; shared "not", ω and κᵣ are off by default. Each one is proved in Lean. |
| Open problems | (1) No loops below λc for constants other than the app's. This needs Smith's 3-D theory, which is not in Mathlib. (2) No middle band outside the lasting window. (3) Prediction 4 (slowing near λc) failed in language models and is still open for people. These stay open until better tools or data exist. |
| Blind checks | The author will not do blind checks. The Blind test was removed in v1.2. |
| Grounding position | Panpsychism in the author's words: "we feel because we exist". This is philosophy, not something the project tests. |

## 4. The repository

| Path | What is there |
|---|---|
| `objectiva/` | The engine and app server. Start with `dynamics.py` (the equations, λc, thresholds), `text.py` and `lexomorph.py` (the reader), `logic.py` (four-valued verdicts), `certify.py` (Algorithm 1), `bath.py` (rooms of speakers), `app.py` and `web.py` (the app) and `update.py` (the self-updater). |
| `objectiva/page/` | The app's web page (12 JS files, `index.html`, `pair.html`, `proofs.html`, `style.css`). |
| `lean/` | The proofs. `lean/README.md` has one row per file, and that row is required (see section 5). `lean/tools/` generates `Shrink.lean` and `ShrinkWeak.lean`. |
| `tests/` | About 713 tests (`python -m unittest`). The tests in `tests/test_lean.py` mirror the Lean theorems. |
| `experiments/` | Calibration and outside-test scripts and their results. `experiments/README.md` is the record. |
| `docs/GUIDE.md` | The user guide. A public web copy is built from it. |
| `Start Objectiva.bat` / `.command` | One-click start on Windows and on Mac. |

The commands to know are in `docs/GUIDE.md` under "Terminal commands". The main ones: `python -m objectiva app` opens the app, `python -m unittest` runs the tests, and `python -m objectiva paper` reruns the paper's checks.

## 5. Rules the code enforces

- **Lean is the rulebook.** Every Lean theorem needs a matching check in `tests/test_lean.py`, tagged `@proves`, and a row in `lean/README.md`. A coverage test fails if either is missing. The updater refuses to install a version whose tests fail, so a broken check stops the app from updating.
- **A new Lean file** needs its row in `lean/README.md`, its checks, and an entry in `SECTIONS` and `TITLES` in `objectiva/page/proofs.html`. Without those, it shows under "More results" on the proof map. The Lean project with its lakefile lives on the author's PC (`objectiva-lean`), not in this repository: if other files import the new file, tell the author to add it to the `roots` list there.
- **The author checks Lean on their PC.** After a Lean PR merges, give them the file name to build, one step at a time. On their PC: if many files rebuild, run `lake build X` for one file at a time, and if memory runs out, close the other Lean tabs and restart the server. Their Mathlib uses the `push Not` spelling and a style linter. Prefer `simp only` and `change` over `show`, and keep lines short.
- **GitHub Actions** (`.github/workflows/checks.yml`) runs the tests on every PR. In December it was sometimes blocked by a billing limit on the author's account. If CI does not start, tell the author rather than guessing.

## 6. Public pages and keeping counts in step

The repository is public, with Apache 2.0 for the code and CC BY 4.0 for the docs (see `LICENSE` and `NOTICE`). The code archive DOI is doi.org/10.5281/zenodo.25363901. These pages are linked from the author's Linktree:

- Start here: https://claude.ai/artifact/4UwvVguwKRUyiDCNN637Mx
- Write-up: https://claude.ai/artifact/LhKr5KsAwmmQjPXmzjAfQy
- Guide: https://claude.ai/artifact/DhWzPfiv7wkPddQnLmfTRq (built from `docs/GUIDE.md`)
- Proof map: https://claude.ai/artifact/FBcaT2weNrcQGRjG1PeEnS. Rebuild it with `python -m objectiva.proofmap proof-map.html`. It is the same page as More → Proofs in the app.
- Construct catalogue, theory doc and testable-predictions doc are also on claude.ai.

These pages are hosted on claude.ai under the author's account. A different AI probably cannot republish them.

**Failsafe copies live in this repository**, in `docs/`, and are served by GitHub Pages at https://connotefathom.github.io/The-Objectiva/ : `index.html` (start here), `write-up.html`, `guide.html`, `proof-map.html`, `lexomorphia.html`, `exonegalysis.html`, the papers in `docs/files/`, and PDFs of the four claude.ai docs in `docs/archive/`. Their links point at each other, not at claude.ai. If the claude.ai pages ever go away, these copies are the masters: edit them here. After a Lean change, rebuild the proof map with `python -m objectiva.proofmap docs/proof-map.html`. The rebuilt file loses two things the copy has, so add them back: the `<!DOCTYPE html>`/`<meta charset="utf-8">` lines at the top, and the "← Start here" button (the `fs-home` link after `</style>`). If you change something they describe, tell the author what changed, so they can update the page or ask Claude to. Whenever the Lean files or the code change a lot, the same counts need updating everywhere:

- theorems and Lean files (from `python -m objectiva.proofmap /tmp/x.html`)
- Lean lines
- code lines (engine `objectiva/*.py`, page, tests, experiments)
- test count

These counts appear in `README.md`, `docs/GUIDE.md` (two places), the write-up, start-here, the catalogue and the theory doc.

## 7. Where things stand (19 December 2026)

- **Proved.** The paper's every provable claim. The λc tipping point, hysteresis, and coming home at exactly λc. The threshold curve (continuous, with home, let-go and lasting-Eclipse bands). No loops at every force at the app's constants. Groups (three fates, group thresholds, no jumps). Rivals with shared hold. No fractal edges. Algorithm 1's soundness. Prop 3(c) relapse kicks. The Riemann bridge, which is a shared mirror only and does not prove anything about zeta. Plus the author's extensions: objective judgment, "I" as one, play, games, logic stances, prepositions, and the Step 4 links.
- **Not shown.** That the reader turns real people's words into the right C, E and A.
- **App.** v1.2, a delta updater, the Research menu (Read speech, Who knows?, Theory checks), Talk, My pieces and a phone view.
- **A cold examination** (on claude.ai) recommends three things: an outside expert's reply, a blind test with independent human coders, and a pause on new frameworks and new Lean files while those happen. Weigh that before adding more.

## 8. Good first steps

1. Clone the repository, run `python -m unittest`, and open the app with `python -m objectiva app`.
2. Read `lean/README.md` from top to bottom. It is the most exact description of what is known.
3. Ask the author what they want next before starting anything large. Their priorities have changed often, and they decide.
