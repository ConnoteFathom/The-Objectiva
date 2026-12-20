# The Objectiva

> **Scope.** *The Objectiva* is a research project by Connor M. Craven ([ORCID 0009-0005-8948-4105](https://orcid.org/0009-0005-8948-4105), also known as ConnoteFathom). It covers two frameworks, *Lexomorphia Objectiva* and *The Exonegalysis*, together with an app that runs them and Lean 4 proofs of their mathematics. It is not related to any other product, company or framework named "Objectiva". Papers: [doi.org/10.5281/zenodo.25364336](https://doi.org/10.5281/zenodo.25364336). Code archive, all versions: [doi.org/10.5281/zenodo.25363901](https://doi.org/10.5281/zenodo.25363901).

An app (and execution engine) for Lexomorphia Objectiva and its formal core, The Exonegalysis: it turns words into states, runs them under the paper's equations, and says where each self-description ends. It uses only the Python standard library (3.10 or newer, including 3.15). Its mathematics is proved in Lean 4 in [`lean/`](lean/README.md).

Read it online: [start here](https://claude.ai/artifact/4UwvVguwKRUyiDCNN637Mx), the [plain-language write-up](https://claude.ai/artifact/LhKr5KsAwmmQjPXmzjAfQy), the [guide](https://claude.ai/artifact/DhWzPfiv7wkPddQnLmfTRq) and the [proof map](https://claude.ai/artifact/FBcaT2weNrcQGRjG1PeEnS). The author is Connor M. Craven ([ORCID 0009-0005-8948-4105](https://orcid.org/0009-0005-8948-4105)), known online as ConnoteFathom ([@connotefathom](https://www.instagram.com/connotefathom/)). Permanent records on Zenodo: the write-up and both framework papers at [doi.org/10.5281/zenodo.25364336](https://doi.org/10.5281/zenodo.25364336), and archived copies of this code at [doi.org/10.5281/zenodo.25363901](https://doi.org/10.5281/zenodo.25363901) (always opens the newest release; each release also has its own DOI). To cite it, use the papers DOI or [CITATION.cff](CITATION.cff) (GitHub's **Cite this repository** button). The code and proofs are under the [Apache 2.0 license](LICENSE); the written documents are under CC BY 4.0 (see [NOTICE](NOTICE)).

**How it is built.** The code, the app and the Lean proofs are written with [Claude Opus 5.5](https://www.anthropic.com/claude), Anthropic's AI model, working in Claude Code under the author's direction; the ideas, the two frameworks and every decision are the author's. Earlier, ChatGPT (OpenAI) helped in the first stages of writing the two frameworks, before the author switched to Claude, and Gemini (Google) was sometimes used as an extra check. Commits it made carry a `Co-Authored-By: Claude Opus 5.5` line. The app itself uses no AI when it runs: only its own built-in rules.

## Download

**Before you download:** this is a research tool for exploring two frameworks. It is not a diagnostic, clinical or therapeutic tool, and it must not be used to judge, label or make decisions about real people. It is provided as-is under the Apache 2.0 license, with no warranty of any kind, and the author is not responsible for how it is used.

**[Download The Objectiva (ZIP)](https://github.com/ConnoteFathom/The-Objectiva/archive/refs/heads/main.zip)**: free, for Windows and Mac, no account needed. It runs on your own computer and sends nothing anywhere.

- **Windows:** unzip it (right-click, **Extract All**), open the folder and double-click **Start Objectiva**. If Windows says *Windows protected your PC*, click **More info**, then **Run anyway**. If Python is missing, it offers to install it for you (press **Y**).
- **Mac:** install Python once from [python.org](https://www.python.org/downloads/macos/), then open the unzipped folder and double-click **Start Objectiva.command**. The first time, the Mac blocks it: open **System Settings → Privacy & Security** and click **Open Anyway**.

After that the app keeps itself up to date. Step-by-step help with every click is in the guide's [Getting started](docs/GUIDE.md#getting-started).

New here? Start with the [plain-language guide](docs/GUIDE.md), which explains what the engine does and how to use it without assuming any Python or terminal experience.

## Use it without the terminal

Double-click **Start Objectiva.bat** in this folder on Windows, or **Start Objectiva.command** on a Mac (both find Python 3.10 or newer, and say how to get it when it is missing; the Windows one offers to install it with winget). On Windows the first start also makes a **The Objectiva** shortcut on the desktop and in the Start menu, and the page opens in its own window; close that window to stop. On a Mac a Terminal window opens beside the page: leave it open, and close it to stop. The **? Help** button opens a short manual, and [docs/GUIDE.md](docs/GUIDE.md) explains everything in plain language. 

The first time it opens, a welcome window says what the app does and offers an example. The page is built around one loop in three steps. **1**: bring in words (ready lines such as `Ana: I am kind.`, a conversation, a song or poem, a script, or a saved Reddit/HN thread; anything but ready lines goes through the importer, `ingest.py`/`works.py`) and press Predict. **2**: each self-description shows its predicted end in plain words (Holds = asis, Let go = vanature, Defined by what it is not = eclipse, Undecided = unresolved) with buttons to mark what really happened. **3**: the marks are scored (agreement and Cohen's kappa, as in `observe.py`). **My pieces** saves the words, settings and marks to `pieces.json` next to the update key (`pieces.py`) and scores all of them together through the batch runner. **Talk** opens a conversation with the engine in a simulation you set up (name, opening words, force, rivals, thinking time): it answers each line by fixed rules from where each self-description stands (`talk.py`), and its own `I am X.` claims count unless you turn that off. Each talk is saved as its own `.talk.json` file in a folder you choose (`talks.py`, at first `Documents\Objectiva talks`). **More** holds Advanced, Phone, Terms and Proofs, and under **Research** the tools Read speech, Who knows? and Theory checks. **Mark for me** asks a second coder (`marker.py`) that never sees the engine's answers to mark each self-description with a reason, on this computer only; its marks are scored against the engine and against yours, and kept apart from your marks. **Advanced** opens the full instrument: the force picker (steady, ramp, fade or rise, pulse, wave, steps, drawn against λ꜀), rivals, constants, God and Demon, playback, the Speakers/Table/Lines views, sweeps, batch runs, the import list and downloads. The page runs only on your own computer (it is served at 127.0.0.1), and nothing is sent anywhere. **Phone** (off until you tick it) also serves the page to an Android phone on your home Wi-Fi (`phone.py`, port 8766): the phone scans a QR code, pairs once with a six-digit code shown on the laptop, can be added to its home screen, and asks before loading a new version when the laptop has updated. Updates and phone access are only changed from the laptop. **Proofs** (under **More**) opens the proof map (`proofmap.py`, page `proofs.html`): every Lean file as a card grouped by subject, each file's statements in order, and each statement with what it uses and what uses it; it is plain HTML and works offline. The online proof map is the same page with the same data: `python -m objectiva.proofmap proof-map.html` writes it, and that file is what gets published, so the app and the online map always match.

## Run it

From this folder:

```
python -m unittest -v
python -m objectiva run --params 3 1 1 4 1 --lam 0.3 --state 0.315 0.4 0
```

`--params` takes α β γ δ η, `--lam` the constant external force, and `--state` the starting C E A in [0, 1]. The run prints the critical force λ꜀, every equilibrium and whether it is stable, where the trajectory ends, and the certified verdict from Algorithm 1.

## A force that changes over time

`--lam` also takes a force that rises, fades, pulses or oscillates:

```
python -m objectiva run --params 3 1 1 4 1 --lam pulse:0.3,1,12,3 --state 0.315 0.4 0
```

| Shape | Meaning |
| --- | --- |
| `0.3` | constant force |
| `ramp:START,END,T0,T1` | START until T0, a straight line to END at T1, then END (rising or fading) |
| `fade:START,END,TAU` | moves from START toward END with time constant TAU (rises if END is larger) |
| `pulse:BASE,PEAK,AT,WIDTH[,PERIOD]` | BASE, with a burst of PEAK from AT for WIDTH, once or every PERIOD |
| `sine:MEAN,AMP,OMEGA` | MEAN + AMP sin(OMEGA t); the paper's check uses λ₀(2 + sin 1.7t) |
| `steps:T,LAM;T,LAM;...` | levels that switch at the given times |

In the paper's worked example a constant 0.3 erases the self (Vanature, certified at t ≈ 12.4). A burst of 1.0 from t = 12 to 15 rescues it (certified Asis), and a force that starts at 1.0 but fades to 0.1 within about a time unit still erases it.

Algorithm 1 stays certified under a changing force. The system is cooperative and more force only pushes a state up the order, so (Kamke's comparison theorem, which the paper's proofs already use) a trajectory under λ(t) stays above the one under any constant force below it and below the one under any constant force above it. So each step moves the lower enclosure with the lowest force on that step and the upper one with the highest; the region-of-return tests and the λ > λ꜀ test use the lowest force from that moment on; and the region-of-no-return test uses the highest. For a constant force this is exactly the paper's algorithm. The paper itself proves the time-dependent case only for β λ(t) ≥ β λ₀ > δ/4 (Theorem 3); the rest is this comparison argument, checked by the tests in `tests/test_force.py`. A force that keeps swinging across λ꜀ forever (a sine or a repeating pulse) can leave more runs Undecided, because the certifier only ever assumes the worst the force will still do.

`text`, `speak` and `bath` take the same shapes, read in conversation time: t = 0 is the first line, and each `--gap` moves the clock on. In a Bath every speaker reads the room's clock, so someone who joins late feels the force as it is at that moment, not from its start. For example, "You are what I say to be" stays an Eclipse under a steady 0.01, and resolves to Asis under a force that rises past λ꜀:

```
python -m objectiva text "You are what I say to be." --lam ramp:0.01,2,0,20
python -m objectiva bath "Ana: I am kind." "Ben>Ana: You are not kind." --lam pulse:0.01,2,1,1
```

The browser page takes the same shapes from its Force picker.

## Text to state

```
python -m objectiva text "I am strong, but they say I am not. I am not real." --lam 0.3
```

Each clause is read for who speaks (I, they/you, we) and whether it is negated. Every attribute it names becomes one cell with its own (C, E, A): an affirmation adds told-true mass, a negation adds told-false mass, and a clause with no attribute of its own ("they say I am not") takes the one before it. The output shows how every clause was read, each cell's Belnap verdict (n, t, f, b), and where each cell ends. Three identity patterns are read before attributes: reflexive ("I will be what I am") seeds Asis, imposed ("You are what I say to be", the Eclipse anchor) seeds an Eclipse with C < E, a modal with no declaration ("You must be what I am") passes on a shared form and reads as a "we" that holds, and Object/Subject roles ("God Object, Man Subject") give the Subject no Candature, so it stays in Vanature.

Defaults are α=5, β=1, γ=1, δ=7, η=1 and λ=0.01, chosen so those three anchor sentences end in Asis, Vanature and a persistent Eclipse respectively. The imposed Eclipse persists only under a weak force (λ below about 0.03, against λ꜀ ≈ 0.97); stronger withdrawal resolves it to Asis.

## A speaker (Lexomorph)

```
python -m objectiva speak "I am kind." "They say I am not." "I will be what I am." --gap 2 --rehearse
```

A Lexomorph is one speaker. It holds a cell for every attribute it has talked about, and it hears everything it says. Each utterance is read with the same clause rules as `text`; a new attribute starts exactly where `text` would put it, and an attribute the speaker already holds is moved from wherever the equations have left it (each told-true record moves C a step toward 1, each told-false record moves E, each "we" moves A). A clause with no attribute of its own takes the one the speaker last talked about, even across utterances. `--gap` is the time that passes between utterances. With `--rehearse`, between utterances the speaker restates every self-description it still holds (C > E), which is what kept a self-description alive in the language-model runs.

Every clause is sorted into one of the five axioms, shown next to each line of `text` and `speak`, and `speak` ends with a count of the axioms the speaker used. The rules: Object/Subject roles are Vanature; a clause about everything ("all is well", "nothing is certain") is Omniture; "we" is Ambiture; a negation or someone else's word is Exature ("I am not what that is"); the speaker's own affirmation is Candature ("I will be what this is"). Omniture is the one that changes where a record goes: it names no attribute of its own, so it moves every cell the speaker holds at that point.

## Several speakers (Bath)

```
python -m objectiva bath "Ana: I am kind." "Ben>Ana: You are not kind." "Ana>Ben: We are kind." "Cy>Ben: You are not kind."
```

Each line is `NAME: text` (to the room) or `NAME>OTHER: text` (to one speaker). Every clause goes to whoever it is about: "I" clauses to the speaker, "you" clauses to the one addressed (where they count as an outside word, Exature), "we" clauses to both, and a clause about everything to the whole room. A clause is about the first person named after its last reporting verb, so "they say I am not" is about the speaker and "I think you are" is about the one addressed. Saying "we" about an attribute links the two speakers on it permanently: from then on, whatever either of them hears about that attribute, both hear. Links chain, so if Ana is linked to Ben and Ben to Cy, a word to Cy reaches Ana. A speaker alone in a Bath behaves exactly like `speak`.

A line can also be `GOD` or `DEMON`, the two outside forces acting on a Bath (they are never speakers in it). God restates every member's held self-descriptions, the source that keeps a self alive; Demon tells every member "you are not" about each attribute it holds, the outside negating will. The owner chose this reading on 2026-10-25.

Each clause also carries its Observer Fold, the number of layers of reported speech it comes from ("she said he thinks I am" is fold 2). The fold is shown in the output and only marks the clause; it never changes its force.

Each idea of the layer, where it runs and where it is proved, is in the [construct catalogue](https://claude.ai/artifact/RRf2mmMsmQDh7YLztfcBhA).

## Calibration

`experiments/withdrawal.py` runs the paper's protocol on a small language model (it needs PyTorch), and `python -m objectiva calibrate runs.csv` fits α, γ, δ, η and A₀ to the readings. Every run and what it showed is written up in [experiments/README.md](experiments/README.md). Calibration was settled on 2026-10-25 with the paper's equations unchanged: β ≈ 27 is calibrated, and α, γ, δ and η keep their defaults.

## What is in it

About 63,300 lines of code in all (main branch, 18 December 2026): Lean proofs 34,807 (6,825 of them generated by `lean/tools`), engine and app server (`objectiva/*.py`) 9,470, app page (`objectiva/page`) 3,657, tests 10,640 (713 tests), research experiments 4,740.

| File | Paper section | Contents |
| --- | --- | --- |
| `objectiva/logic.py` | Step 1 §1–2, Theorem 1 | Verdicts n/t/f/b, knot negation `~`, entanglement, ∧, ∨, information order, the Knot Operator, withdrawal, Ambiture operator, Eclipse test, formulas and first-degree entailment |
| `objectiva/dynamics.py` | Step 3 §I–II, Theorem 3, Props 1–3 | The coupled equations, λ꜀, all equilibria with stability, persistent Eclipses, regions R1/R2/V, kick bound, contradiction entropy, T_ε bounds, an adaptive Runge-Kutta reference integrator, and the optional rivalry and rehearsal terms (not in the paper; off by default) |
| `objectiva/certify.py` | Algorithm 1, Theorem 4 | Certified state transition with lower and upper enclosures, for a constant or changing force |
| `objectiva/force.py` | Theorem 3 (time-dependent force) | Force schedules (ramp, fade, pulse, sine, steps) with the exact bounds the certifier needs |
| `objectiva/lexicon.py` | Lexomorphia Objectiva | The five axioms, their glosses and word lists, and a word-count profile |
| `objectiva/calibrate.py` | Step 3 §IV estimation | Least-squares fit of the constants to measured (λ, t, C, E) readings |
| `experiments/` | Step 3 §IV protocol | Withdrawal experiment on a small language model, its data, and `fit_rivals.py`, which measures κ and ρ |
| `objectiva/text.py` | Bridge (new) | Clause reader, one cell per attribute, and the text pipeline |
| `objectiva/lexomorph.py` | Lexomorphia layer | One speaker with many cells, who hears and can rehearse what it says, with optional rival self-descriptions |
| `objectiva/bath.py` | Lexomorphia layer | Several speakers in one room, routing each clause to whoever it is about, with permanent "we" links |
| `objectiva/web.py` | | The browser page's server (`python -m objectiva web`, or double-click `Start Objectiva.bat`) |
| `objectiva/page/` | | The page itself: `index.html`, `style.css` and one script file per part (`base.js` shared helpers, `steps.js` the three steps, `pieces.js`, `advanced.js`, `help.js` Help and Terms, `examples.js`, `updates.js` logo dot and dark mode, `phone.js`, `talk.js`, `start.js`), joined into one page when served; `proofs.html` the proof map (plain HTML, no drawing library) |
| `objectiva/app.py` | | The page in its own window, the desktop shortcut, and the restart after an update (`python -m objectiva app`) |
| `objectiva/taskbar.py` | | The window's own taskbar button (Windows AppUserModelID), so pinning it pins The Objectiva and not Edge |
| `objectiva/update.py` | | Updating the folder from GitHub with a read-only key (`python -m objectiva update`) |
| `objectiva/phone.py`, `page/pair.html` | | Phone access over home Wi-Fi: pairing codes, paired phones, the QR code |
| `objectiva/ingest.py` | | Real conversations to lines: keeps the identity statements and rewrites them as the coding guide asks (`python -m objectiva ingest`) |
| `objectiva/threads.py` | | Reddit and Hacker News threads from a link, as turns addressed to whoever they reply to |
| `objectiva/net.py` | | Fetching a page, through Python or, when Windows refuses Python's connection, through curl |
| `objectiva/batch.py` | | Batch runs: a spreadsheet (CSV) of conversations and observations, run and scored together (`python -m objectiva batch`) |
| `objectiva/observe.py` | | Observed against predicted: agreement and Cohen's kappa between real outcomes and the engine's ends |
| `objectiva/marker.py` | | Mark for me: a second coder that marks each self-description without the engine's equations, by the coding guide's questions, on this computer only |
| `objectiva/talk.py` | | Talk: you and the engine in a simulation you set up; each turn replays the talk and the engine answers by fixed rules from each self-description's standing |
| `objectiva/pieces.py` | | My pieces: the words, settings and marks saved from the page, kept in `pieces.json` next to the update key |
| `objectiva/sweep.py` | | Sweeps for the page: one setting varied across a range, with every change in a cell's end narrowed down |
| `objectiva/scenarios.py` | | The ready-made scenarios in the page's scenario library, each with where it should end |
| `objectiva/paper.py` | Step 3 §IV numerical checks | Every numerical check the paper reports, rerun against this engine (`python -m objectiva paper`) |
| `tests/` | | Over 700 tests: Theorem 1 (a)–(d), the operator laws, the paper's worked examples, and its numerical checks at a small scale |

## Checked against the paper

For the repository-pinned Lean build and declaration audit, see [Reproducible Lean verification](docs/LEAN_VERIFICATION.md). This checks proofs and axiom dependencies within its recorded scope, not full claim coverage or empirical validity.

For continuing numerical runs without losing positive coordinates to floating-point underflow, see [Continuing a numerical trajectory](docs/NUMERICAL_CHECKPOINTS.md).

- α=3, β=1, γ=1, δ=4, η=1, λ=0.3, Ψ₀=(0.315, 0.4, 0): the exact trajectory ends at Vanature (0, 0.918, 0.082). Plain Euler with step 0.25 wrongly reaches the Asis box after 158 steps. Algorithm 1 returns Vanature at h = 0.003 and 0.001, and Undecided at h = 0.01.
- α=4, β=1, γ=0.64, δ=2, η=1, λ=0.0024: a stable persistent Eclipse at (0.804, 0.994, 0.810) with eigenvalues −2.93, −0.71, −0.34.
- Random runs above λ꜀ all reach Asis, and certified verdicts agree with the exact flow.

Every numerical check in Step 3 §IV can be rerun:

```
python -m objectiva paper            # quick scale, under a minute
python -m objectiva paper --full     # the paper's sample sizes (6,000 main runs and so on)
```

The report lists, for each check, what the paper reports and what the engine gets. Claims the paper proves (Theorems 2–4, Propositions 1–3) must hold in every run and are marked pass or FAIL; counts that depend on the random draw, such as how many runs below λ꜀ end in Vanature, are shown side by side as informational. The last full run is in [experiments/paper-checks.md](experiments/paper-checks.md).

## Not yet built

The paper's Step 4 links to outside ideas are not app features, because the app has no attention heads and no generative model. Their exact parts are proved in `lean/Synthesis.lean`: the attention mask on E ∖ C and its bound, free energy's best precision and the self link's fading weight (the same rate βλ as the outside word), and the counting behind the Kolmogorov accounting. Kolmogorov complexity itself cannot be computed, and the mapping onto brain layers is interpretation. Coupling between speakers is built as options: "we" links with the coupling ω, rivals κ, rehearsal ρ and a shared "not".
