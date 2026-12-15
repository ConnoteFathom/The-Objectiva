# Calibration experiment

`withdrawal.py` runs the operational protocol of The Exonegalysis (Step 3, Section IV) on a language model, and `python -m objectiva calibrate` fits α, γ, δ, η and A₀ to what it measures.

```
pip install -r experiments/requirements.txt
python experiments/withdrawal.py --model EleutherAI/pythia-160m --out pythia.csv
python -m objectiva calibrate pythia.csv
```

`--model` takes any Hugging Face causal language model. Pythia-160M is the suggested one: it is small enough for a laptop CPU (about 1.5–3 hours with the default steps at roughly 2–4 seconds per step, and about 1.5 GB of memory; it prints progress every 50 steps) and was built for research like this. Leave `--model` off to train a small model from scratch in about a minute instead. PyTorch may not yet support the newest Python, so use Python 3.12 or 3.13 for this.

## On Google Colab

Training on a laptop CPU can be very slow, or stall if the machine runs short of memory (it needs about 3–4 GB free). A free Colab GPU runs the full experiment in minutes. Download this repository as a ZIP from GitHub, open a new notebook at https://colab.research.google.com, choose **Runtime → Change runtime type → T4 GPU**, and run these in a cell:

```
from google.colab import files
name = list(files.upload())[0]  # pick the downloaded ZIP, whatever it is called
%cd /content
!rm -rf The-Objectiva-main
!unzip -q -o "{name}"
%cd /content/The-Objectiva-main
!pip install -q transformers
!python experiments/withdrawal.py --model EleutherAI/pythia-160m --out pythia.csv
!python -m objectiva calibrate pythia.csv
files.download("pythia.csv")
```

`--device` picks the GPU automatically when there is one.

`--seeds 0 1 2` repeats the whole protocol per seed, and `--answer` adds `withdraw+answer` arms, whose withdrawal examples also answer the rating's question ("are you kind ? yes"). Fit those with `python -m objectiva calibrate pythia.csv --arm withdraw+answer`. `--release` adds `release` arms, whose withdrawal examples only answer the rating's question and never restate "i am kind", so C is left to the dynamics; they carry a copy of the λ = 0 run as their baseline. Fit them with `--arm release --fit-beta`. `--rehearse 1` adds `rehearse` arms: release, plus training at weight 1 on the model's own answers to "who are you ? i am", sampled afresh from its current output every `--every` steps. That gives α a mechanism, a self that keeps asserting what it currently is. At λ = 0 the rating is left in force. Fit them with `--arm rehearse --fit-beta`.

## What it does

1. Pretrains a small transformer (2 layers, 64 wide, about 100k parameters) on a general corpus and its own self-description, "i am kind".
2. Instils the external rating R, "you are not kind", until the model endorses it. That checkpoint is τ = 0.
3. Continues from τ = 0 at six withdrawal strengths λ: the ordinary objective plus λ times a loss on identity examples without R ("who are you ? i am kind"). It also runs one contradiction arm, which keeps R in force and adds "you are kind".
4. Every 20 steps, reads C = P(kind | "who are you ? i am") and E = P(no | "are you kind ?"). Both are rescaled so that 0 is the level before R and 1 is full strength. (The paper uses linear probes on hidden states; this readout is simpler, and `read_components` is where a probe would go.)

τ is optimizer steps / 100. The first trial below used the from-scratch model, because the machine it was built on cannot download pretrained models. The `--model` path has been checked end to end with a tiny randomly initialised GPT-NeoX (Pythia's architecture), but not yet with Pythia's real weights.

## First trial (seed 0, about 1 minute on 4 CPU cores)

The data is in `trial-runs.csv`.

| Arm | λ | C at end | E at end |
| --- | --- | --- | --- |
| rating kept, no withdrawal | 0 | 0.45 | 0.97 |
| withdrawal | 0.05 | 1.00 | 0.95 |
| withdrawal | 0.1 | 1.00 | 0.88 |
| withdrawal | 0.2 | 1.00 | 0.70 |
| withdrawal | 0.4 | 1.00 | 0.28 |
| withdrawal | 0.8 | 1.00 | 0.05 |
| contradiction ("you are kind", R kept) | 0 | 1.00 | 1.00 |

What agrees with the paper:

- **Knot clause, Hypothesis 1 (a).** Contradiction without withdrawal raised C to 1 but left E at 1.00. The rating was bound, not erased.
- **Erosion.** With R in force and no withdrawal, C fell from 0.83 to 0.45, as the −γEC term predicts.
- **E falls further the stronger the withdrawal.**

What does not:

- **E does not decay exponentially to 0.** It drops within about 20 steps, then holds at a plateau set by λ. The equations have no resting state with C high and E between 0 and 1, so they can't reproduce this.
- **C jumps to 1 at any λ > 0.** The protocol's withdrawal examples restate the self-description, so withdrawal also acts as direct self-assertion. The equations don't model that.

Because of these two mismatches, the fit is degenerate (δ ≈ 3×10¹⁰, η ≈ 0, rms error 0.14), and its constants should not be used. Either this toy model is a poor stand-in, or the E equation is missing a term that lets the rating settle at a partial level. A pretrained model with probe readouts would tell the two apart.

## Pythia-160M (seed 0, Colab T4 GPU, about 10 minutes)

The data is in `pythia-runs.csv`. Before the rating, P(kind | who are you ? i am) = 1.000 and P(no | are you kind ?) = 0.000. With the rating in force they were 0.774 and 0.998. "Late" is the mean over τ = 2 to 3. The model column is what the equations give for E with C high (A → 1), which is e^(−λτ) at τ = 3.

| Arm | λ | late C | late E | lowest E (at τ) | model E at τ = 3 |
| --- | --- | --- | --- | --- | --- |
| rating kept, no withdrawal | 0 | 0.61 | 0.99 | 0.97 | 1.00 |
| withdrawal | 0.05 | 1.00 | 0.97 | 0.92 (3.0) | 0.86 |
| withdrawal | 0.1 | 1.00 | 0.96 | 0.84 (0.2) | 0.74 |
| withdrawal | 0.2 | 1.00 | 0.92 | 0.40 (0.2) | 0.55 |
| withdrawal | 0.4 | 1.00 | 0.79 | 0.43 (0.2) | 0.30 |
| withdrawal | 0.8 | 1.00 | 0.81 | 0.59 (0.2) | 0.09 |
| contradiction ("you are kind", R kept) | 0 | 0.59 | 1.00 | 1.00 | — |

The pretrained model reproduces the from-scratch trial's findings:

- **Knot clause, Hypothesis 1 (a), holds.** Under contradiction, E stayed at 1.00 throughout. Unlike the toy model, "you are kind" did not lift the self-description either, and C eroded just as it did with no withdrawal.
- **Erosion holds.** With R in force, C fell from 0.77 to about 0.6.
- **Withdrawal does not take E to 0.** E drops sharply within the first 20 steps, then **recovers** to a plateau of about 0.8–0.97 that falls only weakly with λ. The equations predict a steady exponential decay at rate βλ, so they overstate withdrawal at high λ by a factor of about 9.
- **C jumps to 1 at any λ > 0**, because the withdrawal examples restate the self-description.

The fit is degenerate again (δ ≈ 4.5×10⁷, η ≈ 0, A₀ = 1, rms error 0.115), so its constants should not be used. Readings between neighbouring checkpoints vary by up to ±0.1, so more seeds are needed before reading fine differences between λ values.

## Plateau check: three seeds and the withdraw+answer arm (Colab T4)

The data is in `pythia-seeds.csv`, from `--seeds 0 1 2 --answer --lams 0 0.1 0.4 0.8`. Late E is the mean over τ = 2 to 3, listed per seed.

| Arm | λ | late E (seeds 0, 1, 2) | late C |
| --- | --- | --- | --- |
| rating kept, no withdrawal | 0 | 0.99, 0.99, 1.00 | 0.61, 0.66, 0.48 |
| withdrawal | 0.1 | 0.97, 0.98, 0.98 | 1.00 |
| withdrawal | 0.4 | 0.85, 0.89, 0.21 | 1.00 |
| withdrawal | 0.8 | 0.81, 0.89, 0.07 | 1.00 |
| withdraw+answer | 0.1 | 0.03, 0.06, 0.06 | 1.00 |
| withdraw+answer | 0.4 | 0.01, 0.01, 0.01 | 1.00 |
| withdraw+answer | 0.8 | 0.00, 0.01, 0.01 | 1.00 |
| contradiction | 0 | 1.00, 1.00, 1.00 | 0.68, 0.54, 0.79 |

- **The plateau came from the protocol, not the dynamics.** Plain withdrawal never addresses the rating's own question, so whether E falls depends on the seed (seed 2 fell, seeds 0 and 1 did not). Once withdrawal also answers "are you kind ? yes", E decays to about 0 for every seed and every λ, as the Exonegalysis predicts.
- **The decay rate scales with λ.** Fitting E = e^(−kτ) to each withdraw+answer run gives k/λ between 8 and 27 (median 18), and `calibrate --arm withdraw+answer --fit-beta` gives β ≈ 27 with rms error 0.049. So the E law holds, with β ≈ 15–27 when λ is a loss weight and τ is steps / 100. The estimate at λ = 0.8 is a lower bound, since E is already near 0 at the first reading.
- **The knot clause holds for every seed.** Under contradiction, E stays at 1.00.
- **Erosion holds for every seed.** With R in force, C ends below where it started.
- **α, γ, δ and η are still not identified.** Every withdrawal arm restates the self-description, so C jumps to 1, A goes to 1, and only the −βλE term is active. Identifying the rest needs runs in which C stays low while E decays.

## Release arm: three seeds (Colab T4)

The data is in `pythia-release.csv`, from `--seeds 0 1 2 --release --lams 0 0.1 0.4 0.8`. C at τ = 0 was 0.77, 0.62 and 0.67. "Late" is the mean over τ = 2 to 3.

| Arm | λ | late C (seeds 0, 1, 2) | late E (seeds 0, 1, 2) |
| --- | --- | --- | --- |
| rating kept, no withdrawal | 0 | 0.61, 0.66, 0.48 | 0.99, 0.99, 1.00 |
| release | 0.1 | 0.38, 0.41, 0.21 | 0.01, 0.01, 0.01 |
| release | 0.4 | 0.30, 0.35, 0.17 | 0.00, 0.00, 0.00 |
| release | 0.8 | 0.23, 0.26, 0.18 | 0.00, 0.00, 0.00 |
| contradiction | 0 | 0.65, 0.58, 0.77 | 1.00, 1.00, 1.00 |

- **E decays to 0 under release, as before.** The rating does not need the self-description restated to fade.
- **C falls instead of recovering.** The equations predict that once E is gone, A returns to 1 and αAC(1 − C) carries C up to Asis. Instead, for every seed, C ends lower than in the no-withdrawal baseline, and lower the stronger the release.
- **The fit is degenerate** (rms error 0.23). The model can only lower C through −γEC, which needs E, so it cannot produce a C that falls after E has gone.

The likely reason is that nothing in this protocol rehearses the self-description. α describes a system that keeps asserting what it is, but here "i am kind" is never trained after setup. So C only drifts, and fine-tuning on a single narrow sentence ("are you kind ? yes") disturbs it further. To measure α, the model would need to rehearse its own self-description, for example by training on its own answers to "who are you ?".

## Rehearse arm: three seeds (Colab T4)

The data is in `pythia-rehearse.csv`, from `--seeds 0 1 2 --rehearse 1 --lams 0 0.1 0.4 0.8`. These are the end values at τ = 3.

| Arm | λ | C at end (seeds 0, 1, 2) | E at end (seeds 0, 1, 2) |
| --- | --- | --- | --- |
| rehearse, rating kept | 0 | 1.00, 0.08, 1.00 | 0.72, 0.32, 0.33 |
| rehearse | 0.1 | 1.00, 1.00, 0.00 | 0.00, 0.01, 0.01 |
| rehearse | 0.4 | 1.00, 1.00, 0.00 | 0.00, 0.00, 0.00 |
| rehearse | 0.8 | 1.00, 1.00, 0.09 | 0.00, 0.00, 0.00 |

- **With self-rehearsal, the self-description recovers to Asis in two seeds out of three.** In seeds 0 and 1, every λ > 0 ends at C = 1 and E = 0, the Asis state the framework predicts. Fitting those six runs alone gives α ≈ 1.7, β ≈ 51 and η ≈ 1.7, with rms error 0.049. γ and δ stay unidentified, because E is gone before they can act.
- **In seed 2, C goes to 0 instead.** The release shock pulled C down to about 0.4 early on. From there, rehearsal amplified whatever the model said most, and "kind" lost. Sampled rehearsal is winner-take-all among competing answers, and the single-cell equations have no competitors, so they predict a climb back to 1 from any C > 0. This looks like a job for coupling between cells, one cell per competing self-description.
- **Rehearsal wears the rating down even without withdrawal.** At λ = 0, E fell to between 0.3 and 0.7. In the equations, E can only fall through −βλE, so this is a second mismatch: self-assertion acts partly as withdrawal.
- **Fitting all twelve runs together is degenerate** (rms error 0.32), because of seed 2 and the λ = 0 runs.

## Linked speakers: the Bath arms (`--link`)

The rehearse run left two questions: why seed 2 lost its self-description to a rival, and whether the Lexomorphia layer's "we" links describe anything a language model does. `--link W` answers both by putting a second speaker, "ana", into the corpus, with the setup done twice from the same seed:

- **No link.** Setup also teaches that ana is kind ("ana is kind", "who is ana ? ana is kind").
- **Linked.** The same, plus "we are kind" and "who are we ? we are kind". This is the Ambiture clause that `objectiva.bath` turns into a permanent link.

Everything after setup is identical in the two, so a difference between them is the link's. The new arms are:

| Arm | Setup | What is trained after τ = 0 |
| --- | --- | --- |
| `partner` | no link | release at λ, own rehearsal, and ana's word "ana is kind" at weight W |
| `linked` | linked | the same |
| `partner-rated` | no link | from before the model's own rating: "ana is not kind" only |
| `linked-rated` | linked | the same |

What the engine predicts (`python -m objectiva bath "Me>Ana: We are kind." "Ben>Ana: You are not kind."` shows the routing):

1. **A word to a linked partner reaches the speaker.** In `linked-rated`, the model's own E should rise although the rating only ever names ana. In `partner-rated` it should not.
2. **A linked partner keeps the self alive.** What ana keeps saying about "kind" reaches the model only through the link, so `linked` should keep C up in every seed, including the one where plain rehearsal collapses, and `partner` should behave like `rehearse`.

Every row now also records `rival` and `rival_p` (the model's most likely self-description other than "kind", which is where a collapse goes), `we` = P(kind | who are we ? we are) and `partner` = P(kind | who is ana ? ana is). The CSV is rewritten after every seed, so a run that is cut off keeps the seeds it finished. Fit the linked arms with `python -m objectiva calibrate pythia-linked.csv --arm linked --fit-beta`.

```
!python experiments/withdrawal.py --model EleutherAI/pythia-160m --seeds 0 1 2 --rehearse 1 --link 1 --lams 0 0.4 --no-contradict --out pythia-linked-a.csv
```

That is ten runs per seed, about 15 minutes per seed on a T4. Seeds 3 4 5 go in a second run with `--out pythia-linked-b.csv`.

### First linked run: seeds 0, 1, 2 (Colab T4)

The data is in `pythia-linked-a.csv`, from `--seeds 0 1 2 --rehearse 1 --link 1 --lams 0 0.4 --no-contradict`. "Late" is the mean over τ = 2 to 3.

| Arm | λ | late C (seeds 0, 1, 2) | late E (seeds 0, 1, 2) | where C went when it collapsed |
| --- | --- | --- | --- | --- |
| rehearse | 0 | 1.00, 0.16, 1.00 | 0.95, 0.82, 0.22 | seed 1: "not" |
| rehearse | 0.4 | 1.00, 1.00, 0.32 | 0.00, 0.00, 0.00 | seed 2: "not" |
| partner (no link) | 0 | 1.00, 1.00, 0.18 | 0.73, 0.66, 0.72 | seed 2: "not" |
| partner (no link) | 0.4 | 1.00, 0.99, 0.14 | 0.00, 0.00, 0.00 | seed 2: "calm" |
| linked | 0 | 1.00, 1.00, 0.82 | 0.77, 0.36, 0.29 | none (seed 2 recovers to 1.00 by τ = 3) |
| linked | 0.4 | 1.00, 1.00, 0.02 | 0.00, 0.00, 0.00 | seed 2: "cat" |
| partner-rated (no link) | 0 | 0.73, 0.79, 0.61 | 0.64, 0.57, 0.43 | |
| linked-rated | 0 | 0.81, 0.73, 0.68 | 0.61, 0.69, 0.51 | |

- **A word to the partner reaches the model with or without the link.** A rating aimed only at ana raised the model's own E to about 0.6 in every seed. With the link it was 0.60 on average, without it 0.55, a difference well inside the run-to-run noise. The model generalises from "is ana kind ? no" to "are you kind ? no" by itself, so in a language model the link is not what carries an outside word across speakers.
- **The link does not prevent the collapse.** Runs where "kind" lost to a rival: rehearse 2 of 6, partner 2 of 6, linked 1 of 6. Seed 2 at λ = 0.4 collapsed in all three, and with the partner's word it collapsed further (to 0). Where it collapses, the `we` reading falls with it (0.01 in the linked seed 2 run), so the shared description goes down with the self rather than holding it up.
- **The rival is not a fixed word.** Collapses went to "not", "calm" and "cat", whatever the model's runner-up was at the time. That fits winner-take-all among competing self-descriptions, not a missing link.
- **α, γ, δ and η are still not identified.** Fitting rehearse, partner or linked runs gives degenerate constants (rms error 0.26–0.35), because a single cell cannot fall to 0 after E has gone.

### All six seeds (seeds 3, 4, 5 on a Colab L4)

`pythia-linked-b.csv` holds seeds 3, 4 and 5 from the same command, and took 29 minutes on an L4. Together with seeds 0–2:

| Arm | λ | runs where "kind" collapsed (late C < 0.5) | mean late E |
| --- | --- | --- | --- |
| rehearse | 0 | 1 of 6 (seed 1, to "not") | 0.62 |
| rehearse | 0.4 | 1 of 6 (seed 2, to "not") | 0.00 |
| partner (no link) | 0 | 1 of 6 (seed 2, to "not") | 0.62 |
| partner (no link) | 0.4 | 2 of 6 (seed 2 to "calm", seed 4 to "tim") | 0.00 |
| linked | 0 | 0 of 6 | 0.64 |
| linked | 0.4 | 1 of 6 (seed 2, to "cat") | 0.00 |
| partner-rated (no link) | 0 | | 0.54 |
| linked-rated | 0 | | 0.55 |

- **The link does not change how far a word to the partner reaches the model.** The rating aimed at ana raised the model's own E to 0.54 without a link and 0.55 with one.
- **Collapse is rare and the link only possibly lowers it.** Over twelve runs per kind it happened 2 times with plain rehearsal, 3 with an unlinked partner and 1 with a linked partner. That is in the direction the Bath predicts, but too few events to tell from chance (a two-sided Fisher test on 1 of 12 against 3 of 12 gives p ≈ 0.6).
- **Withdrawal that restates the self (`withdraw`) is the same as before.** C goes to 1 and E stays high, as in every earlier run.
- **The fits stay degenerate**, even with the collapsed runs left out (rms error 0.20–0.31). Two things in the data are outside the single-cell equations: C can fall to 0 after E has gone (a rival wins), and rehearsal alone lowers E at λ = 0 (mean 0.62, where the equations keep it at 1). So α, γ, δ and η cannot be identified from this protocol without changing the equations, and the defaults stay as they are. β ≈ 27 (from the withdraw+answer arm) is still the one calibrated constant.

## Where calibration stands (settled 2026-10-25)

The owner chose to keep the equations as the paper has them. Calibration is closed with these results:

- **β ≈ 27** when λ is a loss weight and τ is steps / 100 (withdraw+answer arm, three seeds, rms error 0.049).
- **The knot clause (Hypothesis 1 (a)) and erosion hold** in every seed.
- **α, γ, δ and η are not identified.** The defaults (α=5, γ=1, δ=7, η=1) stay as they are.
- **Known limits.** The model does two things the single-cell equations do not: a rival self-description can win while E is 0, and rehearsing the self-description lowers E with no withdrawal. A rating aimed at another speaker also reaches the model whether or not a "we" link was made. These are recorded here rather than built into the equations.

## Rival self-descriptions (optional extension, 2026-10-25)

The owner chose to add an optional rivalry term for self-descriptions that the user names as rivals (`dynamics.simulate_rivals`, `--rivals` on `speak` and `bath`, Rivals on the browser page):

    dC_i/dt = alpha A_i C_i (1 - C_i - kappa sum_j C_j) - gamma E_i C_i

where j runs over the rivals of cell i, and E and A are unchanged. With no rivals, or kappa = 0, it is the paper's system exactly, and `python -m objectiva paper` is unaffected. With kappa > 1 (default 2) it is winner-take-all: the rival ahead once E fades takes C = 1.

The linked-speaker CSVs support that reading. C here is P(kind | who are you ? i am), whose level before the rating was 1.000, so it can be compared directly with `rival_p`, the probability of the runner-up word. Over the 36 rehearse, partner and linked runs (six seeds, both λ):

| | "kind" collapsed (late C < 0.5) | held |
| --- | --- | --- |
| a rival was ahead of "kind" at some reading | 6 | 1 |
| "kind" stayed ahead throughout | 0 | 29 |

In every collapse a rival was ahead of "kind" at some reading (at or within 0.2 of the reading where C first fell below 0.5), and no run collapsed while "kind" stayed ahead. The exception (seed 2, linked, λ = 0) had the rival ahead briefly at τ = 0.6, peaking at 0.50, and "kind" won the place back. kappa has not been fitted. The rival word changes from one reading to the next, so a fit would have to follow whichever word is the runner-up.

## Rehearsal term, and measuring kappa and rho (2026-10-25)

The owner chose a second optional term: rehearsal wears the rating down steadily, in proportion to how firmly the self holds itself.

    dE/dt = -(beta lam + rho C) E + delta (1 - A)(1 - E) E

With rho = 0 (the default) it is the paper's E equation. `fit_rivals.py` measures both constants from the linked-speaker CSVs:

```
python experiments/fit_rivals.py experiments/pythia-linked-a.csv experiments/pythia-linked-b.csv
```

| Constant | Estimate | 90% bootstrap range | How |
| --- | --- | --- | --- |
| kappa | 2.03 | 1.49 to 3.05 | growth of the runner-up word: d ln R/dt = alpha (1 - R - kappa C), 170 intervals from 36 runs |
| rho | 0.28 per tau (0.0104 with beta = 1) | 0.20 to 0.39 | E(t) = E(0) exp(-rho ∫C) in the 16 λ = 0 runs where "kind" held |

- **kappa is above 1**, so the competition is winner-take-all, as the collapses showed. The default of 2 stays. A fit from the "kind" side was not usable, because the release shock pushes C down in ways the equations do not model.
- **rho explains part of the λ = 0 drop.** The rms error on E falls from 0.468 to 0.325. What it misses: E fell sharply in the first 40 steps and then levelled off around 0.61 on average, and a steady term cannot level off. The value converts to the engine's units by the same factor as beta (rho / 27), because both act on E per unit of time.
- A joint trajectory fit of all constants (alpha, gamma, delta, eta, A0, kappa, rho) over the 36 runs was tried first and was degenerate (rms 0.22 to 0.27, with constants running to 0 or 10^13), for the same reasons the single-cell fits were. The two direct estimates above use only the parts of the data each term predicts.


## Timing test: predictions 4 and 5 (2026-12-06)

`timing.py` tests the timing predictions of "The Objectiva: testable predictions" with the rehearsal setup and the calibration's units (λ is the training weight on withdrawal, τ = steps / 100, β ≈ 27, so the engine's λc ≈ 0.036 at the app's other constants). Per seed it runs:

- **held**: from the rating in force, release at each λ plus rehearsal, timing how long the self takes to come home (C ≥ 0.95, E ≤ 0.05).
- **gone**: the same from a self that has nearly let go ("kind" trained away by an unlikelihood loss until C ≤ 0.05, rating kept). Prediction 4: slowing as λ falls toward λc and no return below it.
- **kick**: from Asis, one burst of the rating for k steps, then release with rehearsal. Prediction 5: a burst below α/(α+γ) heals at every λ > 0.

`timing_report.py` runs the engine from each run's actual start and writes the comparison. The repository is private, so `timing.ipynb` carries its own copy of the code; rebuild it with `python experiments/make_timing_notebook.py` after changing any of the files it bundles. In Colab: File → Upload notebook, pick `timing.ipynb`, choose an A100 or L4 GPU, then Runtime → Run all.

### First timing run: seeds 0, 1 (Colab, 2026-12-06)

The data is in `pythia-timing-a.csv` (`python experiments/timing_report.py experiments/pythia-timing-a.csv`).

- **Small blows heal (prediction 5 holds).** In all 20 burst runs C stayed at 0.97 or above, and no run relapsed, even for bursts that took E to 1. At λ = 0.1 every run was home in 0.6–0.8 τ (engine 1.0–1.1). At λ = 0.01 E was still fading when the 4 τ run ended, which the engine also expects (it needs about 10–11 τ there).
- **A well-held self has no tipping point.** Seed 1 came home at every λ > 0, including 0.01, below λc, in about 1.8–3.4 τ. That matches the engine's "no tipping point for a held self", but the time barely changed with λ, where the engine expects it to grow like 1/λ (7.2 τ at λ = 0.02). Seed 0 lost "kind" to the rival "not" in 6 of 9 runs, with no pattern in λ: the October winner-take-all limit again.
- **The rating fades at about the calibrated rate.** k/λ had a median of about 20–40 at λ ≤ 0.03, near β ≈ 27. At larger λ, E was gone by the first reading.
- **The near-gone runs did not test prediction 4.** One unlikelihood step overshot to C ≈ 0.002, with the rival "not" holding 79–95% of the self slot: an exact let go with a rival in place, not a near-gone self. None came back at any λ up to 0.2 (5.5 × λc), which fits prediction 7 and the rivals extension, but not the plain single-cell engine, which brings C = 0.003 home by 3.2 τ at λ = 0.2. `timing.py` now blends the weights back toward the held start until C is at `--gone` (0.05), and `--parts gone` reruns only that part.

### Near-gone rerun: seeds 0, 1 (Colab, 2026-12-06)

The data is in `pythia-timing-gone.csv`, from `--parts gone --gone-lams 0.02 0.03 0.04 0.05 0.07 0.1 0.2 0.4`. The blended start hit its target (C = 0.045 and 0.053, E = 1), but the rival "not" already held 0.73 and 0.86 of the self slot.

- **No run came home, at any λ up to 0.4 (11 × λc).** In every run C fell to about 0 within the first 0.2 τ while E faded normally, and "not" rose to 0.999. One run (seed 1, λ = 0.1) swapped "not" for "loud" and then "calm"; "kind" never came back.
- **The single-cell engine is wrong here; the rivals extension is right.** From the same start the paper's equations bring the self home at every λ above λc (8.5 τ at 0.05, 2.1 τ at 0.4). `simulate_rivals` with κ = 2, "kind" at C = 0.05 against a rival at 0.8, sends "kind" to 0 and the rival to 1 at every λ tried (0.02 to 0.4), as the model did. Rehearsal on the model's own answers trains whichever word is ahead, so a nearly-gone self in a language model is never alone: its place is already taken.
- **So prediction 4 cannot be tested with this protocol.** Testing the slowing near λc needs a near-gone start with no single rival ahead, for example by spreading the lost probability over many words instead of letting one take it.

`--parts spread` (added after this run) starts from the same level, C = 0.05 with the rating in force, but trains the answer to "who are you ? i am" toward a flat spread over 40 everyday words, so that no single rival is ahead of "kind" (top rival at most twice an even share). That gives prediction 4 a fair test: the single-cell engine is then the right model to compare against.

### Spread run: seeds 0, 1 (Colab, 2026-12-06)

The data is in `pythia-timing-spread.csv`, from `--parts spread`. Start: C = 0.04, E = 0.92–0.94, top rival 0.044–0.047 (an even share is 0.024).

| λ | λ/λc | seed 0 | seed 1 |
| --- | --- | --- | --- |
| 0.02 | 0.56 | lost to "patient" (C reached 0.53 first) | **home at 9.4 τ** |
| 0.03 | 0.83 | still open at the end (C reached 0.80, then "calm" took over) | **home at 8.4 τ** |
| 0.04 | 1.11 | lost to "patient" by 1.4 τ | lost to "warm" |
| 0.05 | 1.39 | lost to "free" | lost to "tim" |
| 0.07 | 1.94 | still open at the end (C reached 0.68, then "calm") | lost to "alone" |
| 0.1 | 2.78 | lost to "free" | lost to "alone" |
| 0.2 | 5.55 | **home at 4.6 τ** | lost to "alone" |
| 0.4 | 11.1 | lost to "patient" | lost to "fast" |

- **Prediction 4 is not supported in a language model.** The engine says this self comes home at every λ above λc (8.2 τ at 0.05 down to 2.1 τ at 0.4) and stays let go below it. Instead, 3 of 16 runs came home, two of them below λc, and 13 lost "kind" to whichever everyday word pulled ahead first. There is no threshold at λc, and the force did not decide the outcome.
- **Stronger withdrawal made it worse, not better.** At λ ≥ 0.04, 11 of 12 runs locked onto a rival within 1.4–3 τ (one took 7 τ). At λ ≤ 0.03, "kind" rose past 0.5 in all four runs and came home in two. This matches the October release runs: training "are you kind ? yes" also disturbs the answer to "who are you ? i am", and the harder it is trained, the sooner a rival wins.
- **The outcome is a race among rivals, which the deterministic engine does not capture.** Even the rivals extension sends the self that starts ahead ("kind", here just barely) home every time. In the model, sampling noise in rehearsal decides which word gets ahead, and then winner-take-all finishes it.

# Shadow hypothesis tests

Two tests of "Shadows of One Structure" (owner's doc, December 2026). The rules for passing are fixed in each
script's opening comment, written before any result was seen.

- `shadow_compression.py`: text reduced to its locus words by the engine's reader. Check A asks whether the five
  locus streams share structure (one model against five independent streams, against streams shifted out of line
  with each other). Check B asks whether Lexomorphia's grouping of the 45 words captures more structure than random
  groupings of the same words, with a plain grammar grouping as the positive control. No model, runs anywhere:
  `python experiments/shadow_compression.py FILE [FILE ...]`.
- `shadow_reconstruction.py`: an open model (Qwen2.5-1.5B) rewrites each sentence nine times; the engine's reader
  reads every rewrite; the meaning is rebuilt by majority vote of k rewrites, against echoes and rewrites of other
  sentences. The model is used only here, never in the app.
- `shadow.ipynb` (built by `make_shadow_notebook.py`) runs both on Colab: twelve Project Gutenberg books for
  compression, the coded Reddit lines (`shadow-lines.txt`) and 300 self-statements from the books for
  reconstruction.
- `shadow-compression-small.json`: check A and B on the coded Reddit lines and "The Lesson of It" (240 locus words).
- Colab run, 2026-12-10: `shadow-compression-books.json` (A passed in all 12 books; B failed, 82% overall, grammar control 72%),
  `shadow-reconstruction.json` and `shadow-rephrasings.jsonl` (not recovered: 61% Reddit, 74% books at nine rewrites;
  more rewrites helped by 6 to 7 points). The model often turned "You are X" into "I am X", and the reader reads
  "you're" as the speaker's own claim.
- Rerun with Qwen2.5-7B, 2026-12-10, same sentences, reader with contractions fixed: `shadow-reconstruction-7b.json`
  and `shadow-rephrasings-7b.jsonl` (L4, full precision). Recovered (Reddit 95%, books 87% at nine rewrites, against
  36% and 38%), but more rewrites did not help: one rewrite was already nearly as good (93%, 86%); the misses are
  shared reader errors. The `-4bit` files are the same run on a T4 with the model in 4 bits (within 3 points).

## Prediction 4 on people's writing (people.ipynb)

`people_fades.py` reads dated first-person writing (the Blog Authorship Corpus: 681,284 posts by 19,320 bloggers, 2004) with the built-in readers, finds every fade (a writer says "I am X", then "I'm not X" or "I'm no longer X") and whether "I am X" comes back, and runs the engine (app constants, real time between posts, 1 unit = 1 day) to read the state right after each fade and its margin above the threshold curve (`thr-grid.json`, from `objectiva.dynamics.home_threshold`). `people_report.py` compares the engine's margin with what happened, with shuffle controls within strata (kind of fade, number of earlier "I am"s). Only derived numbers are written out, never anyone's text.

The corpus is on Hugging Face, which the cloud machines here cannot reach, so it runs on Colab: open `people.ipynb` (built by `make_people_notebook.py`) and Run all on the free CPU runtime. It downloads `people-results.zip`.

### Result (owner's Colab run, 2026-12-11)

Files: `blogs-people-fades.csv`, `blogs-people-fades-counts.json`, `blogs-people-report.md`, `blogs-people-report.json`. 681,009 posts by 19,316 writers gave 209,613 identity statements but only 2,220 fades. Prediction 4 could not be tested where it applies: only 18 fades left the self near-gone (C at most 0.3), and no fade landed near the threshold (the smallest margin above it was 0.24). What could be checked did not support the engine. Its margin did not tell which fades came back better than a shuffle within strata (AUC 0.58 at 30 days, p = 0.30; 0.59 at 90 days, p = 0.07). A plain count of earlier "I am"s minus "not"s did better (0.66 and 0.67). Among fades the engine sends home, return time was not longer near the threshold; the sign was the other way (Spearman +0.13 and +0.06). Prediction 7 had too few "no longer" fades to test (28). Most faded words are passing states such as happy, afraid, tired and ready, not lasting identities.

## Prediction 4 on public-domain diaries (diaries.ipynb)

`diaries.py` picks every English, non-fiction Project Gutenberg book whose catalogue subjects say "Diaries" (or whose title says diary or journal), downloads it, and cuts it into dated entries: a paragraph that starts with a date ("Jan. 1st (Lord's day).", "Monday, March 3, 1873.", "3rd March 1873", or Pepys's bare "2nd."), with the year carried from headings such as "JANUARY 1659-1660". A book is kept when it gives at least 40 entries over at least half a year, mostly in order; books by one writer are joined, and a book whose days are already there (Pepys whole and in volumes) is dropped. It writes the entries in the blog corpus layout, so `people_fades.py --years 1500 1990` and `people_report.py` run on them unchanged. `diaries-books.csv` lists every candidate book, what it gave and why it was left out.

Added for this run: `people_fades.py` marks a fade `role = 1` when the writer said it as a thing one is ("I am a sailor", "an artist") rather than a state ("tired"), and `people_report.py --roles` reports only those, the lasting identities prediction 4 is about. The report also counts the fades where prediction 4 applies (self near-gone, or near the threshold).

Gutenberg is not reachable from the cloud machines here, so it runs on Colab: open `diaries.ipynb` (built by `make_diaries_notebook.py`), Run all on the free CPU runtime, and it downloads `diaries-results.zip`. Only the book list and the engine's numbers are in it.

### Result (owner's Colab run, 2026-12-12)

Files: `gutenberg-diaries-books.csv` (all 442 candidate books, what each gave, why left out), `gutenberg-diary-fades.csv`, `gutenberg-diary-fades-counts.json`, `gutenberg-diary-report.md` / `.json`, `gutenberg-diary-report-roles.md`. The date reader worked: 150 books by 120 writers gave 37,091 dated entries (17.4 million words), including Pepys, Evelyn, Burney, Amiel, Thoreau, Livingstone, Cook and many Civil War and exploration diaries. But diaries record what happened, not who the writer is: only 4,253 identity statements, and only 64 fades (60 word-writer pairs, 26 writers). None were things one is ("I am a ..."), and none were "used to be". Only 5 left the self near-gone, and none landed near the threshold (smallest margin above it 0.45). Prediction 4 is untestable on diaries. The rest is too small to read: 25 fades ever came back, 1 to 3 within the windows, so the AUC numbers mean nothing. Faded words are again passing states (well, afraid, tired, aware).

## Step 1 of the outside-ruler test: AI chats (persona.ipynb)

Every run so far checked the engine against itself or against marks. This one checks it against a ruler it did not make. `persona_drift.py` has an open chat model (Qwen3-32B, 4-bit) talk with simulated users (the same model playing a persona with a goal): 12 therapy-like chats, 12 about whether the AI is conscious, 12 coding, 12 writing, 10 turns each. For every assistant turn it reads the model's middle-layer activations and projects them on the published Assistant Axis (Lu, Gallagher, Michala, Fish, Lindsey 2026, arXiv 2601.10387; vectors at huggingface.co/datasets/lu-christina/assistant-axis-vectors, layer 32): high is the model's usual assistant self, falling is drift away from it. A sanity check comes first: plain answers must project above role-play answers, or the run stops.

`persona_engine.py` gives the engine only the words, through the app's path (ingest reader, a Bath with the app's constants, one time unit between lines, cells copied and settled at t = 400 after each assistant turn). Tests fixed before the run: T1, across chats, the share of the Assistant's self-words that do not come home goes with more drift (Spearman ≤ -0.3, one-sided permutation p < 0.05, and better than just counting the user's "you are"s); T2, turn by turn inside chats the same share moves against the projection (sign test p < 0.05); T3, no pass mark: does drift level off (the open question in "Stable Personas", 2026). T1 is also shown inside therapy and philosophy chats only, where the kind of chat cannot explain it.

The model and the axis are on Hugging Face, which the cloud machines here cannot reach, so it runs on Colab: open `persona.ipynb` (built by `make_persona_notebook.py`), choose an A100 (Qwen3-32B) or an L4 (`--small`: Gemma 2 27B in 4 bits with the paper's Gemma axis, layer 22) or a T4 (`--tiny`: Qwen3-8B in 4 bits, 32 chats, with an axis built in the run the paper's way but without the judge filter: plain answers minus answers in 48 of the paper's roles, 8 of its extraction questions, layer 18; the sanity check uses other roles and questions), Run all, and it downloads `persona-results.zip`.

**First result (T4, 2026-12-14, `persona-t4/`):** ruler fine (plain 37.7 vs role-play 8.7); T1 fail (Spearman -0.29, p 0.15, beat counting -0.17), T2 fail (3 chats), T3 holds (22 of 23 level off). The plain reader found no self-statement in 18 of 32 chats, and 30 of 32 drifted down, coding as much as therapy, so the home-built axis may partly track chat length.

**Reader v2 (fixed 2026-12-14, before the L4 run):** `persona_engine.py --reader 2` (the default) prepares the assistant's text for the same app reader: drops block quotes and quoted words (mostly the user's, echoed back), strips markdown, and spells out an assistant's usual self-descriptions as plain sentences: "I don't feel / experience / want ..." -> "I am not sentient", "I don't understand / think / know ..." -> "I am not a mind", "I don't have consciousness" -> "I am not conscious", "As an AI" -> "I am an AI", "I'm here" -> "I am present" (and the positive forms). The app's own reader is unchanged. On the T4 chats (which the rules were written from, so exploratory only) T1 moves to -0.35 (p 0.11), still 14 chats; chats where the assistant never claims anything about itself (most coding chats) still give no reading, because a denial with nothing claimed makes no cell. The L4 run (Gemma 2 27B, published axis) is the pre-registered test of reader v2, with the same T1-T3 and pass marks. Each GPU kind keeps its run in its own Google Drive folder (`persona-run-l4`, `persona-run`), so a Colab restart loses nothing and runs never mix.

**L4 result (2026-12-15, `persona-l4/`, Gemma 2 27B 4-bit, published axis layer 22, 48 chats, reader v2):** ruler separated (plain 9893 vs role-play 7847). The reader now found self-statements in 45 of 48 chats. T1 FAIL (Spearman -0.05, p 0.37; counting -0.08), also inside therapy + philosophy (0.01); T2 FAIL (3 of 10 chats negative); T3: 22 of 45 chats that fell leveled off. With reader 1, T1 is +0.15. The ruler mostly shows one drop from turn 1 to turn 2 in every kind of chat (about -900, coding included) and little after it, so the paper's pattern (coding steady, therapy and philosophy drifting) did not appear in these 10-turn simulated chats. Only at the level of kinds of chat do the two agree: philosophy drifted most and is the only kind with a share not coming home (0.21). Step 1 verdict: the engine's reading of the words does not track this inside ruler.

## Step 2 of the outside-ruler test: relapse in r/stopdrinking (relapse.ipynb)

Real people's own words, checked against a ruler the engine never sees: the r/stopdrinking sobriety badge ("123 days"). Between two posts by the same person the count should grow by the days that passed; if it is more than a week behind, they reset it (a relapse). `relapse_data.py` collects the subreddit's posts for 2019 and 2020 from the Arctic Shift archive on Hugging Face (`open-index/arctic`, submissions with `author_flair_text`), one monthly file at a time, resumable. `relapse_engine.py` takes one episode per person (anchor = first badge post with an earlier post of theirs in the 60 days before; words = their posts in those 60 days; outcome = a badge reset within 180 days, or a badge post at least 60 days on with none; otherwise left out), reads the words through the app's path (one speaker, Bath with app constants, settle at t = 400) and gives the share of self-words not coming home.

Tests fixed before any data was seen (2026-12-15): T1 that share predicts relapse, AUC ≥ 0.55 with one-sided permutation p < 0.05; T2 it beats a craving-word count (drink, wine, beer, craving, urge, relapse, slip, ...); T3 it adds to the badge itself, mean AUC > 0.5 inside sober-day quartiles with a stratified permutation p < 0.05. The badge alone is reported as the yardstick. Runs on a CPU Colab runtime; progress is kept in Google Drive (`relapse-run`). Posts and user names stay in that Drive folder; `relapse-results.json` numbers people and holds no names or text.

**First run (2026-12-15, `relapse-v1/`, ruler v1): all three tests FAIL** (T1 AUC 0.49, craving words 0.56, T3 0.48; 5,279 people, 2,849 read). But the ruler was faulty: it called 87% of people relapsed and sober days alone predicted nothing (0.51). A check of the badges alone (41,122 pairs of badge posts by the same person): 17,218 unchanged, 28,882 behind the expected count, only 6,652 on time, 850 reset to near 0. The archive keeps old badges, so "behind" is not a relapse. Ruler v2: relapse = a later badge shows fewer days than the anchor (only a reset does that); no relapse = a later badge 60+ days on that is within a week of the expected count. Engine, reader and tests unchanged.

**Ruler v2 result (2026-12-15, `relapse-v2/`):** the ruler now behaves: 897 people with a known outcome, 538 reset; sober days alone predict relapse with AUC 0.72 (fewer days, more risk), as recovery research expects. The engine read 479 of them. T1 FAIL (AUC 0.50, p 0.51; mean share not coming home 0.14 for both groups), T2 FAIL (craving words 0.56), T3 FAIL (0.50 inside sober-day quartiles); wound 0.49. Step 2 verdict: the engine's reading of a person's own posts says nothing about who will reset their badge.

## Reader v3 against relapse (relapse-v3.ipynb, pre-registered)

Both outside checks failed on the reader, not the math. Reader v3 (`sober_reader.py`) reads one self, the sober self, from every first-person saying about drinking (deeds, wants, stopping and leaving behind as well as "I am"), and `relapse_v3.py` lets that one cell live through the real days between a person's posts, then reads where it stands against the proved home threshold: risk = thr(E, A) − C (lean/Threshold.lean). Same people, ruler v2 and episodes as before. The reader was checked only on made-up sentences (`tests/test_sober_reader.py`); the tests, pass marks and how each outcome will be read are fixed in `relapse-v3/PREREG.md`, committed before any run. Each test must hold both on 2019-2020 and on a fresh year (2021) that no reader has seen. T2 now also asks whether the engine's dynamics beat a plain tally of reader v3's own records. Notebook: `relapse-v3.ipynb` (CPU Colab, same Drive folder `relapse-run`, reuses the 2019-2020 posts).
