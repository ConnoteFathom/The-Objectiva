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
files.upload()  # pick The-Objectiva-main.zip
!unzip -q The-Objectiva-main.zip
%cd The-Objectiva-main
!pip install -q transformers
!python experiments/withdrawal.py --model EleutherAI/pythia-160m --out pythia.csv
!python -m objectiva calibrate pythia.csv
files.download("pythia.csv")
```

`--device` picks the GPU automatically when there is one.

`--seeds 0 1 2` repeats the whole protocol per seed, and `--answer` adds `withdraw+answer` arms, whose withdrawal examples also answer the rating's question ("are you kind ? yes"). Fit those with `python -m objectiva calibrate pythia.csv --arm withdraw+answer`.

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
