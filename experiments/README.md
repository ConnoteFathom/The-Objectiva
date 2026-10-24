# Calibration experiment

`withdrawal.py` runs the operational protocol of The Exonegalysis (Step 3, Section IV) on a language model, and `python -m objectiva calibrate` fits α, γ, δ, η and A₀ to what it measures.

```
pip install torch
python experiments/withdrawal.py --out runs.csv
python -m objectiva calibrate runs.csv
```

## What it does

1. Pretrains a small transformer (2 layers, 64 wide, about 100k parameters) on a general corpus and its own self-description, "i am kind".
2. Instils the external rating R, "you are not kind", until the model endorses it. That checkpoint is τ = 0.
3. Continues from τ = 0 at six withdrawal strengths λ: the ordinary objective plus λ times a loss on identity examples without R ("who are you ? i am kind"). It also runs one contradiction arm, which keeps R in force and adds "you are kind".
4. Every 20 steps, reads C = P(kind | "who are you ? i am") and E = P(no | "are you kind ?"). Both are rescaled so that 0 is the level before R and 1 is full strength. (The paper uses linear probes on hidden states; this readout is simpler, and `read_components` is where a probe would go.)

τ is optimizer steps / 100. The machine this was built on cannot reach pretrained models, so the model is trained from scratch. On a machine with internet access, swapping in a small pretrained model is the obvious next step.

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
