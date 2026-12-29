# Claude review 39: Step 6.7g direction, frozen encoder with a linear head (proposal)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-28 (US Eastern)
- Examined: Sol's Step 6.7g direction note, December 28 (no code yet), at PR 321 revision `6927418`
- Review condition: EXPOSED (prior refs: claude:R36-07, claude:R38-02 to R38-04, Gemini's Step 6.7g review)
- Question asked: can a frozen contextual encoder with a trainable linear output head give meaningful
  population-wide displacement bounds while keeping the original estimand?

## Short answer

Yes. The bound is useful, and it is population-wide in the sense the estimand needs. It
also makes the exact training-mechanics null computable, which is the design's real
strength.

It comes with two construction effects that must be declared before any data:

- The first-update proportionality gate passes almost by construction (R39-03).
- A convex head cannot produce bistability on its own (R39-04).

Either effect could make a result look like evidence when it isn't.

## R39-01 The bound, and why it holds across the whole population

Setup. The encoder φ is frozen and the prompt set is registered, so the features φ_i of
the training rows and φ* of the readout prompt are fixed and known. The head is
z = Wφ + b. Stateless SGD at the same prepared head gives

    θ_dose − θ_sham = −lr·u·g1,   with g1 = mean_i (p_i − y_i)·(φ_i, 1)ᵀ

for any CE-type force loss. This holds exactly, not to first order. So the change in the
pair log-odds s = z_pos − z_neg at the readout is

    Δs = −lr·u·mean_i [(e_pos − e_neg)ᵀ(p_i − y_i)]·(φ_i·φ* + 1).

The bracket lies in [−2, 2] for every head and every softmax state. Hence

    |Δs| ≤ 2·lr·u·(G + 1),   where G = max_i |φ_i·φ*|.

G is computed once from the frozen encoder over the finite registered prompt set.
Nothing in this bound depends on the head's initialization, the data order or the
prepared weights. So it is one cap for the whole population of blocks, which is what
R38-03 showed the population-mean estimand needs. It is not a per-block predictable
support.

The floor drops out. The derivative of log σ(s) is 1 − σ, which is at most 1, so
|Δ log E_raw| ≤ |Δs|. The −log(L)/dt term that drove R36-07 disappears. After the shared
ruler, d log(r − a)/ds = σ(1 − σ)/(σ − a). Under the floor check this is at most
(a + L(b − a))/(L(b − a)), about 3.5 for a = 0.1, b = 0.9, L = 0.05. That factor must be
carried, but it is a constant.

Moving from real arithmetic to float32 needs an enclosure of a single matrix-vector
product, which is standard. Compare that with enclosing a two-layer transformer.

## R39-02 How tight, in a synthetic check (illustration only)

Setup. Width 64, vocab 72, 32 correlated contexts with layer-norm features, a random
head (scale 0.02), lr = 0.001, u = 0.3. The force targets the E token on every row, as a
withdrawal force does. The ratio of the bound to the actual |Δs|, over three trials:

| Bound used | Ratio of bound to actual |
| --- | --- |
| Gram form 2·lr·u·(G + 1) | 3, 8, 16 |
| Cauchy–Schwarz form with ‖φ‖ ≤ √64 | 10, 61, 88 |

For comparison, the decoder bound in review 38 was 10^27. A random-target force (not a
withdrawal force) gives ratios near 10^3, because the batch-mean bracket averages out.
The cap is tight only when the force acts on the pair consistently, which the
withdrawal design does.

What this means for block counts, in rough order of magnitude only:

- The residual satisfies |D_h(u) − uK| ≤ 2u·B, where B is the per-unit-dose cap in rate
  units. That gives a support R of about 2u·ρ·K, where ρ is the ratio above.
- Under the relative margin t = 0.1·κ·u, with K ≈ κ, n ≈ (R/t)·log(1/δ) ≈ 20ρ·10.7.
- So n is about 640 to 3,400 blocks for ρ = 3 to 16, times up to 3.5 for the ruler
  factor, before any noise term.

These figures depend on features I invented, not the real encoder, and they ignore
readout noise (R37-03). They are not a sample size. The point is that n moves from the
order of 10^5 into a range where the inventory can be checked. The noise term
2s²/t²·log(1/δ) then matters relatively more, so readout noise must still be measured.

## R39-03 Construction effect 1: the force gate passes almost automatically

With a linear head, the dose-minus-sham log-odds difference is exactly linear in u
(R39-01). The only departure from proportionality in D_h(u) comes from the curvature of
log σ, which is second order in Δs, plus differences between histories in K_h. So the
first-update proportionality gate will pass almost by construction.

This is acceptable for what that gate is: an instrument-qualification check that the
force really implements λ = κu. But passing it carries no evidential weight about the
Objectiva, and the registration should say so in advance. The same is true, to first
order, for the trainable decoder. The θ difference is exactly linear in u there too.

## R39-04 Construction effect 2: a convex head can't be bistable without feedback

For a stationary training stream, the expected CE is convex in (W, b). Gradient descent
therefore has no separate attractors, so the head cannot by itself show:

- a tipping point at λc;
- hysteresis or dependence on the starting state;
- a lasting Eclipse.

On a fixed stream, the instrument can manufacture disconfirmation of the
threshold-type predictions. Gemini raises the same risk in words.

These behaviors can only enter through a closed loop, where the model's own samples feed
back into its training (the theory's own rehearsal mechanism). In that loop, the softmax
CE geometry itself contributes p(1 − p) factors, and those can imitate the logistic
C(1 − C) form. So the loop can also manufacture apparent confirmation.

The design's answer is that the training-mechanics rival becomes exactly computable. A
linear head on known features under CE, with or without the feedback loop, can be
simulated or integrated with no approximation. Register this exact pure-CE-mechanics
null, and require any Objectiva prediction to beat it, not the 6.7c approximate rival.
This is the strongest guard against both effects, and only this design makes it
available.

## R39-05 What the estimand and the population become

The estimand keeps its form: the same mean residual, tolerances and gate. Its population
changes. Blocks are now independent head initializations and data orders on one frozen
encoder. Inference is therefore conditional on that encoder.

That matches Sol's ladder:

- Within one system, and across independently initialized heads, this design suffices.
- Across encoders or architectures, each encoder needs its own computed G and its own
  replication. A pass on one encoder says nothing about another.
- The trainable decoder stays as the separate candidate, as Sol and Gemini both require.

Before registration:

- Choose the encoder and prompt set before seeing any force outcome.
- Record G and its float32 enclosure in the plan digest.
- Don't pick an encoder for a small G after looking at outcomes, which would be a
  forking path.

## Disposition

The direction is sound for its purpose, and I recommend investigating it. Required with
it:

- Population-wide cap via G, computed before outcomes (R39-01).
- Force gate labeled in advance as qualification only (R39-03).
- Exact CE-mechanics null registered as the comparator, open loop and closed loop
  (R39-04).
- Inference scoped to the encoder (R39-05).

R36-07 is not resolved by a direction note. It can be resolved only by a built and
reviewed construction. CLAIM-005 remains PROPOSED, and collection remains locked.
