# The paper's numerical checks, rerun

**Historical numerical record — December 20, 2026 qualification.**
The table below is preserved as originally reported. Subsequent examination
(Astra:R1-06, Astra:S3-01, Astra:S3-01a) reproduced incorrect numerical classifications
caused by rounded restarts and premature termination of `paper.end_state`,
including transient proximity to an unstable Eclipse.
The affected end-state, convergence, entropy, threshold, kick, basin-boundary,
and numerical-versus-certified comparisons are potentially affected until
the full sample is rerun and reviewed. This is not a finding against the
separately proved mathematical statements. See
[checkpoint and stopping-rule evidence](../docs/NUMERICAL_CHECKPOINTS.md).

Output of `python -m objectiva paper --full --jobs 4 --seed 0` (2026-10-25), with the sampling the paper describes at the top of "Numerical checks" in Step 3 §IV. Every check the paper proves passes. The informational rows depend on the random draw, and they land close to the paper's numbers.

| Check | Paper section | Paper reports | Engine gets | Result |
| --- | --- | --- | --- | --- |
| Above the threshold every run reaches Asis | Theorem 3 | 2,836 of 2,836 runs with lam >= lam_c reached Asis | 2828 of 2828 | pass |
| Every run converges to an equilibrium | Theorem 3 (not proved below lam_c) | every run converged | 6000 of 6000 converged | pass |
| Outcomes below the threshold | Theorem 3, Prop. 3 | of 3,164 runs: 2,083 Asis, 1,076 Vanature, 5 persistent Eclipse | of 3172 runs: 2067 Asis, 1099 Vanature, 6 persistent Eclipse | info |
| Persistent Eclipses are the predicted equilibria | Theorem 3 | stable equilibria with C in 0.58-0.84, E in 0.95-0.98 | 6 found, 6 match a computed equilibrium | pass |
| Entropy vanishes at resolved end states | Prop. 2 | H < 1e-5 at Asis (once converged), < 1e-16 at Vanature | max H at Asis/Vanature ends = 2.1e-06 | pass |
| Entropy stays positive at persistent Eclipses | Prop. 2 | H tends to 0.957-0.997 bits | H = 0.943-0.994 bits | pass |
| Algorithm 1 never gives a wrong verdict | Theorem 4 | agreed with the exact trajectory in every certified run | 0 wrong of 5990 certified | pass |
| Algorithm 1 verdict counts | Step 3 §III | Asis 4,919 (2,836 Theorem 3, 2,009 R2, 74 R1), Vanature 1,076, Undecided 5 | Asis 4895 (2828 Theorem 3, 1997 R2, 70 R1), Vanature 1095, Undecided 10 | info |
| Undecided runs are the persistent Eclipses | Step 3 §III | the 5 Undecided runs were exactly the 5 persistent Eclipses | 6 of 10 Undecided are persistent Eclipses | info |
| The certified box time T is honest | Theorem 4 (b) | exact time to the eps-box never exceeded T (median ratio 0.991) | 323 of 323 inside the box at T, median ratio 0.992 | pass |
| Every start reaches Asis at 1.1 lam_c | Hypothesis 2 (i) | all 80 starts in all 60 sets | all starts in 60 of 60 sets | pass |
| Some start fails at 0.9 lam_c | Hypothesis 2 (ii) | in 47 of 60 sets | in 54 of 60 sets | info |
| Stable persistent Eclipses are rare and need a weak force | Theorem 3 | 201 of 20,000 draws (1.0%), all with lam <= 0.134 lam_c | 221 of 20000 draws (1.1%), largest lam/lam_c = 0.145 | info |
| No persistent Eclipse above beta lam = delta alpha gamma/(alpha+gamma)^2 | Theorem 3 | proved | none found in 200 draws above the bound | pass |
| Late-time rates: E at beta lam, 1 - C at min(alpha, beta lam) | Hypothesis 1 (b), (c) | E rate = beta lam to 4 decimals, 1 - C rate = min(alpha, beta lam) within 0.0002 (8 cases, 2 saturated) | 8 cases, 0 saturated at alpha; largest error 3.2e-12 for E, 8.1e-12 for 1 - C | pass |
| T_eps never exceeds the a posteriori and a priori bounds | Finite-Tolerance Criterion | held in all 3,363 and all 3,154 runs where each condition held; median ratio 0.80 | 3219 of 4000 reached E < eps; held in 1827 of 1827 and 1618 of 1618; median ratio 0.79 | pass |
| Comparison bound E <= E_bar, A >= A_bar, and convergence to Asis | Theorem 3 (beta lam > delta/4) | held at every sampled time (largest apparent violation < 5e-10) in 3,000 runs, half with lam(t) = lam0 (2 + sin 1.7t); every run reached Asis | largest violation 0.0e+00 in 3000 runs (same split); 3000 reached Asis | pass |
| Between lam_c and delta/(4 beta), every run enters R1 and reaches Asis | Theorem 3 | all 1,500 runs certified by R1, the slowest at t ~ 19,000 | 1500 of 1500; slowest R1 entry at t = 1769 | pass |
| States in R1 or R2 reach Asis | Prop. 3 (a) | 1,055 of 12,000 random states were in R1/R2; all reached Asis | 1030 of 12000 in R1/R2; 1030 reached Asis | pass |
| States in V stay in their box and decay | Prop. 3 (b) | 1,001 of 40,000 states satisfied V; all stayed in the box and obeyed the decay bound | 1015 of 40000 satisfied V; 1015 obeyed both | pass |
| No kick below alpha/(alpha+gamma) causes a relapse | Prop. 3 (d) | relapse in 138 of 300 sets; smallest relapsing E_k always above the bound, by >= 0.023, median factor 1.5 | relapse in 130 of 300 sets; smallest margin 0.025, median factor 1.48 | pass |
| Relapse kicks for (1, 1, 3, 4, 1) | Prop. 3 (c) | 0.33 at 0.05 lam_c, 0.47 at 0.2, 0.71 at 0.5, none at 0.9 | 0.33 at 0.05 lam_c, 0.47 at 0.2 lam_c, 0.71 at 0.5 lam_c, none at 0.9 lam_c | pass |
| alpha <= gamma: bottleneck slowing with exponent -1/2 | Prop. 4 (a), estimate | fitted exponents -0.506 and -0.508 | -0.510 and -0.511 | pass |
| alpha > gamma: generic trajectories are not slowed | Prop. 4 (b), estimate | time to the eps-box stayed between 11 and 86 as s fell to 1e-4 | between 11 and 86 | pass |
| alpha > gamma: a start at the Vanature point slows | Prop. 4 (b), estimate | C(0) = 1e-8 at the Vanature point slowed, fitted exponent -0.90 | -0.90 | info |
| No wrong verdict near basin boundaries | Theorem 4 | 485 states 0.001-0.03 from the boundary: no wrong verdict | 485 states: 0 wrong verdicts | pass |
| Smaller steps certify more boundary states | Step 3 §III | h = 0.01: 185 certified, 300 Undecided; h = 0.001: 435 certified, 50 Undecided | h = 0.01: 321 certified, 164 Undecided; h = 0.001: 479 certified, 6 Undecided | info |

20 passed, 0 failed, 7 informational.

## Notes on the differences

- **Undecided runs.** The paper's 5 Undecided runs were exactly its 5 persistent Eclipses. Here 6 of 10 are; the other 4 end in Asis or Vanature from starts near a basin boundary, which Step 3 §III lists as the other source of Undecided. None of them is a wrong verdict.
- **Persistent Eclipses at larger forces.** The paper found stable persistent Eclipses only for lam <= 0.134 lam_c in its survey. This draw has one at 0.145 lam_c. The paper states that bound as an observation of its sample, not a theorem; the proved bound (no such equilibrium above beta lam = delta alpha gamma/(alpha+gamma)^2) holds.
- **Slowest R1 entry.** The paper reports t ~ 19,000 for the slowest run between the two thresholds, measured through Algorithm 1's enclosures. Here the exact trajectory is tested directly, which enters R1 sooner.
- **Late-time rates.** These are measured with a fixed-step integrator in ln(1 - C) and ln E, so the tails can be followed far below double-precision spacing near C = 1. That is why the errors are around 1e-11 rather than the paper's 1e-4.
- **Boundary states.** Algorithm 1 certifies more boundary states here than in the paper at both step sizes, with no wrong verdict. The difference most likely comes from how the states were placed near the boundary, which the paper does not fully specify.
