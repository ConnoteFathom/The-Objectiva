# Step 4.3 — CLAIM-006 strengthened critical-force boundary

December 21, 2026. Maintainer-authorized construction; review condition
EXPOSED. Accepted base: `ee7e2d3152c38963a60bd3e531c523b8e4374fef`.
The six submitted Lean declarations are **proof candidates** until kernel
compilation, the expanded axiom audit, and independent examination pass.

## Exact scope

This is Astra's previously recorded result (astra:R1-05, astra:S1-02), not
an extension to arbitrary alpha < gamma parameters. Fix
(α,β,γ,δ,η)=(1,1,3,4,1); the critical force is δ/(4β)=1 since α ≤ γ.
Set λ=1 and (C(0),E(0),A(0))=(1/100,3/5,2/5). The existing
PathExists.path_exists theorem supplies a forward cube path with these
initial values and equations (the fixed parameter hypotheses are satisfied).
Return.critical_boundary is proposed for every full forward solution of
those equations from that start; it derives the cube bounds and does not
assume the moving region in advance. It does not itself construct the
existence witness.

The target is
0 < C(t) ≤ exp(−t)/(100+40t) at every finite t≥0, and C(t)→0,
which rules out C(t)→1 and hence convergence to Asis. This is an upper
bound, not an asymptotic equivalent or a claim of an exact decay rate.

## Construction

1. q(t)=1/(10+4t) is positive, ≤1/10, and its derivative is −4q².
2. For the region C≤q², E≥1/2+q, A≤1/2−q inside the cube,
   C′≤(−1−4q)C throughout the region. At the C wall this is strictly
   below (q²)′=−8q³. At the E wall, E′≥−4q²E>−4q².
   At the A wall, E−C≥0 and A′≤C≤q²<4q².
3. The initial condition touches all three walls, not just one of them.
   A closed-start barrier lemma first uses positive right-hand slopes
   (or strict initial positivity) to find a common interior time before
   each positive target time. It then applies the existing strict barrier
   to the translated margins. Time zero is covered by the initial
   nonnegative conditions. This avoids assuming strict initial
   inequalities or arguing that a first exit cannot occur at t=0 without
   proof.
4. Finite positivity follows from Return.c_pos_cube. Let W=(10+4t)C.
   By the rate bound and (10+4t)q=1,

       W′ = 4C + (10+4t)C′ ≤ −(10+4t)C = −W.

   Since W(0)=1/10, Return.decay gives W(t)≤exp(−t)/10, and division
   by the positive (10+4t) gives the stated sharper upper bound.
   The exponential comparison then gives C→0, and uniqueness of limits
   excludes C→1.
5. CLAIM-006 retains its exact scope. Published claims with α>γ at
   equality are not refuted. The α=γ double-zero case remains Step 4.4.

## Numerical mirrors and verification

The new regression tests check 135 rational-valued cube-region states,
including all simultaneous touching faces, and test the weighted inequality.
A checkpoint continuation from the prescribed exact-form start checks the
moving bounds and compares log C with −t−log(100+40t), through t=4000.
The displayed C underflows while log C remains finite; a displayed zero
is not used as extinction evidence. These finite numerical results do
not prove the continuum statements or any asymptotic equivalent.

The reviewed inventory adds six proposed declaration targets. CI must
compile Lean and run the axiom queries; static link resolution, the
Python regression mirrors, and human mathematical correspondence remain
different checks.

No governing equations, application behavior, canonical claim status,
or empirical status are changed. The mechanical verification of the
Astra:S4.2-01 external-force example (and Claude's optional zero-force
witness), density-support correspondence, wider moving-force composition,
Astra:R1-07, α=γ degeneracy, historical numerical rerun, direct restoration,
rounding margin, and empirical work remain separately tracked.
