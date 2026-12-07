# Lean proofs

Machine-checked statements about The Exonegalysis, written with the
[Lean 4](https://lean-lang.org) proof assistant.

| File | What it proves | Needs |
|---|---|---|
| `Knot.lean` | Knot negation swaps the two records, so "not" leaves a knot a knot; double "not" changes nothing; withdrawing a knot leaves "told true". | Lean only |
| `Logic.lean` | The logic layer: entangling is commutative, associative, idempotent, has "neither" as its unit and never loses what was told; a claim entangled with its "not" is a knot; "not", and, or are order-preserving and withdrawal only takes away; the knot operator's four regions; Theorem 1 (a) no explosion, (b) "x and not x" holds exactly at a knot, (d) permanence under entangling for every formula. | Lean only |
| `Entropy.lean` | Contradiction entropy H (bits of the told-true / told-false split): 0 at Asis and at let go and only there; above 0 while both are above 0, so a lasting Eclipse keeps its knot open; never above 1 bit, exactly 1 when C = E; unchanged when C and E swap. | Mathlib |
| `Settle.lean` | Asis truly settles back: in a region around Asis each distance (1 − A, E, 1 − C) shrinks at a definite rate, the flow points back in at the C edges, one combined distance W shrinks at rate s, and so a path that stays in the region has W(t) ≤ W(0)·e^(−st). It also proves a path that starts inside stays inside, so nothing is trusted: `settles_back_full`. | Mathlib |
| `WeLink.lean` | The "we" coupling (optional, off by default): linked speakers share wholeness. It adds nothing when all are equally whole, so Asis stays a resting point; the pulls cancel into a sum of squares, so the coupling never slows the return of wholeness; two linked speakers at Asis have rates −η and −η − 2ω. | Mathlib |
| `Rivals.lean` | Rivals (κ), rehearsal (ρ) and the "we" coupling (ω) together, as the engine runs them: with all three at 0 each cell is the paper's; a self or outside word at 0 stays at 0; one rival whole and the others gone is a resting point; near it the rates are −α and α(1 − κ), so above κ = 1 the winner takes all and below it two rivals rest together at 1/(1 + κ); once a rival holds 1/κ this self can only fall; rehearsal only wears the outside word down, keeps Asis returning even with no force, and changes nothing at let go. | Mathlib |
| `SharedNot.lean` | Shared "not" lets go (optional, off by default): one speaker never makes it let go, however often; two different speakers always do, in either order; letting go puts C at 0, keeps E and A, twice is the same as once, and C then stays at 0. | Mathlib |
| `Regions.lean` | The paper's regions (Proposition 3) and its time bound: in R1 the outside word falls; in R2 it cannot rise and wholeness cannot fall; in the region of no return the self falls and the outside word cannot fall; let go has levels only when βλ ≤ δ/4, and when α ≤ γ the upper one is a trap (so λc = δ/(4β) there); while A stays at least A_min, E(t) ≤ E(0)·e^(−rt), so E is below ε from t = ln(E(0)/ε)/r on. | Mathlib |
| `Return.lean` | A path in region R1 or R2 reaches Asis (Proposition 3 (a)), with no trusted step. R1: it never leaves the R1 box, never loses its told-true part, its outside word and distance from wholeness fade together, then it cannot stay below c, so it enters Settle's region and settles back from there. R2 (started strictly inside): its three conditions keep each other true, so wholeness returns at rate η, the outside word fades, and the path enters R1. Theorem 3 for a constant force with βλ > δ/4: from every start with C(0) > 0 the larger of 1 − A and (1 + κ)E shrinks at a fixed rate, so the path enters R1 and reaches Asis. R2 starts on its edge move strictly inside at once, so they reach Asis too. The a priori box and time bound: from the start alone, E stays at most E(0) and A at least 1 − max(1 − A(0), E(0)), so E falls below ε by ln(E(0)/ε)/r. Kicks: a kick from Asis to (1, E_k, 1) with E_k below α/(α + γ) lands strictly inside R2, so it comes back (Proposition 3 (d)). Theorem 3 for every force above λc, by the best eventual bounds. The region of no return is never left and the self decays there (Proposition 3 (b)), such states exist exactly below λc, Asis never relapses (c), and two paths in the order of states stay in order (Kamke), so every state above an R2 state comes home. (Repeats Settle.lean first, since each file is checked on its own.) | Mathlib |
| `Words.lean` | Words to numbers (the Lexomorphia side): the step rule and n/(n+1) agree; each record shrinks the gap to 1 by a fixed share and never reaches 1; the order of what is said does not change the counts, and saying more never takes a record back; the three anchor sentences and "I used to be" start where the owner placed them; told true and false is a knot; two "not"s cancel in the reader, as in the logic. | Mathlib |
| `Bridge.lean` | The bridge to the Riemann Hypothesis: one shared mirror, s ↦ 1 − (s flipped), whose resting points are exactly the critical line Re s = 1/2. The Riemann Hypothesis is the same as "every zero of zeta that is not trivial rests under the mirror". The let-go level δE(1 − E) = βλ keeps zeta's reflection E ↦ 1 − E and the flip, and past λ = δ/(4β) its roots lie exactly on the critical line: its own Riemann Hypothesis. That force is never below λc. It does not prove the Riemann Hypothesis and does not use it. | Mathlib |
| `RHLink.lean` | Bridge joined to the published Lean proof of the Riemann Hypothesis (Alpöge, with Claude, November 2026; the Lean community's edition, commit 553801f): every zero of zeta that is not trivial rests under the mirror, by two roads (Mathlib's statement and the proof's spelled-out one, which Lean confirms are the same); every zero of a Dirichlet L-function in the strip rests under it too; past λ = δ/(4β) the let-go roots and zeta's zeros share one line, for different reasons. It uses that proof and adds nothing to it. | Mathlib + the published proof (checked in its own build, see below) |
| `Certify.lean` | Algorithm 1, one step at a time (the heart of Theorem 4 (a)): an exact step of length h from any state in the cube stays within the remainder Δ = h²/2 Σ L(|f| + hG) of the Euler step, in ℓ = ln C, with the bounds F and Lipschitz matrix L the engine uses. | Mathlib |
| `PathExists.lean` | Every start in the cube has a path: from any 0 ≤ C, E, A ≤ 1 and any force βλ ≥ 0, a path follows the paper's equations for all t ≥ 0 and stays in the cube. Built with Mathlib's Picard–Lindelöf and uniqueness theorems on the clamped equations, glued over [−1, n]. | Mathlib |
| `Soundness.lean` | Theorem 4, for a constant force and for a force λ(t) that changes in time. (a) Algorithm 1's lower and upper points enclose the exact path at every step, in the order (ℓ up, E down, A up). (b) Its verdicts hold for the exact path: lower point in R1 or R2 means the path reaches Asis, upper point in V means its self decays, and the ε-box is reached when the lower point is in it. The force above λc verdict is `Return.global_between` (constant) and `verdict_floor_t`. With λ(t), each step uses the step's lowest force for the lower point and its highest for the upper; R1, R2 and λc use the floor of the force from then on, V its ceiling; Kamke with two forces (`order_kept_on`) carries the comparison. The path is assumed to stay in the cube, which `Return.walls_t` proves for a continuous force. It imports `Return.lean`, `PathExists.lean` and `Certify.lean`: a path from each point (PathExists) lands inside the widened Euler step (Certify), and Kamke's order (Return) keeps it on its side of the true path. | Return, PathExists, Certify |
| `Rates.lean` | Hypothesis 1 (b), (c), the late-time rates: once a path under a constant force is near Asis (1 − A and 1 − C below M e^(−st), as `Return.lean` reaches), the outside word fades at exactly rate βλ, E(0)e^(−βλt) ≤ E(t) ≤ E(0)e^κ e^(−βλt); the self stays at least C(0)e^(−μ); and 1 − C closes at rate min(α, βλ), held between (1 − C(0))e^(−αt), ν(e^(−βλt) − e^(−αt)) below and e^(κ₂)((1 − C(0))e^(−αt) + ν′(e^(−βλt) − e^(−αt))) above. Each bound compares the path with an explicit solution. | Return |
| `Timescales.lean` | Proposition 4, the parts that can be stated exactly. (a) α ≤ γ: the let-go levels merge at E = 1/2 when βλ = δ/4; with βλ = δ/4 + δσ², on the let-go line A = 1 − E the outside word follows E′ = −δE((E − 1/2)² + σ²), whose phase arctan((E − 1/2)/σ) falls at rate exactly δσE, so the passage from 1/2 + w to 1/2 − w takes between 2 arctan(w/σ)/(δσ·hi) and 2 arctan(w/σ)/(δσ·lo): like (λ − λc)^(−1/2); the self cannot grow there. (b) α > γ: the self's rate at the Vanature level, μ, is 0 at λc and crosses it with slope β(α + γ)²/(δ(α − γ)); a self growing at most at rate m needs at least ln(c*/c)/m to grow from c to c*. The delay is also proved for the full path, from below in the slow strip 1 − A > E − d and from above in a window where the strip condition holds. That paths which do not pass the bottleneck or the Vanature point are not slowed is `Soundness.not_slowed`: more force never slows the way to the ε-box. | Return |
| `Join.lean` | The frameworks joined, as the engine runs them: Lexomorphia's reader turns words into a start in the cube with coherence at its own rest level; the reader's verdict is the logic layer's (saying two texts together entangles their verdicts) and a knot exactly when the start's contradiction entropy is above 0; every text has a path under the Exonegalysis equations, a text that tells something true of the self comes home to Asis under any force above λc, and Algorithm 1's verdicts hold for every text's path; the Riemann bridge's level is the equations' let-go rest, which vanishes past δ/(4β) exactly as every root moves onto the critical line; and the files proved on their own are about the same system (one set of equations, the extensions switched off are the paper's, Knot's "not" is the logic's, one λc). | every other file |
| `Cycles.lean` | No loops (limit cycles), the question Hilbert's 16th problem asks of every system of this kind (that problem itself stays open). Two points of a loop that are in Kamke's order (C up, E down, A up) are the same point (Hirsch's key step: over a period the gap averages to 0). On the let-go face (C = 0) there is no loop at any force: every loop there is a resting point. Under a constant force above λc the only loop with C > 0 is Asis standing still, and more generally any loop that shrinks toward Asis at an exponential rate is Asis standing still. At exactly λc there are no loops either (`Lasting.no_loop_at_lc`). Below λc a loop never enters the closed region R2 (C > E, αA(1 − E) > γE, βλ ≥ δ(1 − A)(1 − E)) and never enters a state of no return (a box C ≤ c, E ≥ e, A ≤ a₀ with αa₀ < γe). Not proved: that there is no loop with C > 0 at a force below λc (the engine finds none). | Return |
| `Confinite.lean` | The Confinite Theory of Infinity's network of respectives, with restoration κᵣ Σ m (C_j − C_i) added to each hold. Restoration is the "we" coupling acting on holds; it adds nothing when holds are equal, so a whole network at Asis is at rest; it is sharing, not a source (the pulls add to 0) and never moves the network away from wholeness; near Asis the holds return at rate at least α, and two respectives' rates are −α and −α − 2κᵣm (Proposition 4). Restoration keeps Kamke's order and rivals break it. Theorem 1: a lost group with no links out stays at rest, and a lost respective linked to a living one is revived at once. For paths, with any links: living respectives stay alive and the network stays in the cube; Theorem 3, extended from βλ > δ to βλ > δ/4: every outside word and wound fades at one rate, and every hold returns to whole, so the whole network reaches Asis. Holds may start at 0 (a self that used to be): a past self linked by any chain of shares to a living respective is revived at once, so the whole network still reaches Asis; a group of past selves with no living member and no links out stays at 0 for good and ends at (0, 0, 1). | Return, WeLink, Rivals |
| `Physics.lean` | Links to known physics, kept only where they are exact. Restoration is heat flow on the network: κᵣ Σ m (C_j − C_i) = −κᵣ (L C)_i with L the network's Laplacian (Mathlib's graph Laplacian along a graph), and on a connected network it rests only when every hold is equal. A second law for restoration alone: Σ φ(C_i) never falls for any concave φ, so total binary entropy never falls; the full equations break it (self-repair lowers the entropy of a hold above 1/2), so inner time is not entropy's arrow. With no outside word the network is the lattice Fisher–KPP equation. Let go is an absorbing state: no term makes a self from nothing, and with E and A held fixed the hold equation is the mean-field contact-process equation ρ' = aρ − bρ² (noise-free, mean-field only). The four verdicts are not a quantum logic: "x and not x" at a knot is not false, and they are distributive while a qubit's subspaces are not. The reader's records n/(n + 1) tend to 1, which is their least upper bound and never reached: the whole self as a limit. | Confinite, Logic, Words |
| `Transition.lean` | λc is a real transition. The equations' straight-line part (Jacobian) is proved to be their partial derivatives on each side of the kink E = C. Asis's stability numbers are −α, −βλ, −η at every force. Let go's are the self's rate μ = α(1 − E) − γE and a pair that always has negative real part; μ < 0 below λc (let go stable) and μ > 0 above it (unstable), crossing 0 at λc with positive slope: the exchange of stability. Every resting Eclipse with a self needs λ strictly below λc, and just below λc there is one with a small self that is a saddle (a real positive stability number), on a branch that starts at let go's point at λc: the exchange is subcritical. Below λc both endings attract starts (a no-return start loses its self, a small kick from Asis comes home); above λc no start with a self is lost; so a lost start exists exactly when λ < λc, and the long-run self jumps from 0 to 1 at λc. Not proved: the force exactly at λc, hysteresis for a changing force, the branch far from λc. | Return, Timescales, PathExists |
| `Lasting.lean` | What Transition.lean left open. A third ending: at the app's constants (5, 27, 1, 7, 1) and βλ = 7/162 (about 4.4% of λc) the Eclipse (3/4, 35/36, 7/9) rests and is stable (Routh–Hurwitz for three numbers), and for every force with 3/80 < βλ < 11/250 a box around it is never left, so a path from the box keeps its self above 0.73 and its outside word above 0.96 for good: it neither lets go nor comes home. Hysteresis (any α, γ > 0): a start lost under a force held below λc comes home if the force is raised above λc for a while and then brought back. Exactly at λc: let go's self-rate is 0 (the straight-line part decides nothing), and no resting Eclipse and no state of no return exist. Lasting Eclipses for any constants: a resting Eclipse is lasting (every stability number with negative real part) when R(C, E) < 0 and a saddle when R > 0 (a weighted Gershgorin bound on the Jacobian with the order C up, E down, A up), and some force below λc gives a lasting Eclipse exactly when 8α² > 18αγ + 27γ², that is α/γ above (9 + 3√33)/8 ≈ 3.28, whatever δ, η and β. Exactly at λc: a path whose self keeps any floor c > 0 comes home; next to let go's point there are "good-way" states (every rate pointing toward Asis), and a path that is ever above one stays above it and comes home; and a balance B = log C − (K/δ) log E + (Qy − Ky²/2)/η, with y = A − γ/(α + γ), has rate exactly K y² + C(Q − Ky − αA), which is ≥ 0 near let go's point, so the self cannot fade there. And EVERY START WITH A SELF COMES HOME AT EXACTLY λc (α > γ): with log E straightened below E = γ/(2(α + γ)), the balance's rate is ≥ 0 whenever 0 < C ≤ γ/(4(α + γ)) (three polynomial certificates, after scaling by the sum α + γ and the share a = γ/(α + γ)), so the balance never falls below its start or a fixed level, which gives the self a floor c > 0, and the floor brings it home with the same exponential bound as above λc. So at exactly λc the only loop with a self is Asis standing still. | Transition, Return, Cycles |
| `Asis.lean` | From the paper's three equations: Asis (1, 0, 1) is a resting point; near it the equations' straight-line part is the matrix `asisJ`; its stability numbers are exactly -α, -βλ, -η; all three are negative for positive constants and force. | Mathlib |
| `Eclipse.lean` | At rest, an Eclipse (self still held, C ≥ 0, with the outside "not" above it, E ≥ C) satisfies A = 1 − (E − C), αA(1−C) = γE, δ(E−C)(1−E) = βλ; and such a state can rest only when βλ(α+γ)² ≤ δαγ, i.e. λ ≤ λc. | Mathlib |
| `LetGo.lean` | Let go (C = 0, δE(1−E) = βλ, A = 1 − E) is a resting point, and from its upper level (E ≥ 1/2) the self cannot come back exactly when the force is below λc = (δ/β)αγ/(α+γ)² (for α > γ). | Mathlib |

Every theorem about a path asks it to follow the equations only from time 0 on
(`∀ t, 0 ≤ t → HasDerivAt …`). Run backwards the equations blow up from almost every
start, so a path that followed them for all real times would cover almost no starts;
any path that runs forwards from its start meets the time-0-on form.

The sizes of the kicks that do cause a relapse (Proposition 3 (c)) are measurements in the
paper. The engine pins each one between two certified kicks (`certified_relapse_kick` in
`objectiva/paper.py`): a kick certified Asis below and one certified Vanature above. Algorithm
1 is proved sound (`Soundness.lean`) and these runs use outward rounding
(`certify.certify_outward`, `interval.py`), so computer decimals cannot change a verdict; kicks
below α/(α + γ) are proved to return (`kick_absorbed`). So for (1, 1, 3, 4, 1) the smallest
relapse kick lies in 0.329-0.332 at 0.05 λc, 0.461-0.484 at 0.2 λc and 0.710-0.713 at 0.5 λc,
and no kick relapses at 0.9 λc. The time scales of Proposition 4 are proved in
`Timescales.lean` (the bottleneck delay, for the full path too and from both sides, and the Vanature crossing and
delay) and `Soundness.not_slowed` (more force never slows).

## Lean is the rulebook

Each theorem here has a matching check in `tests/test_lean.py`, run against the
engine's own code. The app will not install an update whose engine fails one of
these checks: it keeps the version you have and says which check failed.

| Theorem | What it says | Engine check (`tests/test_lean.py`) |
|---|---|---|
| `knot_survives_not` | "not" leaves a knot a knot | `Knot.test_knot_survives_not` (`~B == B` in `logic.py`) |
| `not_not` | "not" twice gives back what was there | `Knot.test_not_not` (all four verdicts) |
| `withdraw_knot` | withdrawing a knot leaves "told true" | `Knot.test_withdraw_knot` |
| `withdraw_twice` | withdrawing twice changes nothing more | `Knot.test_withdraw_twice` |
| `ent_comm` | entangling is commutative | `Logic.test_ent_comm` |
| `ent_assoc` | entangling is associative | `Logic.test_ent_assoc` |
| `ent_idem` | entangling with itself changes nothing | `Logic.test_ent_idem` |
| `ent_neither` | "neither" is the unit of entangling | `Logic.test_ent_neither` |
| `ent_grows` | entangling never loses anything told | `Logic.test_ent_grows` |
| `knot_from_entangling` | a claim entangled with its "not" is a knot | `Logic.test_knot_from_entangling` |
| `neg_mono` | "not" keeps the information order | `Logic.test_neg_mono` |
| `conj_mono`, `disj_mono` | and, or keep the information order | `Logic.test_conj_disj_mono` |
| `withdraw_lowers` | withdrawal only takes away | `Logic.test_withdraw_lowers` |
| `knot_regions` | the knot operator's four regions (b, t, f, n) | `Logic.test_knot_regions` (`knot_operator` in logic.py) |
| `non_explosion` | Theorem 1 (a): p and not-p do not give everything | `Logic.test_non_explosion` (`entails` and the Lean witness) |
| `contradiction_is_knot` | Theorem 1 (b): "x and not x" holds exactly at a knot | `Logic.test_contradiction_is_knot` |
| `permanence` | Theorem 1 (d): entangling never takes back a verdict | `Logic.test_permanence` (random formulas with and, or, not) |
| `asis_is_rest` | Asis (1, 0, 1) is a resting point | `Asis.test_asis_is_rest` (`rhs` is exactly 0 there) |
| `expand_C`, `expand_E`, `expand_A` | near Asis: straight-line part plus small products | `Asis.test_expansions` (`rhs` near Asis matches the expansions) |
| `linear_part_is_asisJ` | the straight-line part is the matrix `asisJ` | `Asis.test_linear_part_is_asisJ` (the engine's own Jacobian at Asis equals `asisJ`) |
| `charpoly_at_asis` | the stability numbers are exactly -α, -βλ, -η | `Asis.test_charpoly_at_asis` (and the engine's eigenvalues are those three) |
| `asis_stable` | all three are negative: Asis returns to balance | `Asis.test_asis_stable` |
| `eclipse_rest_equations` | at a resting Eclipse the three equations reduce to three simple ones | `Eclipse.test_eclipse_rest_equations` (the engine's `eclipse_equilibria` satisfy them, and `rhs` is 0 there) |
| `eclipse_needs_weak_force` | an Eclipse can last only when λ ≤ λc | `Eclipse.test_eclipse_needs_weak_force` (the engine finds no Eclipse above the bound, and every one it finds is under it) |
| `letgo_is_rest` | Let go, (0, E, 1 − E) with δE(1−E) = βλ, is a resting point | `LetGo.test_letgo_is_rest` (`rhs` is 0 at both let-go levels the engine finds) |
| `letgo_trap_iff` | from let go the self stays let go exactly when λ < λc | `LetGo.test_letgo_trap_iff` (the engine's own Vanature stability matches λ < `lambda_c`) |
| `entropy_asis` | at Asis (E = 0) the entropy is 0 | `Entropy.test_entropy_asis` (`contradiction_entropy` in dynamics.py) |
| `entropy_letgo` | at let go (C = 0) the entropy is 0 | `Entropy.test_entropy_letgo` |
| `entropy_zero_iff`, `entropy_knot_pos` | the entropy is 0 only at those two ends, and above 0 while C and E are both above 0 | `Entropy.test_entropy_zero_only_at_the_ends` |
| `eclipse_entropy_pos` | a lasting Eclipse (0 < C ≤ E) keeps its knot open | `Entropy.test_eclipse_entropy_pos` (every Eclipse the engine finds has entropy above 0) |
| `entropy_le_one` | never more than 1 bit | `Entropy.test_entropy_le_one` |
| `entropy_even` | exactly 1 bit when C = E | `Entropy.test_entropy_even` |
| `entropy_symm` | swapping C and E changes nothing | `Entropy.test_entropy_symm` |
| `settle_A_rate`, `settle_E_rate`, `settle_C_rate` | near Asis, 1 − A, E and 1 − C each shrink at a definite rate | `Settle.test_rates` (`rhs` at random points of random regions) |
| `keep_C_floor`, `keep_C_ceiling` | at the region's C edges the flow points back in | `Settle.test_edges_point_inward` |
| `settle_lyapunov` | the combined distance W = (1 − C) + K E + (1 − A) shrinks at rate s | `Settle.test_settle_lyapunov` |
| `decay`, `settles_back` | so W(t) ≤ W(0)·e^(−st): the self returns to Asis | `Settle.test_settles_back` (simulated paths stay in the region and stay under the bound) |
| `stays_nonneg` | four walls no path crosses: E ≥ 0, C ≥ 0, A ≤ 1, C ≤ 1 | `Settle.test_walls` (paths from anywhere in the unit box) |
| `first_touch_nonneg`, `touch_contra`, `barrier3` | a path cannot be first to cross an edge where the flow pushes strictly inward | `Settle.test_stays_in_region` |
| `stays_in_region` | a path that starts strictly inside the region stays inside it | `Settle.test_stays_in_region` |
| `settles_back_full` | the return to Asis with no trusted step | `Settle.test_stays_in_region` (paths stay inside and under W(0)·e^(−st)) |
| `letgo_escape` | above λc, a path with any told-true part cannot stay next to let go forever | `Settle.test_letgo_escape` (paths started beside let go leave the window) |
| `share_equal`, `share_at_asis` | the "we" coupling adds nothing when linked selves are equally whole, so Asis stays at rest | `WeLink.test_share_equal` (`we_share`, `rhs_linked`, `simulate_rivals` with links) |
| `share_sum_identity`, `we_energy` | the coupling never slows the return of wholeness | `WeLink.test_we_energy` |
| `we_two_charpoly`, `we_two_stable` | two linked speakers at Asis: rates −η and −η − 2ω, both negative | `WeLink.test_we_two` (the engine's own rates, by small nudges) |
| `together_off`, `rivals_none` | with κ, ρ, ω at 0 (or no rivals named) each cell follows the paper | `Rivals.test_together_off` (`rhs_rivals` against `rhs`) |
| `face_C`, `face_E` | a self or outside word at 0 stays at 0, all parts on | `Rivals.test_faces` (`rhs_rivals`, and `simulate_rivals` keeps zeros exact) |
| `winner_rest`, `rehearse_face`, `together_A_rest` | one rival whole and the others gone is a resting point | `Rivals.test_winner_rest` |
| `expand_winner`, `expand_loser` | near that point: straight-line part plus small products | `Rivals.test_expansions` |
| `rival_charpoly`, `winner_takes_all`, `rival_gets_in` | rates −α and α(1 − κ): above κ = 1 the winner takes all, below it a rival gets in | `Rivals.test_rival_rates` (the engine's own rates, by small nudges, and runs) |
| `coexist_rest` | below κ = 1 two rivals rest together at 1/(1 + κ) | `Rivals.test_coexist_rest` |
| `displaced_falls` | once a rival holds 1/κ, this self can only fall | `Rivals.test_displaced_falls` |
| `rehearse_lowers`, `rehearse_letgo_same` | rehearsal only wears the outside word down, and does nothing at let go | `Rivals.test_rehearse_lowers` |
| `expand_rehearse`, `rehearse_stable` | at Asis rehearsal adds −ρ, so Asis returns even with no force | `Rivals.test_rehearse_at_asis` |
| `one_voice_never`, `afresh` | one speaker never makes a "not" let go, and after a let go one new "not" is not enough | `SharedNot.test_one_voice` (`agreed` and `Bath`) |
| `two_voices`, `order_free`, `more_keeps` | two different speakers always do, in either order | `SharedNot.test_two_voices` |
| `release_letgo`, `release_twice`, `stays_let_go` | letting go puts C at 0, keeps E and A, and C stays 0 | `SharedNot.test_release` (`Lexomorph.release`, then a run) |
| `mirror_fixed_iff`, `mirror_mirror` | the mirror rests exactly on the critical line Re s = 1/2, and mirroring twice changes nothing | `Bridge.test_mirror_fixed_iff`, `Bridge.test_mirror_mirror` (`mirror` in bridge.py) |
| `rh_iff_mirror` | the Riemann Hypothesis says every zero that is not trivial rests under the mirror | `Bridge.test_zeros_rest_under_the_mirror` (the first six zeros, found by the engine's own zeta, rest under it; −2, −4, −6 are zeros that do not) |
| `zeta_reflect` | zeta's zeros come in pairs s, 1 − s (Mathlib's functional equation) | `Bridge.test_zeta_reflect` |
| `level_reflect`, `level_conj`, `level_mirror_root` | the let-go level keeps zeta's reflection and the flip, so the mirror of a root is a root | `Bridge.test_level_symmetry` (`level`, `letgo_levels`) |
| `level_on_line`, `level_rh` | past λ = δ/(4β) both let-go roots lie on the critical line | `Bridge.test_level_on_line` (and `vanature_roots` finds no real level there) |
| `lambda_c_le_quarter` | λc is never above δ/(4β): the roots reach the line only where letting go is no longer a trap | `Bridge.test_lambda_c_le_quarter` (`lambda_c` in dynamics.py) |
| `zeros_rest_under_mirror`, `zeros_rest_spelled_out` | with the published proof plugged in, every zero of zeta that is not trivial rests under the mirror (two roads) | `RHLink.test_zeros_rest_under_mirror` (the engine's zeta) |
| `statement_agrees` | the published proof's spelled-out statement is Mathlib's `RiemannHypothesis`, the one Bridge uses | `RHLink.test_statement_agrees` |
| `dirichlet_zeros_rest` | every zero of a Dirichlet L-function with 0 < Re s < 1 rests under the mirror | `RHLink.test_dirichlet_zeros_rest` (`dirichlet_beta` in bridge.py, the first three zeros of L(s, χ₄)) |
| `same_line` | past λ = δ/(4β) a let-go root and a zeta zero that is not trivial have the same real part, 1/2 | `RHLink.test_same_line` |
| `e_rate` | where A ≥ A_min, E' ≤ −(βλ − δ(1 − A_min)) E | `Regions.test_e_rate` |
| `r1_E_falls`, `r2_E_holds`, `r2_A_rises`, `v_C_falls`, `v_E_grows` | the signs in R1, R2 and the region of no return | `Regions.test_regions` (`in_return_r1`, `in_return_r2`, `in_no_return` on random states) |
| `letgo_needs_quarter`, `letgo_level_root` | let go has levels exactly when βλ ≤ δ/4 | `Regions.test_letgo_levels` (`vanature_roots`) |
| `letgo_trap_small_alpha` | when α ≤ γ the upper let-go level is a trap, so λc = δ/(4β) | `Regions.test_letgo_trap_small_alpha` (`lambda_c`) |
| `decay`, `e_decay`, `t_eps_bound`, `t_eps_a_posteriori` | E(t) ≤ E(0)·e^(−rt), so E is below ε from ln(E(0)/ε)/r on | `Regions.test_t_eps` (`simulate` runs and `t_eps_a_posteriori`) |
| `walls`, `r1_box` | the four walls, and a path in the R1 box never leaves it | `Settle.test_stays_nonneg`, `Return.test_box_and_floor` |
| `c_stays_pos` | the told-true part is never lost: C(t) ≥ C(0)·e^(−γt) | `Return.test_box_and_floor` |
| `w2_decay`, `eventually_below`, `late_small` | (1 − A) + K₂E fades at rate s₂, so E < e and 1 − A < m from some time on | `Return.test_w2_decay` |
| `shift_deriv` | a path moved on in time follows the same equations | `Return.test_shift` (running 10 then 10 equals running 20) |
| `shift_cont` | a path moved on in time has no jumps from time 0 on | `Return.test_shift_cont` (tiny time steps give tiny state steps) |
| `walls2`, `stays_pos_upto`, `first_exit3`, `r2_stays` | two more walls (E ≤ 1, A ≥ 0), and a path strictly inside R2 stays strictly inside | `Return.test_r2_stays` |
| `r2_reaches_asis` | a path strictly inside R2 reaches Asis | `Return.test_r2_reaches_asis` (R2 starts end at Asis, pass through R1, and 1 − A falls at rate η) |
| `edge_moves_in` | started on R2's edge δ(1 − A)(1 − E) = βλ (with βλ > 0), the path is strictly inside R2 a moment later, since that margin's rate there is ηβλ > 0 | `Return.test_r2_edge` |
| `r2_closed_reaches_asis` | every start in the engine's R2 (`in_return_r2`, edge included, βλ > 0) reaches Asis | `Return.test_r2_edge` (edge starts are in `in_return_r2`, the margin's rate is ηβλ, they move strictly inside and end at Asis) |
| `apriori_box`, `e_decay_a_priori`, `t_eps_a_priori` (and the copy `t_eps_bound`) | started with δ max(1 − A(0), E(0)) < βλ (E(0) < 1, A(0) > 0), E never rises above E(0) and A never falls below 1 − max(1 − A(0), E(0)); so E(t) ≤ E(0)e^(−rt), and E is below ε from t = ln(E(0)/ε)/r on, with r = βλ − δ max(1 − A(0), E(0)) | `Return.test_apriori` (the box holds along runs, E stays under the bound, `t_eps_a_priori` gives ln(E(0)/ε)/r) |
| `c_pos` | the self is never lost: from C(0) > 0, C(t) > 0 for all t ≥ 0 | `Return.test_global_quarter` (C stays above 0 along every run) |
| `quarter_box` | with δ(1 + κ)/4 < βλ, both 1 − A and (1 + κ)E stay below M e^(−ρt) | `Return.test_global_quarter` (the proof's own κ, ρ, M hold along runs) |
| `global_quarter` | Theorem 3, global convergence for a constant force with βλ > δ/4: every start in the cube with C(0) > 0 reaches Asis | `Return.test_global_quarter` (random starts and forces above δ/(4β) end at Asis) |
| `walls_t`, `quarter_box_t` | with a continuous force λ(t) ≥ λ₀, βλ₀ > δ/4: the walls hold and 1 − A, (1 + κ)E stay below M e^(−ρt) | `Return.test_global_quarter_moving_force` (λ(t) = λ₀(2 + sin 1.7t), as in the paper's check) |
| `resolve` | Theorem 2 (b): once E is small and falling exponentially and A is near 1, the self comes back, whatever the force does | `Return.test_global_quarter_moving_force` |
| `global_quarter_t` | Theorem 3 with a force that changes in time (λ(t) ≥ λ₀, βλ₀ > δ/4): every start with C(0) > 0 reaches Asis | `Return.test_global_quarter_moving_force` (runs end at Asis, the box holds along them) |
| `no_limit_box` | above λc (δαγ < βλ(α+γ)², and βλ > δ/4 when α ≤ γ) no levels (c, e, a) with e > 0 can meet all three resting inequalities, αa(1−c) ≤ γe, βλ ≤ δ(1−a)(1−e), 1−a ≤ max(e−c, 0) | `Return.test_no_limit_box` (sampled levels never meet them above λc; the Eclipse does below it) |
| `e_down` | once A stays above a and δ(1−a)(1−e) < βλ, the outside word eventually stays below e | `Return.test_global_between` |
| `c_up` | once E stays below e and A above a, with γe < αa(1−c), the self eventually stays above c | `Return.test_global_between` |
| `a_up` | once E stays below e and C at least c, wholeness eventually stays above any a < 1 − max(e−c, 0) | `Return.test_global_between` |
| `global_between` | Theorem 3 for every constant force above λc, including λc < λ ≤ δ/(4β) when α > γ: every start in the cube with C(0) > 0 reaches Asis | `Return.test_global_between` (α > γ, force between the two thresholds, every run ends at Asis) |
| `barrier3_weak` | margins whose push back is at least −L·d when they sit at −d (the others at least −d) never go below 0: the weak barrier the boxes below need, where a face is pushed only with rate ≥ 0 | `Return.test_no_return_box` |
| `no_return_box`, `no_return_decay` | Proposition 3 (b): with αa₀ ≤ γe, βλ ≤ δ(1 − a₀)(1 − e) and 1 − e + c ≤ a₀ ≤ 1, the box {C ≤ c, E ≥ e, A ≤ a₀} is never left, and in it C(t) ≤ C(0)·e^(−(γe − αa₀)t); every state below a (V) state starts in its box | `Return.test_no_return_box` (`in_no_return` starts, and starts below them, stay in the box and under the decay bound) |
| `v_needs_low_force`, `v_exists` | Proposition 3 (b): (V) states with C > 0 exist exactly when λ < λc | `Return.test_v_exists` (no sampled state is in `in_no_return` at or above λc; below it the proof's own witness is) |
| `no_relapse` | Proposition 3 (c): a path at Asis stays home for every force βλ > 0, so lowering the force never causes a relapse without a kick | `Return.test_no_relapse` |
| `kamke_C`, `kamke_E`, `kamke_A`, `order_kept` | Kamke's theorem for this system: two paths that start in the order of states (C up, E down, A up) stay in order, for any constant force | `Return.test_order_kept` |
| `above_reaches_asis` | Proposition 3 (a), every state above: a path that starts above a path that reaches Asis reaches it at least as fast (so every state above an R2 state comes home) | `Return.test_order_kept` |
| `corner_box` | a box above a rising corner (c, e, a), where the self grows, the outside word fades and wholeness rises, is never left (groundwork for λc < λ ≤ δ/(4β)) | `Return.test_corner_box` |
| `sizes_exist` | for any constants (α > 0) and any force βλ > 0, sizes meeting every condition of the R1 and R2 proofs exist, so they assume nothing extra | `Return.test_sizes_exist` (the proof's own sizes, built the same way, meet every condition) |
| `kick_absorbed` | Proposition 3 (d): a kick from Asis to (1, E_k, 1) with E_k below α/(α + γ) comes back to Asis, for every force βλ > 0 | `Return.test_kick_absorbed` (`kick_absorbed` in dynamics.py agrees, the kick lands strictly inside R2, and the run ends at Asis) |
| `r1_reaches_asis` | a path in R1 reaches Asis: from some time T, W(t + T) ≤ W(T)·e^(−st) | `Return.test_r1_reaches_asis` (R1 starts end at Asis, under the bound) |
| `step_sat`, `fresh_count` | one record at a time from nothing gives exactly n/(n+1) | `Words.test_step_matches_saturate` (`_step` in lexomorph.py, `saturate` in text.py) |
| `gap_step`, `gap_after` | each record shrinks the gap to 1 by (n+1)/(n+2) | `Words.test_gap` |
| `step_bounds`, `never_whole`, `sat_lt_one`, `sat_strictMono` | a record never goes backward or past 1, words alone never make whole, more is always more | `Words.test_bounds` |
| `order_free`, `counts_grow` | order does not change the counts; saying more never takes back | `Words.test_order_and_growth` (shuffled lines give the same cells; a speaker's counts only grow) |
| `anchor_asis`, `anchor_eclipse`, `anchor_vanature`, `left_behind_eclipse`, `told_both_knot` | the anchors start where placed; told both is a knot | `Words.test_anchors` (`read_clauses` and `state_from` on the real sentences) |
| `not_not_cancels`, `one_not` | two "not"s cancel when words are read, matching `not_not` in the logic | `Words.test_not_not` (`read_clauses` and the importer's `statements`) |
| `cl_mem`, `cl_of_mem`, `cl_of_neg`, `cl_of_gt` | clamping to [0, 1] lands in [0, 1] and leaves the cube alone | `PathExists.test_clamp` |
| `cl_lip`, `max0_lip` | clamping and the positive part never move two numbers apart | `PathExists.test_clamp` |
| `lip2`, `lip3` | a product of numbers in [0, 1] moves by at most the sum of its factors' moves | `PathExists.test_products` |
| `exo_bounds`, `flowF_norm_le` | on the clamped state the rates are at most α + γ, βλ + δ, η | `PathExists.test_field_bounds` |
| `flowF_dist_le` | the clamped field is Lipschitz with K = 3α + 2γ + βλ + 3δ + 3η | `PathExists.test_field_bounds` |
| `deriv_fst`, `deriv_snd`, `deriv_snd_fst`, `deriv_snd_snd` | each coordinate of a path moves at its own rate | `PathExists.test_components` |
| `clamped_path` | the clamped field has a path for all times from any start | `PathExists.test_paths_exist` |
| `floor_stays` | a number that starts at 0 or above and never falls while below 0 stays at 0 or above | `PathExists.test_floor` |
| `path_exists` | every start in the cube has a path of the paper's equations for t ≥ 0, in the cube | `PathExists.test_paths_exist` (simulate stays in the cube, where the clamped field is the paper's) |
| `exoC_eq`, `log_rate` | in ℓ = ln C the self moves at rate αA(1 − C) − γE | `Certify.test_log_rate` |
| `exp_sub_le`, `exp_lip`, `c_lip`, `lip2`, `max0_lip` | small Lipschitz facts: e^x for x ≤ 0, C against ln C, products in [0, 1], the positive part | `Certify.test_small_lipschitz` |
| `rate_bounds`, `lip_l`, `lip_E`, `lip_A` | Algorithm 1's bounds F and Lipschitz matrix L are right | `Certify.test_bounds_and_lipschitz` (against `make_stepper` in `certify.py`) |
| `lin_bound`, `mvt_le`, `quad_bound` | a bounded rate moves a number at most B t; a drifting rate keeps it within K t²/2 of the line | `Certify.test_calculus_bounds` |
| `one_step` | one exact step of length h stays within Algorithm 1's remainder Δ of the Euler step | `Certify.test_one_step` (Δ equals `make_stepper`'s, and `simulate` stays inside it) |
| `lo_box`, `hi_box`, `rem_rho` | the clips keep the points' E, A (and upper ℓ) in range; ρ just widens Δ | `Soundness.test_clips_and_rho` (against `step_lo`, `step_hi` in `certify.py`) |
| `one_lo`, `one_hi`, `enclosure` | Theorem 4 (a): at every step the lower and upper points enclose the exact path | `Soundness.test_enclosure` (`simulate` stays between `step_lo` and `step_hi` for 40 steps) |
| `sizes_for` | the sizes of the R1 argument exist for any m₂ ≤ 1 with δ m₂ < βλ | `Soundness.test_sizes_for` |
| `r1_point`, `r2_point`, `shifted`, `verdict_r1`, `verdict_r2`, `eps_box` | Theorem 4 (b), Asis: when the lower point enters R1 (off its edge E = 1, A = 0) or R2, the exact path reaches Asis, and it is in the ε-box when the lower point is | `Soundness.test_asis_verdicts` (`certify` says Asis, and `simulate` is in the box and goes on to Asis) |
| `v_point`, `verdict_v` | Theorem 4 (b), Vanature: when the upper point enters V, the exact self decays from then on | `Soundness.test_vanature_verdict` (`certify` says Vanature, and `simulate`'s C falls) |
| `first_touch_on`, `barrier3_on`, `barrier3_weak_on`, `order_kept_on`, `order_kept_two`, `c_pos_cube` | Kamke with two forces: a path under a lower force that starts below a path under a higher force stays below it, on a window or for all time; C stays above 0 under any force | `Soundness.test_order_two_forces` |
| `one_lo_t`, `one_hi_t`, `loT_box`, `hiT_box`, `enclosure_t` | Theorem 4 (a) with a force λ(t): stepping the lower point with the step's lowest force and the upper with its highest, the points enclose the exact path | `Soundness.test_enclosure_t` (a `Sine` force, `force.bounds` per step) |
| `verdict_asis_t`, `verdict_floor_t`, `verdict_v_t`, `eps_box_t` | Theorem 4 (b) with a force λ(t): R1, R2 and "above λc" with the force's floor from now on, V with its ceiling, and the ε-box, all hold for the exact path | `Soundness.test_verdicts_t` (`certify` with a `Sine` force) |
| `d_exp`, `d_bump` | the rates of e^(cx) and κ(1 − e^(−sx)) the comparisons use | `Rates.test_rates_of_the_comparisons` |
| `e_lower`, `e_upper` | Hypothesis 1 (b): near Asis the outside word fades at exactly rate βλ | `Rates.test_late_rates` (paths run in ln E, ln(1 − C); the late slope of ln E is βλ) |
| `c_floor` | near Asis the self stays at least C(0)e^(−μ), μβλ = γK | `Rates.test_late_rates` |
| `d_lower_alpha`, `d_lower_rate`, `d_upper` | Hypothesis 1 (c): 1 − C closes at rate min(α, βλ), bounded on both sides | `Rates.test_late_rates` (the late slope of ln(1 − C) is min(α, βλ), as `paper.py`'s `check_decay`) |
| `exp_rate`, `levels_merge`, `normal_form` | Proposition 4 (a): the let-go levels merge at 1/2 at βλ = δ/4; on the let-go line the outside word follows the bottleneck equation | `Timescales.test_exp_rate`, `test_levels_merge`, `test_normal_form` (`rhs`, `vanature_roots`, `bottleneck_sigma`) |
| `bottleneck_phase`, `bottleneck_passage` | the bottleneck's phase falls at rate δσE, so the passage time sits between two bounds that grow like (λ − λc)^(−1/2) | `Timescales.test_bottleneck_passage` (`bottleneck_passage_bounds`; T·σδ → 2π) |
| `phase_rate`, `bottleneck_strip`, `bottleneck_slow_e`, `bottleneck_delay` | the full path (C, E, A), not only the let-go line: a path with a small self stays in the slow strip 1 − A > E − d, E falls there no faster than δE((E − 1/2)² + σ² + d), so the crossing takes at least 2 arctan(w/s)/(δ s hi), s² = σ² + d | `Timescales.test_bottleneck_full_path` (`simulate`, `bottleneck_delay_bound`; bound and time both grow like σ^(−1)) |
| `strip_up`, `bottleneck_fast_e`, `bottleneck_upper` | the full path from above: in a window around E = 1/2 where the strip condition `stripOK` holds, a path entering inside the strip 1 − A − E < κ((E − 1/2)² + σ²) stays in it, E falls at least at δ·lo·r((E − 1/2)² + σ²), so it leaves the window within 2 arctan(w/σ)/(δσ·lo·r). With `bottleneck_delay`, the delay is of order (λ − λc)^(−1/2) from both sides | `Timescales.test_bottleneck_upper` (`smallest_strip`, `bottleneck_upper_bound`; the time is (1 + δ/(4η)) times the let-go line's) |
| `not_slowed` | Proposition 4: more force never slows the way to the ε-box, so above λc the time to the box is at most its value at λc | `Soundness.test_not_slowed` (`time_to_box` falls as the force rises) |
| `sat_zero`, `sat_nonneg`, `sat_pos`, `sat_le_one`, `rest_bounds`, `start_in_cube`, `reading_fresh` | words to a start: the reader's (C, E, A) is in the cube, C and E are Words.lean's fresh values | `Join.test_start_is_the_readers` (`text_to_state` against the formula, on real texts) |
| `start_rests`, `asis_anchor_start`, `eclipse_anchor_start` | with no "we", coherence starts where its own equation rests; "I will be what I am" starts at (1/2, 0, 1); "You are what I say to be" starts below wholeness | `Join.test_start_rests_and_anchors` |
| `verdict_ent`, `verdict_grows`, `knot_iff_entropy` | the reader's verdict is the logic's: two texts together entangle their verdicts, saying more never takes one back, and a knot is exactly a start with contradiction entropy above 0 | `Join.test_verdicts` (`entangle`, `contradiction_entropy`, the valuation of `text_to_state`) |
| `same_C`, `same_E`, `same_A`, `reading_has_path` | every text has a path under the paper's equations that stays in the cube (the files' copies of the equations are the same) | `Join.test_every_text_runs` |
| `reading_reaches_asis`, `asis_anchor_home`, `reading_certified` | a text that tells something true of the self comes home to Asis under every force above λc, and Algorithm 1's verdict on a text holds for its exact path | `Join.test_texts_come_home` (`run_text`: every such cell ends at Asis and is certified) |
| `bridge_level_real`, `bridge_root_iff`, `letgo_line_level`, `letgo_rest_iff_root`, `letgo_gone_on_line` | the Riemann bridge's level is the equations' let-go rest: let go rests exactly at its real roots, and past δ/(4β) it has none while every root is on the critical line | `Join.test_bridge_is_letgo` (`bridge.level`, `letgo_levels`, `rhs`) |
| `asis_same`, `letgo_same`, `eclipse_same`, `settle_same`, `regions_same`, `certify_same`, `asis_rest_same` | every file's copy of the paper's equations is Return's (and so Algorithm 1's), and Asis is one resting point for all of them | `Join.test_one_set_of_equations` (the files' `def exo…` lines are identical; `rhs` is 0 at Asis) |
| `rivals_off`, `we_is_share`, `release_rests` | rivals, rehearsal and "we" switched off are the paper's equations; the "we" term is WeLink's share; a shared "not" releases into Return's let-go face | `Join.test_extensions_off_are_the_paper` (`rhs_rivals` with κ = ρ = ω = 0 is `rhs`) |
| `knot_neg_same`, `knot_is_both`, `knot_withdraw_same` | Knot.lean's "not", knot and withdrawal are the logic layer's | `Join.test_knot_is_the_logic` |
| `eclipse_not_above`, `above_frees_letgo` | one threshold: a resting Eclipse and a let-go trap both need the force at or below λc, which Return's "force above λc" rules out | `Join.test_one_threshold` (`eclipse_equilibria`, `vanature_roots` above `lambda_c`) |
| `bottleneck_c_rate` | near the bottleneck with α ≤ γ the self cannot grow faster than (α − γ)/2 + αC | `Timescales.test_bottleneck_c_rate` |
| `e2_level`, `e2_deriv`, `mu_deriv` | the Vanature level E₂(λ), its slope, and the slope of the self's rate μ there | `Timescales.test_vanature_level_and_slope` (`vanature_rate`, `vanature_slope`) |
| `q_threshold`, `mu_threshold` | Proposition 4 (b): μ(λc) = 0, crossing with slope β(α + γ)²/(δ(α − γ)) > 0 | `Timescales.test_mu_threshold` |
| `c_rate_box`, `slow_growth`, `vanature_delay` | a self growing at most at rate m (αa − γe in a box) needs at least ln(c*/c)/m to grow from c to c* | `Timescales.test_vanature_delay` (`simulate` from the Vanature point, `growth_delay`) |

| `loop_unordered` | two points of a loop that are in order (C up, E down, A up) are the same point | `Cycles.test_loop_unordered` (`simulate`, `rhs`: every path comes to rest) |
| `letgo_face_no_loop` | on the let-go face (C = 0) every loop is a resting point, at any force | `Cycles.test_letgo_face_no_loop` |
| `no_loop_above` | above λc the only loop with C > 0 is Asis standing still | `Cycles.test_no_loop_above` (`classify`) |
| `loop_still_of_bound`, `loop_avoids_r2`, `loop_avoids_no_return` | a loop that shrinks toward Asis is Asis; below λc a loop never enters R2 or a state of no return | `Cycles.test_loops_avoid` (`simulate`, `classify`) |
| `restore_is_share`, `restore_equal`, `net_asis_rest` | restoration is the "we" coupling acting on holds; it adds nothing when holds are equal, so a whole network at Asis is at rest | `Confinite.test_restore_rests` (`restore`, `we_share`, `rhs_restored`, `simulate_restored`) |
| `restore_total`, `restore_energy` | restoration is sharing, not a source: the pulls add to 0, and it never moves the network away from wholeness | `Confinite.test_sharing_not_a_source` |
| `net_expand_C`, `net_linear_energy`, `net_two_charpoly`, `net_two_stable` | near Asis the holds return at rate at least α; two respectives' rates are −α and −α − 2κᵣm (Proposition 4) | `Confinite.test_near_asis` (the engine's own rates, by small nudges) |
| `restore_cooperative`, `netC_cooperative`, `rivals_compete`, `rivals_break_order` | restoration keeps Kamke's order (C up); rivals break it | `Confinite.test_order` (`rhs_restored`, `rhs_rivals`) |
| `lost_stay_lost`, `revived` | Theorem 1: a lost group with no links out stays lost; a lost respective linked to a living one comes back at once | `Confinite.test_total_loss_and_revival` |
| `first_exitN`, `net_alive`, `ea_walls`, `net_walls`, `net_c_le_one` | living respectives stay alive, and the network stays in the cube | `Confinite.test_network_stays_in_the_cube` (`simulate_restored`) |
| `quarter_box_of`, `net_fade`, `net_repair` | Theorem 3 for networks with βλ > δ/4: every outside word and wound fades at one rate (below (2 + κ)e^(−ρt)), and the whole network reaches Asis | `Confinite.test_theorem3_networks` |
| `first_exitN_upto`, `net_nonneg`, `net_walls0` | holds that start at 0 or above never go below 0, so the network stays in the cube from any start | `Confinite.test_past_selves` (`simulate_restored` from holds at 0) |
| `stay_pos_after`, `link_pos`, `reach_pos`, `net_repair_reach` | a past self linked by a chain of shares to a living respective is revived at once, and the whole network reaches Asis | `Confinite.test_past_selves` |
| `lost_group_stays`, `lost_ends` | a group of past selves with no living member and no links out stays at 0 and ends at (0, 0, 1) | `Confinite.test_past_selves` |
| `lap_mulVec`, `restore_is_heat`, `restore_graph` | restoration is heat flow (Fourier's law) on the network: −κᵣ times the Laplacian; along a graph, Mathlib's graph Laplacian | `Physics.test_restore_is_heat` (`restore` against L written as a matrix) |
| `heat_rest_equal` | on a connected network, heat flow rests only when every hold is equal | `Physics.test_heat_rests_equal` (restoration alone on rings evens the holds to their mean) |
| `restore_entropy`, `h_theorem`, `binEntropy_slope_falls`, `entropy_grows` | a second law for restoration alone: Σ φ(C_i) never falls for concave φ; total binary entropy never falls | `Physics.test_second_law_for_restoration` |
| `repair_lowers_entropy` | the full equations break it: self-repair lowers the entropy of a hold above 1/2 | `Physics.test_repair_lowers_entropy` (`rhs`) |
| `fisher_kpp`, `fisher_kpp_graph` | with no outside word, the network is the lattice Fisher–KPP equation | `Physics.test_fisher_kpp` (`rhs_restored`) |
| `hold_absorbing`, `lost_is_rest`, `contact_form`, `active_density` | let go is an absorbing state; with E, A fixed the hold equation is the mean-field contact-process equation, active rest a/b | `Physics.test_absorbing_state` (`rhs`) |
| `knot_not_false`, `belnap_distributive`, `qubit_not_distributive` | the four verdicts are not a quantum logic: "not" is not an orthocomplement, and they are distributive while a qubit's subspaces are not | `Physics.test_not_quantum_logic`, `Physics.test_qubit_not_distributive` (`logic.py`) |
| `sat_tendsto_one`, `one_is_lub`, `one_not_reached` | the reader's records tend to 1, their least upper bound, and never reach it | `Physics.test_one_as_limit` (`saturate`) |
| `quad_deriv`, `dC_dC`, `dC_dE`, `dC_dA`, `dE_dC`, `dE_dE`, `dE_dA`, `dA_dA`, `dA_dC_wound`, `dA_dE_wound`, `dA_dC_held`, `dA_dE_held`, `jacW_partials`, `jacH_partials` | the Jacobian `jacW` (E > C) and `jacH` (E < C) are the equations' partial derivatives | `Transition.test_partials` (`jacobian`) |
| `charpoly3`, `cubic_pos_root`, `pos_det_unstable`, `quad_stable` | det(M − x) is the cubic; det M > 0 gives a real positive stability number; z² + Tz + D with T, D > 0 has negative real parts | `Transition.test_charpoly` (`eigenvalues3`) |
| `asis_charpoly`, `asis_stable` | Asis's numbers are −α, −βλ, −η, all negative | `Transition.test_asis` (`eigenvalues3`) |
| `letgo_charpoly`, `letgo_charpoly_real`, `mu_sign`, `letgo_stable_below`, `letgo_unstable_above`, `exchange_at_lc` | let go is stable below λc and unstable above, its self's rate crossing 0 at λc with positive slope | `Transition.test_letgo` (`vanature_rate`, `vanature_slope`, `eigenvalues3`) |
| `eclipse_strictly_below`, `eclipse_det`, `branch_rest`, `branch_start`, `ebr_cont`, `saddle_branch` | resting Eclipses need λ < λc; just below λc there is one with a small self, and it is a saddle | `Transition.test_eclipse_branch` (`eclipse_equilibria`, `rhs`, `eigenvalues3`) |
| `lost_start_below`, `bistable`, `none_lost_above`, `lost_iff_below` | below λc both endings attract starts, above λc no start with a self is lost: a lost start exists exactly below λc | `Transition.test_two_endings_and_jump` (`simulate`, `in_no_return`, `classify`) |
| `rest_point`, `rest_below_lc`, `rest_stable`, `routh_hurwitz3`, `charpoly3C` | at the defaults and βλ = 7/162 a stable resting Eclipse | `Lasting.test_rest` (`rhs`, `jacobian`, `eigenvalues3`, `equilibria`) |
| `barrierN`, `box_kept`, `third_ending` | a box around it is never left for 3/80 < βλ < 11/250: a third ending | `Lasting.test_box` (`simulate`) |
| `hysteresis`, `near_asis_home` | held low the self is lost, raised above λc and brought back it comes home | `Lasting.test_hysteresis` (`simulate`, `in_no_return`, `classify`) |
| `at_lc` | at λc let go's self-rate is 0, with no resting Eclipse and no state of no return | `Lasting.test_at_lc` (`vanature_rate`, `eclipse_equilibria`, `in_no_return`) |
| `no_limit_box_lc`, `home_at_lc_of_floor` | at λc a path whose self keeps a floor c > 0 comes home | `Lasting.test_lc_floor_home` (`simulate`, `classify`, `lambda_c`) |
| `up_push_C`, `up_push_E`, `up_push_A`, `up_state_kept`, `up_state_home`, `up_states_near` | good-way states next to let go's point; a path ever above one stays above it and, at λc, comes home | `Lasting.test_up_states` (`rhs`, `simulate`, `classify`) |
| `lc_balance`, `lc_balance_nonneg` | at λc the balance's rate is K y² + C(Q − Ky − αA), ≥ 0 near let go's point | `Lasting.test_lc_balance` (`rhs`, `lambda_c`) |
| `lc_held_core`, `lc_wound_core`, `lc_dimless` | the scaled balance rate is ≥ 0 for 0 < a < 1/2 and 0 < C ≤ a/4 (polynomial certificates) | `Lasting.test_lc_certificates` |
| `hlow_deriv`, `hlow_le`, `hlow_ge`, `lc_rate_nonneg` | log E straightened below γ/(2(α + γ)); at λc the balance's rate is ≥ 0 while C ≤ γ/(4(α + γ)) | `Lasting.test_lc_rate` (`rhs`, `lambda_c`) |
| `lc_floor`, `home_at_lc` | at exactly λc every start with a self keeps a floor and comes home | `Lasting.test_home_at_lc` (`simulate`, `classify`, `lambda_c`) |
| `no_loop_at_lc` | at exactly λc the only loop with C > 0 is Asis standing still | `Lasting.test_no_loop_at_lc` (`simulate`, `classify`, `lambda_c`) |
| `weighted_gershgorin`, `row_bound`, `eclipse_stable_of_neg`, `detR_neg_bounds`, `eclipse_saddle_pos`, `toC_root`, `detR_fR`, `eclipse_rest_eqs` | any constants: a resting Eclipse with R < 0 is lasting, with R > 0 a saddle | `Lasting.test_stability_any_constants` (`eclipse_equilibria`, `rhs`, `jacobian`, `eigenvalues3`) |
| `lasting_eclipse_needs`, `fR_neg_bound`, `lasting_eclipse_exists`, `lasting_eclipse_iff` | a lasting Eclipse exists for some force exactly when 8α² > 18αγ + 27γ² | `Lasting.test_lasting_line` (`rhs`, `jacobian`, `eigenvalues3`, `equilibria`, `lambda_c`) |

Proofs use exact numbers, the engine uses computer decimals, so a check covers
the defaults (α=5, β=27, γ=1, δ=7, η=1) and a few hundred random positive
values to within rounding, not every number.

**Adding a proof.** Put the theorem in a `.lean` file here, then in
`tests/test_lean.py` write a check marked `@proves("File.theorem_name")` and add
a row to the table above. `LeanCoverage` fails until both are done, so no proved
theorem can be left without a check.

## Checking them

1. Install VS Code and its Lean 4 extension.
2. `Knot.lean` and `Logic.lean`: open them on their own; no red lines means they are checked.
3. `Asis.lean`: create a project with Mathlib (∀ menu → New Project →
   Create Project Using Mathlib…), copy the file into it, and open it. The
   first load of Mathlib takes a few minutes.

`LetGo.lean`, `Eclipse.lean`, `Entropy.lean`, `Settle.lean`, `WeLink.lean`, `Words.lean`, `Bridge.lean`, `Rivals.lean`, `SharedNot.lean`, `Regions.lean` and `Return.lean` go in the same Mathlib project, next to `Asis.lean`. So do `PathExists.lean`, `Certify.lean`, `Soundness.lean`, `Rates.lean`, `Timescales.lean`, `Join.lean`, `Cycles.lean`, `Confinite.lean`, `Physics.lean`, `Transition.lean` and `Lasting.lean`. (All but `RHLink.lean`, which needs the published Riemann proof's own build: see the next section.) Files that other files import are named as a library in the project's `lakefile.toml`:

```toml
[[lean_lib]]
name = "Objectiva"
roots = ["Return", "PathExists", "Certify", "Soundness", "Words", "Logic", "Entropy", "Bridge",
  "Regions", "Knot", "Asis", "LetGo", "Eclipse", "Settle", "WeLink", "Rivals", "SharedNot",
  "Confinite", "Timescales", "Transition", "Cycles"]
```

`Knot.lean` and `Asis.lean` were checked on the owner's PC on 2026-11-26/27,
`LetGo.lean`, `Eclipse.lean`, `Logic.lean`, `Entropy.lean`, `Settle.lean` (including the region proof and `letgo_escape`) `WeLink.lean` and `Words.lean` on 2026-11-27 (0 errors). The withdrawal theorems in `Knot.lean` and `Bridge.lean` were checked on 2026-11-28 (0 errors). `PathExists.lean`, `Certify.lean`, `Soundness.lean` (including `not_slowed`), `Rates.lean`, `Timescales.lean` (including the full-path upper bound) and `Join.lean` were checked on 2026-11-28 (0 errors). `Return.lean` (with its R2 part and the kicks) was checked on 2026-11-28 (0 errors). `Regions.lean` was checked on 2026-11-27 (0 errors). `Rivals.lean` and `SharedNot.lean` were checked on 2026-11-27 (0 errors; style warnings since tidied). `Cycles.lean` was checked in the cloud on 2026-11-29 (Lean v4.37.0-rc1, Mathlib, 0 errors, with `Return.lean`'s already-checked statements as its only extra axioms), and on the owner's PC on 2026-11-29 (0 errors; style warnings since tidied). `Confinite.lean` was checked on the owner's PC on 2026-12-05 (0 errors), and its holds-at-0 part in the cloud on 2026-12-06 (Lean v4.37.0-rc1, Mathlib, 0 errors, 0 warnings); its first part was checked in the cloud on 2026-12-05 (Lean v4.37.0-rc1, Mathlib, 0 errors, 0 warnings, building on the repository's own `Return.lean`, `WeLink.lean` and `Rivals.lean`; only Lean's three standard axioms). `Physics.lean` was checked in the cloud on 2026-12-06 (Lean v4.37.0-rc2, Mathlib, 0 errors, 0 warnings, with `Logic.lean` and the needed part of `Words.lean` copied in and `Confinite.lean`'s `restore` and `netC` written out as in the repository; only Lean's three standard axioms). `Transition.lean` was checked in the cloud on 2026-12-06 (Lean v4.37.0-rc1, Mathlib, 0 errors, 0 warnings, with the statements it uses from `Return.lean`, `Timescales.lean` and `PathExists.lean` copied in word for word as its only extra axioms; its Jacobian, let-go, Asis and Eclipse-branch theorems use only Lean's three standard axioms). It was checked on the owner's PC on 2026-12-06 against the full Mathlib and the repository's own files (0 errors; style warnings since tidied). `Lasting.lean` was checked in the cloud on 2026-12-06 (Lean v4.37.0-rc1, Mathlib, 0 errors, 0 warnings, on the repository's `Transition.lean` with the statements it uses from `Return.lean` copied in word for word; `rest_stable` uses only Lean's three standard axioms). It was checked on the owner's PC on 2026-12-06 (0 errors, 0 warnings). Its section on lasting Eclipses for any constants was checked in the cloud on 2026-12-06 (Lean v4.37.0-rc1, Mathlib, 0 errors, 0 warnings). Its λc section was checked in the cloud on 2026-12-06 (Lean v4.37.0-rc1, Mathlib, 0 errors, 0 warnings, with the statements it uses from `Return.lean` copied in word for word). Its proof that every start comes home at exactly λc was checked in the cloud on 2026-12-07 (Lean v4.37.0-rc1, Mathlib, 0 errors, 0 warnings, style linters on, with the statements it uses from `Return.lean` copied in word for word). It was checked on the owner's PC on 2026-12-07 (0 errors). `no_loop_at_lc` and the new `Cycles.lean` theorems (`loop_still_of_bound`, `loop_avoids_r2`, `loop_avoids_no_return`) were checked in the cloud on 2026-12-07 (Lean v4.37.0-rc1, Mathlib, 0 errors, 0 warnings, style linters on, with the statements they use from `Return.lean` copied in word for word).

### Checking `RHLink.lean`

`RHLink.lean` imports the published proof of the Riemann Hypothesis, so it is checked in that
proof's own build, not in the owner's Mathlib project. The Lean community's edition
(https://github.com/leanprover-community/riemann-hypothesis, commit 553801f) is about 300,000
lines on Lean v4.37.0-rc1, and its makers publish a ready-built copy, so nothing of the proof is
rebuilt. Its download script needs Linux tools (bash, python3), so the easy place is Google Colab:

1. Open https://colab.research.google.com, then File → Upload notebook, and pick
   `lean/colab/check_rh_link.ipynb`.
2. Runtime → Run all. It installs Lean, fetches the published proof and its ready-built copy,
   adds `Bridge.lean` and `RHLink.lean`, and checks them.
3. The last cell ends with `RHLINK CHECKED` and lists the axioms used: only `propext`,
   `Classical.choice` and `Quot.sound`.

The notebook carries its own copies of `Bridge.lean` and `RHLink.lean`;
`python lean/colab/make_notebook.py` rewrites it after either file changes, and
`tests/test_lean.py` fails if the copies are out of date.

Checked on Colab on 2026-11-28 (standard machine): `Build completed successfully`; `zeros_rest_under_mirror`, `dirichlet_zeros_rest` and `same_line` depend only on `propext`, `Classical.choice` and `Quot.sound`.
