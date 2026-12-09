import Return
import NetHome
import Kink

/-!
# Wedge decay: a Grönwall bound for the largest of several quantities

A fourth piece of the long build toward "no loops below λc".

The area-shrinking argument follows the three faces of a small parallelogram carried along
by the flow (weighted, and multiplied by the Dulac weight e^ψ). `Shrink.area_shrinks` bounds
how fast the *largest* face can grow, by a rate r(t). This file turns such a bound into a
bound on all faces for all time (`max_gronwall`): if, whenever a quantity is the largest in
size, w·w' ≤ r(t)·w², then every quantity stays within K e^(G(t) − G(0)), where G' = r and K
bounds them at the start. With r below a negative number on average over a period (which
`Kink.kink_time_small` gives, the kink costing only a short time), the faces shrink to 0.

The proof is a barrier: each of the 2n margins M(t) ∓ wᵢ(t), with
M(t) = (K + ε) e^(G(t) − G(0) + εt), stays above 0 (`NetHome.barrierF`), and ε → 0.
`max_gronwall_on` is the same bound on a window [0, t₁] (time is run through
σ(t) = t₁(1 − e^(−t)), which never leaves the window), and `integral_le_period` bounds what a
losing periodic rate can gain from time 0 to any later time.
-/

namespace Wedge

open Return Real Filter Topology Set

/-- **Grönwall for the largest of several quantities.** Let w₀, …, wₙ₋₁ have rates for t ≥ 0,
start at most K in size, and suppose that at every time, for each i whose |wᵢ| is the largest,
wᵢ·wᵢ' ≤ r(t)·wᵢ². If G has rate r, then |wᵢ(t)| ≤ K e^(G(t) − G(0)) for all i and t ≥ 0. -/
theorem max_gronwall {n : ℕ} (w w' : Fin n → ℝ → ℝ) (r G : ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hw : ∀ i t, 0 ≤ t → HasDerivAt (w i) (w' i t) t)
    (hG : ∀ t, 0 ≤ t → HasDerivAt G (r t) t)
    (h0 : ∀ i, |w i 0| ≤ K)
    (hpush : ∀ t, 0 ≤ t → ∀ i, (∀ j, |w j t| ≤ |w i t|) → w i t * w' i t ≤ r t * w i t ^ 2)
    (t₁ : ℝ) (ht₁ : 0 ≤ t₁) : ∀ i, |w i t₁| ≤ K * exp (G t₁ - G 0) := by
  -- For each ε > 0, every |wᵢ| stays strictly below M_ε.
  have key : ∀ ε, 0 < ε → ∀ i, |w i t₁| < (K + ε) * exp (G t₁ - G 0 + ε * t₁) := by
    intro ε hε
    set M : ℝ → ℝ := fun t => (K + ε) * exp (G t - G 0 + ε * t) with hM
    have hMpos : ∀ t, 0 < M t := fun t => mul_pos (by linarith) (exp_pos _)
    have hMd : ∀ t, 0 ≤ t → HasDerivAt M (M t * (r t + ε)) t := by
      intro t ht
      have h1 : HasDerivAt (fun t => G t - G 0 + ε * t) (r t + ε * 1) t :=
        ((hG t ht).sub_const (G 0)).add ((hasDerivAt_id t).const_mul ε)
      rw [mul_one] at h1
      have h2 := (h1.exp).const_mul (K + ε)
      convert h2 using 1
      simp only [hM]
      ring
    -- the 2n margins M ∓ wᵢ
    have hb := NetHome.barrierF (ι := Fin n × Bool)
      (fun ib t => M t - (bif ib.2 then w ib.1 t else -w ib.1 t))
      (fun ib t => M t * (r t + ε) - (bif ib.2 then w' ib.1 t else -w' ib.1 t))
      (fun ib t ht => by
        rcases ib with ⟨i, b⟩
        cases b
        · exact (hMd t ht).sub (hw i t ht).neg
        · exact (hMd t ht).sub (hw i t ht))
      (fun ib => by
        rcases ib with ⟨i, b⟩
        have hM0 : M 0 = K + ε := by simp [hM]
        obtain ⟨b1, b2⟩ := abs_le.1 (h0 i)
        cases b
        · change 0 < M 0 - -w i 0
          linarith
        · change 0 < M 0 - w i 0
          linarith)
      (fun t ht hall ib hz => by
        rcases ib with ⟨i, b⟩
        have hle : ∀ j, |w j t| ≤ M t := by
          intro j
          have a1 : 0 ≤ M t - w j t := hall (j, true)
          have a2 : 0 ≤ M t - -w j t := hall (j, false)
          rw [abs_le]
          constructor <;> linarith
        have hMt := hMpos t
        cases b
        · change M t - -w i t = 0 at hz
          change 0 < M t * (r t + ε) - -w' i t
          have hwi : w i t = -M t := by linarith
          have hmax : ∀ j, |w j t| ≤ |w i t| := by
            intro j
            rw [hwi, abs_neg, abs_of_pos hMt]
            exact hle j
          have hp := hpush t ht i hmax
          rw [hwi] at hp
          have h3 : -(r t * M t) ≤ w' i t := by nlinarith
          nlinarith
        · change M t - w i t = 0 at hz
          change 0 < M t * (r t + ε) - w' i t
          have hwi : w i t = M t := by linarith
          have hmax : ∀ j, |w j t| ≤ |w i t| := by
            intro j
            rw [hwi, abs_of_pos hMt]
            exact hle j
          have hp := hpush t ht i hmax
          rw [hwi] at hp
          have h3 : w' i t ≤ r t * M t := by nlinarith
          nlinarith)
      t₁ ht₁
    intro i
    have a1 : 0 < M t₁ - w i t₁ := hb (i, true)
    have a2 : 0 < M t₁ - -w i t₁ := hb (i, false)
    rw [abs_lt]
    constructor <;> linarith
  intro i
  have hlim : Tendsto (fun ε => (K + ε) * exp (G t₁ - G 0 + ε * t₁)) (𝓝[>] 0)
      (𝓝 (K * exp (G t₁ - G 0))) := by
    have hc : Continuous (fun ε => (K + ε) * exp (G t₁ - G 0 + ε * t₁)) := by fun_prop
    have := hc.tendsto 0
    simp only [add_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => (key ε hε i).le)

/-- **Grönwall for the largest quantity, on a window.** As `max_gronwall`, but every
hypothesis is only needed for 0 ≤ t ≤ t₁. (Run time through σ(t) = t₁(1 − e^(−t)), which never
leaves [0, t₁), then let t grow.) -/
theorem max_gronwall_on {n : ℕ} (w w' : Fin n → ℝ → ℝ) (r G : ℝ → ℝ) (K t₁ : ℝ) (hK : 0 ≤ K)
    (ht₁ : 0 < t₁)
    (hw : ∀ i t, 0 ≤ t → t ≤ t₁ → HasDerivAt (w i) (w' i t) t)
    (hG : ∀ t, 0 ≤ t → t ≤ t₁ → HasDerivAt G (r t) t)
    (h0 : ∀ i, |w i 0| ≤ K)
    (hpush : ∀ t, 0 ≤ t → t ≤ t₁ → ∀ i, (∀ j, |w j t| ≤ |w i t|) →
      w i t * w' i t ≤ r t * w i t ^ 2) :
    ∀ i, |w i t₁| ≤ K * exp (G t₁ - G 0) := by
  set σ : ℝ → ℝ := fun t => t₁ * (1 - exp (-t)) with hσ
  have hσd : ∀ t, HasDerivAt σ (t₁ * exp (-t)) t := by
    intro t
    have h := (((hasDerivAt_neg t).exp).const_sub 1).const_mul t₁
    convert h using 1
    ring
  have hσr : ∀ t, 0 ≤ t → 0 ≤ σ t ∧ σ t < t₁ := by
    intro t ht
    have h1 : 0 < exp (-t) := exp_pos _
    have h2 : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
    simp only [hσ]
    constructor <;> nlinarith
  have hσ0 : σ 0 = 0 := by simp [hσ]
  have main := max_gronwall (fun i t => w i (σ t)) (fun i t => w' i (σ t) * (t₁ * exp (-t)))
    (fun t => r (σ t) * (t₁ * exp (-t))) (fun t => G (σ t)) K hK
    (fun i t ht => (hw i (σ t) (hσr t ht).1 (hσr t ht).2.le).comp t (hσd t))
    (fun t ht => (hG (σ t) (hσr t ht).1 (hσr t ht).2.le).comp t (hσd t))
    (fun i => by simpa only [hσ0] using h0 i)
    (fun t ht i hmax => by
      have h := hpush (σ t) (hσr t ht).1 (hσr t ht).2.le i hmax
      have hc : 0 < t₁ * exp (-t) := mul_pos ht₁ (exp_pos _)
      have := mul_le_mul_of_nonneg_left h hc.le
      change w i (σ t) * (w' i (σ t) * (t₁ * exp (-t)))
        ≤ r (σ t) * (t₁ * exp (-t)) * w i (σ t) ^ 2
      linarith)
  -- every s in [0, t₁) is σ t for some t ≥ 0
  have hbelow : ∀ i, ∀ s ∈ Ico 0 t₁, |w i s| ≤ K * exp (G s - G 0) := by
    intro i s hs
    have hpos : 0 < 1 - s / t₁ := by
      rw [sub_pos, div_lt_one ht₁]
      exact hs.2
    have hle : 1 - s / t₁ ≤ 1 := by
      have : 0 ≤ s / t₁ := div_nonneg hs.1 ht₁.le
      linarith
    have ht : 0 ≤ -log (1 - s / t₁) := neg_nonneg.2 (log_nonpos hpos.le hle)
    have hσs : σ (-log (1 - s / t₁)) = s := by
      simp only [hσ, neg_neg, exp_log hpos]
      field_simp
      ring
    have := main (-log (1 - s / t₁)) ht i
    simp only [hσs, hσ0] at this
    exact this
  intro i
  have hcw : ContinuousWithinAt (fun s => |w i s|) (Ico 0 t₁) t₁ :=
    ((hw i t₁ ht₁.le le_rfl).continuousAt.abs).continuousWithinAt
  have hGc := (hG t₁ ht₁.le le_rfl).continuousAt
  have hcg : ContinuousWithinAt (fun s => K * exp (G s - G 0)) (Ico 0 t₁) t₁ :=
    (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp (f := fun s => G s - G 0)
      (hGc.sub continuousAt_const))).continuousWithinAt
  have hcl : t₁ ∈ closure (Ico 0 t₁) := by
    rw [closure_Ico ht₁.ne]
    exact ⟨ht₁.le, le_rfl⟩
  exact ContinuousWithinAt.closure_le hcl hcw hcg (hbelow i)

/-- A continuous periodic rate integrates to n times its integral over one period. -/
theorem integral_periods (ρ : ℝ → ℝ) (P : ℝ) (hc : Continuous ρ) (hp : Function.Periodic ρ P)
    (n : ℕ) : ∫ t in (0 : ℝ)..(n * P), ρ t = n * ∫ t in (0 : ℝ)..P, ρ t := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (k * P))
      (hc.intervalIntegrable (μ := MeasureTheory.volume) (k * P) (k * P + P))
    have hsh := hp.intervalIntegral_add_eq (k * P) 0
    rw [zero_add] at hsh
    push_cast
    rw [add_mul, one_mul, ← hadd, ih, hsh]
    ring

/-- A continuous periodic rate at most R ≥ 0, losing over each period, gains at most R P from
time 0 to any later time. -/
theorem integral_le_period (ρ : ℝ → ℝ) (P R : ℝ) (hP : 0 < P) (hc : Continuous ρ)
    (hp : Function.Periodic ρ P) (hR : ∀ t, ρ t ≤ R) (hR0 : 0 ≤ R)
    (hneg : ∫ t in (0 : ℝ)..P, ρ t ≤ 0) (t : ℝ) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, ρ s ≤ R * P := by
  set n := ⌊t / P⌋₊ with hn
  have hn1 : (n : ℝ) * P ≤ t := by
    have := Nat.floor_le (div_nonneg ht hP.le)
    rw [← hn] at this
    rwa [le_div_iff₀ hP] at this
  have hn2 : t < ((n : ℝ) + 1) * P := by
    have := Nat.lt_floor_add_one (t / P)
    rw [← hn] at this
    rwa [div_lt_iff₀ hP] at this
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (n * P))
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (n * P) t)
  rw [← hadd, integral_periods ρ P hc hp n]
  have h1 : (n : ℝ) * ∫ s in (0 : ℝ)..P, ρ s ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hneg
  have h2 : ∫ s in (n * P : ℝ)..t, ρ s ≤ ∫ s in (n * P : ℝ)..t, R :=
    intervalIntegral.integral_mono_on hn1 (hc.intervalIntegrable _ _) intervalIntegrable_const
      (fun s _ => hR s)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  nlinarith

/-- **A rate budget for one period.** For a loop with a self that is not a resting point, at
the app's constants and 0 ≤ λ < 1: for any cost R ≥ 0 near the kink and any gain ε₀ > 0 away
from it, there are r > 0 and a continuous periodic rate ρ that is at least −ε₀ everywhere, at
least R wherever |E − C| ≤ r, and still integrates to at most −ε₀P/2 over a period: the loop
spends so little time near the kink that the gain elsewhere wins. -/
theorem rate_budget (lam P : ℝ) (C E A : ℝ → ℝ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC 5 1 (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE 1 7 lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA 1 (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (hP : 0 < P) (hpC : Function.Periodic C P) (hpE : Function.Periodic E P)
    (hpA : Function.Periodic A P) (hCpos : ∀ t, 0 < C t)
    (hmove : ∃ t s, C t ≠ C s ∨ E t ≠ E s ∨ A t ≠ A s) (R ε₀ : ℝ) (hR : 0 ≤ R) (hε₀ : 0 < ε₀) :
    ∃ r, 0 < r ∧ ∃ ρ : ℝ → ℝ, Continuous ρ ∧ Function.Periodic ρ P ∧ (∀ t, -ε₀ ≤ ρ t) ∧
      (∀ t, ρ t ≤ R) ∧ (∀ t, |E t - C t| ≤ r → R ≤ ρ t) ∧
      ∫ t in (0 : ℝ)..P, ρ t ≤ -(ε₀ * P / 2) := by
  have hRε : 0 < R + ε₀ := by linarith
  set δ := ε₀ * P / (2 * (R + ε₀)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨r', hr', hvol⟩ := Kink.kink_time_small lam P C E A hl0 hl1 hC hE hA hE0 hE10 hC0
    hC10 hA00 hA10 hP hpC hpE hpA hCpos hmove δ hδ0
  have hCc : Continuous C := Heading.loop_cont C _ P hP hpC hC
  have hEc : Continuous E := Heading.loop_cont E _ P hP hpE hE
  set χ : ℝ → ℝ := fun t => max 0 (min 1 (2 - 2 * |E t - C t| / r')) with hχ
  have hχc : Continuous χ := by
    simp only [hχ]
    fun_prop
  have hχ0 : ∀ t, 0 ≤ χ t := fun t => le_max_left _ _
  have hχ1 : ∀ t, χ t ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
  set ρ : ℝ → ℝ := fun t => -ε₀ + (R + ε₀) * χ t with hρ
  refine ⟨r' / 2, by positivity, ρ, by simp only [hρ]; fun_prop, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    simp only [hρ, hχ, hpC t, hpE t]
  · intro t
    simp only [hρ]
    nlinarith [hχ0 t]
  · intro t
    simp only [hρ]
    nlinarith [hχ1 t]
  · intro t ht
    have h1 : 1 ≤ 2 - 2 * |E t - C t| / r' := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hr']
      linarith
    have : χ t = 1 := by
      simp only [hχ]
      rw [min_eq_left h1, max_eq_right zero_le_one]
    simp only [hρ, this]
    linarith
  · -- the time near the kink costs at most (R + ε₀) δ = ε₀P/2
    set S := {t ∈ Icc 0 P | |E t - C t| ≤ r'} with hS
    have hSm : MeasurableSet S :=
      (isClosed_Icc.inter (isClosed_le (by fun_prop : Continuous fun t => |E t - C t|)
        continuous_const)).measurableSet
    have hle : ∀ t ∈ Ioc 0 P, χ t ≤ S.indicator (fun _ => (1 : ℝ)) t := by
      intro t ht
      by_cases hts : |E t - C t| ≤ r'
      · rw [indicator_of_mem (show t ∈ S from ⟨Ioc_subset_Icc_self ht, hts⟩)]
        exact hχ1 t
      · rw [indicator_of_notMem (show t ∉ S from fun h => hts h.2)]
        have h2 : 2 - 2 * |E t - C t| / r' ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ hr']
          linarith
        simp only [hχ]
        rw [max_eq_left (le_trans (min_le_right _ _) h2)]
    have hint : ∫ t in (0 : ℝ)..P, χ t ≤ δ := by
      rw [intervalIntegral.integral_of_le hP.le]
      calc ∫ t in Ioc 0 P, χ t
          ≤ ∫ t in Ioc 0 P, S.indicator (fun _ => (1 : ℝ)) t :=
            MeasureTheory.setIntegral_mono_on (hχc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              ((MeasureTheory.integrableOn_const (by
                rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).indicator hSm)
              measurableSet_Ioc hle
        _ = (MeasureTheory.volume (Ioc 0 P ∩ S)).toReal := by
            rw [MeasureTheory.setIntegral_indicator hSm, MeasureTheory.setIntegral_const,
              smul_eq_mul, mul_one, MeasureTheory.measureReal_def]
        _ ≤ (MeasureTheory.volume S).toReal :=
            ENNReal.toReal_mono (ne_top_of_lt hvol) (MeasureTheory.measure_mono inter_subset_right)
        _ ≤ δ := by
            have := ENNReal.toReal_lt_of_lt_ofReal hvol
            exact this.le
    have hsplit : ∫ t in (0 : ℝ)..P, ρ t = -(ε₀ * P) + (R + ε₀) * ∫ t in (0 : ℝ)..P, χ t := by
      simp only [hρ]
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hχc.intervalIntegrable 0 P).const_mul _), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, smul_eq_mul, sub_zero]
      ring
    rw [hsplit]
    have hkey : (R + ε₀) * δ = ε₀ * P / 2 := by
      rw [hδ]
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left hint hRε.le]

/-- A loop stays in the cube at every time, before 0 too (by periodicity). -/
theorem loop_cube (α β γ δ η lam P : ℝ) (C E A : ℝ → ℝ) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hβlam : 0 ≤ β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (hP : 0 < P) (hpC : Function.Periodic C P) (hpE : Function.Periodic E P)
    (hpA : Function.Periodic A P) (t : ℝ) :
    0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1 := by
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0 hC10 hA10
  have hw2 := walls2 α β γ δ η lam C E A hγ hη hβlam hC hE hA hE0 hE10 hC0 hC10 hA00 hA10
  obtain ⟨n, hn⟩ := exists_nat_gt (-t / P)
  have htn : 0 ≤ t + n * P := by
    have := (div_lt_iff₀ hP).1 hn
    linarith
  obtain ⟨a1, a2, a3, a4⟩ := hw _ htn
  obtain ⟨a5, a6⟩ := hw2 _ htn
  rw [hpC.nat_mul n t] at a2 a4
  rw [hpE.nat_mul n t] at a1 a5
  rw [hpA.nat_mul n t] at a3 a6
  exact ⟨a2, a4, a1, a5, a6, a3⟩

end Wedge
