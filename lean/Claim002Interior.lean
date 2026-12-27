import Claim002
import Return

/-! # Strictly interior subcritical starts with different limits

A supplementary consequence of the accepted two local stability
theorems, motivated by Astra:S6.5b-01. No change to Claim002 or to
the scope of the accepted four-assertion theorem. -/

namespace Claim002Interior

open Real Filter Topology

/-- An exponential bound on the sum of coordinate errors gives the
product-space limit, without any further hypothesis on the path. -/
private theorem product_tendsto_of_exp (C E A : ℝ → ℝ) (c e a B s : ℝ)
    (hB : 0 ≤ B) (hs : 0 < s)
    (h : ∀ t, 0 ≤ t →
      |C t-c| + |E t-e| + |A t-a| ≤ B * exp (-s*t)) :
    Tendsto (fun t => (C t,E t,A t)) atTop (𝓝 ((c,e,a) : ℝ × ℝ × ℝ)) := by
  have hcoord (f : ℝ → ℝ) (z : ℝ)
      (hf : ∀ t, 0 ≤ t → |f t-z| ≤ B * exp (-s*t)) : Tendsto f atTop (𝓝 z) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T,hT,hsmall⟩ := Return.eventually_below B s ε hB hs hε
    refine ⟨T,fun t ht => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hf t (hT.trans ht)) (hsmall t ht)
  have hC : Tendsto C atTop (𝓝 c) := hcoord C c (fun t ht => by
    linarith only [h t ht, abs_nonneg (E t-e), abs_nonneg (A t-a)])
  have hE : Tendsto E atTop (𝓝 e) := hcoord E e (fun t ht => by
    linarith only [h t ht, abs_nonneg (C t-c), abs_nonneg (A t-a)])
  have hA : Tendsto A atTop (𝓝 a) := hcoord A a (fun t ht => by
    linarith only [h t ht, abs_nonneg (C t-c), abs_nonneg (E t-e)])
  exact hC.prodMk_nhds (hE.prodMk_nhds hA)

/-- At every positive strictly subcritical constant force, two strictly
interior starts, neither already at its limit, have different destinations.
Both have forward solutions, and every such solution converges to the
stated rest. The same positive p serves both starts. -/
theorem interior_pair (α β γ δ η lam : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hη : 0 < η) (hlam : 0 < lam)
    (hbelow : lam < (if γ < α then (δ/β)*α*γ/(α+γ)^2 else δ/(4*β))) :
    ∃ v p : ℝ, (1/2 : ℝ) < v ∧ v < 1 ∧ δ*v*(1-v) = β*lam ∧
      (∀ u : ℝ, δ*u*(1-u) = β*lam → u ≤ v) ∧ 0 < p ∧ p < 1/2 ∧
      (∃ C E A, Claim002.ForwardPath α β γ δ η (fun _ => lam)
        (1-p) p (1-p) C E A) ∧
      (∀ C E A, Claim002.ForwardPath α β γ δ η (fun _ => lam)
        (1-p) p (1-p) C E A →
        Tendsto (fun t => (C t,E t,A t)) atTop (𝓝 ((1,0,1) : ℝ × ℝ × ℝ))) ∧
      (∃ C E A, Claim002.ForwardPath α β γ δ η (fun _ => lam)
        p v (1-v) C E A) ∧
      (∀ C E A, Claim002.ForwardPath α β γ δ η (fun _ => lam)
        p v (1-v) C E A →
        Tendsto (fun t => (C t,E t,A t)) atTop (𝓝 ((0,v,1-v) : ℝ × ℝ × ℝ))) := by
  obtain ⟨v,hv,hv1,hrest,hupper,_,_,_,rV,MV,sV,hrV,hMV,hsV,hnearV⟩ :=
    Claim002.vanature_local_exp α β γ δ η lam hα hβ hγ hδ hη hlam hbelow
  obtain ⟨_,_,_,rA,MA,sA,hrA,hMA,hsA,hnearA⟩ :=
    Claim002.asis_local_exp α β γ δ η lam hα hβ hγ hδ hη hlam
  let p := min (1/4 : ℝ) (min (rA/6) (rV/2))
  have hp : 0 < p := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hp4 : p ≤ 1/4 := min_le_left _ _
  have hp2 : p < 1/2 := by linarith
  have hpA : p ≤ rA/6 := (min_le_right _ _).trans (min_le_left _ _)
  have hpV : p ≤ rV/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hboxA : Threshold.Cube (1-p) p (1-p) :=
    ⟨by linarith,by linarith,hp.le,by linarith,by linarith,by linarith⟩
  have hboxV : Threshold.Cube p v (1-v) :=
    ⟨hp.le,by linarith,by linarith,hv1.le,by linarith,by linarith⟩
  have hdistA : |1-p-1|+|p|+|1-p-1|=3*p := by
    rw [show 1-p-1 = -p by ring, abs_neg, abs_of_pos hp]
    ring
  have hdistV : |p|+|v-v|+|1-v-(1-v)|=p := by
    simp only [abs_of_pos hp,sub_self,abs_zero,add_zero]
  have hsmallA : |1-p-1|+|p|+|1-p-1| < rA := by
    rw [hdistA]
    linarith
  have hsmallV : |p|+|v-v|+|1-v-(1-v)| < rV := by
    rw [hdistV]
    linarith
  obtain ⟨hexA,hallA⟩ := hnearA (1-p) p (1-p) hboxA hsmallA
  obtain ⟨hexV,hallV⟩ := hnearV p v (1-v) hboxV hsmallV
  refine ⟨v,p,hv,hv1,hrest,hupper,hp,hp2,hexA,?_,hexV,?_⟩
  · intro C E A hpath
    apply product_tendsto_of_exp C E A 1 0 1 (MA*(3*p)) sA
      (by positivity) hsA
    intro t ht
    simpa only [sub_zero,hdistA] using hallA C E A hpath t ht
  · intro C E A hpath
    apply product_tendsto_of_exp C E A 0 v (1-v) (MV*p) sV
      (by positivity) hsV
    intro t ht
    simpa only [sub_zero,hdistV] using hallV C E A hpath t ht

end Claim002Interior
