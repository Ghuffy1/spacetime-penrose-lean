import JSPPenrose.LogarithmicTwoPointBound
import Mathlib.Tactic

/-! Compare all chart pairs simultaneously. An artificial edge can be
discarded when the same pair has a shorter coordinate chord in another chart. -/
noncomputable section
namespace JSPPenrose.ChartComparison
open Set Filter Metric
open scoped Topology NNReal

theorem finite_chart_modulus {ι E : Type*} [Finite ι] [MetricSpace E]
    (K : ι → Set E) (compact : ∀ i, IsCompact (K i)) (u : ι → E → ℝ)
    (continuous : ∀ i, ContinuousOn (u i) (K i)) (physical : ι → E → Prop)
    (B k δ : ℝ) (hB : 0 < B) (hk : 0 < k) (hδ : 0 < δ)
    (osc : ∀ i, ∀ x ∈ K i, ∀ y ∈ K i, u i x-u i y ≤ Real.log (1+B*δ)/k)
    (face : ∀ i, ∀ x ∈ K i, ∀ y ∈ K i, physical i x ∨ physical i y →
      u i x-u i y ≤ Real.log (1+B*dist x y)/k)
    (transfer : ∀ i, ∀ x ∈ K i, ∀ y ∈ K i, 0 < dist x y → dist x y < δ →
      ¬physical i x → ¬physical i y → (x ∉ interior (K i) ∨ y ∉ interior (K i)) →
      ∃ j, ∃ p ∈ K j, ∃ q ∈ K j, u j p-u j q = u i x-u i y ∧ dist p q < dist x y)
    (exclude : ∀ i, ∀ x ∈ interior (K i), ∀ y ∈ interior (K i), 0 < dist x y → dist x y < δ →
      IsLocalMax (fun z : E × E => u i z.1-u i z.2-Real.log (1+B*dist z.1 z.2)/k) (x,y) → False) :
    ∀ i, ∀ x ∈ K i, ∀ y ∈ K i, u i x-u i y ≤ Real.log (1+B*dist x y)/k := by
  classical
  let cost (r : ℝ) := Real.log (1+B*r)/k
  let defect (i : ι) (z : E × E) := u i z.1-u i z.2-cost (dist z.1 z.2)
  let values := ⋃ i, defect i '' (K i ×ˢ K i)
  have member (i : ι) {x y : E} (hx : x ∈ K i) (hy : y ∈ K i) : defect i (x,y) ∈ values :=
    mem_iUnion.mpr ⟨i,(mem_image_of_mem _ ⟨hx,hy⟩)⟩
  have continuousCost : Continuous (fun z : E × E => cost (dist z.1 z.2)) := by
    have arg : Continuous (fun z : E × E => 1+B*dist z.1 z.2) :=
      continuous_const.add (continuous_const.mul continuous_dist)
    exact (arg.log (fun z => (by positivity : 0 < 1+B*dist z.1 z.2).ne')).div_const k
  have comp : IsCompact values := by
    apply isCompact_iUnion
    intro i
    apply ((compact i).prod (compact i)).image_of_continuousOn
    have fstC : ContinuousOn (fun z : E × E => u i z.1) (K i ×ˢ K i) :=
      (continuous i).comp continuous_fst.continuousOn (fun _ hz => hz.1)
    have sndC : ContinuousOn (fun z : E × E => u i z.2) (K i ×ˢ K i) :=
      (continuous i).comp continuous_snd.continuousOn (fun _ hz => hz.2)
    exact (fstC.sub sndC).sub continuousCost.continuousOn
  have strict {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) : cost s < cost t :=
    div_lt_div_of_pos_right (Real.log_lt_log (by positivity) (by nlinarith [mul_pos hB (sub_pos.mpr hst)])) hk
  intro i x hx y hy
  by_contra! failed
  obtain ⟨v,hv,maximum⟩ := comp.exists_isMaxOn ⟨_,member i hx hy⟩ continuousOn_id
  obtain ⟨j,pair,hpair,equal⟩ := mem_iUnion.mp hv
  rcases pair with ⟨p,q⟩
  subst v
  have top (l : ι) {s t : E} (hs : s ∈ K l) (ht : t ∈ K l) :
      defect l (s,t) ≤ defect j (p,q) := isMaxOn_iff.mp maximum _ (member l hs ht)
  have pos : 0 < defect j (p,q) := (sub_pos.mpr failed).trans_le (top i hx hy)
  have dp : 0 < dist p q := by
    apply dist_pos.mpr
    rintro rfl
    simp [defect,cost] at pos
  have near : dist p q < δ := by
    by_contra! far
    have control := osc j p hpair.1 q hpair.2
    have pos' : cost (dist p q) < u j p-u j q := sub_pos.mp pos
    have arg : 1+B*δ ≤ 1+B*dist p q := by linarith only [mul_le_mul_of_nonneg_left far hB.le]
    have mono := Real.log_le_log (by positivity : 0 < 1+B*δ) arg
    exact (not_lt_of_ge (div_le_div_of_nonneg_right mono hk.le)) (pos'.trans_le control)
  have off (onFace : physical j p ∨ physical j q) : False :=
    (not_lt_of_ge (face j p hpair.1 q hpair.2 onFace)) (sub_pos.mp pos)
  by_cases both : p ∈ interior (K j) ∧ q ∈ interior (K j)
  · have localMaximum : IsLocalMax (defect j) (p,q) := by
      filter_upwards [(isOpen_interior.prod isOpen_interior).mem_nhds
        (show (p,q) ∈ interior (K j) ×ˢ interior (K j) from both)] with z hz
      exact top j (interior_subset hz.1) (interior_subset hz.2)
    exact exclude j p both.1 q both.2 dp near localMaximum
  · have edge : p ∉ interior (K j) ∨ q ∉ interior (K j) := by tauto
    obtain ⟨l,s,hs,t,ht,same,shorter⟩ := transfer j p hpair.1 q hpair.2 dp near
      (fun h => off (Or.inl h)) (fun h => off (Or.inr h)) edge
    have higher : defect j (p,q) < defect l (s,t) := by
      change u j p-u j q-cost (dist p q) < u l s-u l t-cost (dist s t)
      rw [same]
      linarith only [strict dist_nonneg shorter]
    exact (not_lt_of_ge (top l hs ht)) higher

end JSPPenrose.ChartComparison
