import JSPPenrose.ClassicalDivergenceHolder

/-! Local Hölder bounds are stable under finite combinations and smooth composition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes EllipticPdes.Embedding WeakRegularizedSource
open CompactFlatHessian VectorWeakChain


variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
  {f : SpatialPoint → E} {g : SpatialPoint → F}

theorem HolderAtZero.continuousAt (h : HolderAtZero f) : ContinuousAt f 0 := by
  obtain ⟨s,hs,_,_,ha,h⟩ := h
  exact (h.continuousOn ha).continuousAt hs

theorem HolderAtZero.congr (h : HolderAtZero f) {f' : SpatialPoint → E}
    (eq : f' =ᶠ[𝓝 0] f) : HolderAtZero f' := by
  obtain ⟨s,hs,C,α,ha,h⟩ := h
  refine ⟨s ∩ {x | f' x = f x},inter_mem hs eq,C,α,ha,?_⟩
  intro x hx y hy
  rw [show f' x = f x from hx.2,show f' y = f y from hy.2]
  exact h x hx.1 y hy.1

theorem HolderAtZero.pair (a : HolderAtZero f) (b : HolderAtZero g) :
    HolderAtZero (fun x => (f x,g x)) := by
  obtain ⟨s,hs,C,α,ha,hf⟩ := a
  obtain ⟨t,ht,D,β,hb,hg⟩ := b
  let U := s ∩ t ∩ ball (0 : SpatialPoint) (1/2)
  have hu : U ∈ 𝓝 (0:SpatialPoint) := inter_mem (inter_mem hs ht) (ball_mem_nhds _ (by norm_num))
  have diam : ∀ x ∈ U, ∀ y ∈ U, edist x y ≤ (1:ℝ≥0∞) := by
    intro x hx y hy
    have dx := mem_ball.mp hx.2
    have dy := mem_ball.mp hy.2
    have d : dist x y ≤ 1 := by linarith [dist_triangle_right x y (0:SpatialPoint)]
    simpa only [edist_dist, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal d
  have hf' : HolderOnWith C (min α β) f U := by
    simpa only [NNReal.one_rpow,mul_one] using
      HolderOnWith.of_le diam (hf.mono (fun _ hx => hx.1.1)) (min_le_left α β)
  have hg' : HolderOnWith D (min α β) g U := by
    simpa only [NNReal.one_rpow,mul_one] using
      HolderOnWith.of_le diam (hg.mono (fun _ hx => hx.1.2)) (min_le_right α β)
  refine ⟨U,hu,max C D,min α β,lt_min ha hb,?_⟩
  intro x hx y hy
  rw [Prod.edist_eq]
  exact max_le ((hf' x hx y hy).trans (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (le_max_left _ _)) bot_le))
    ((hg' x hx y hy).trans (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (le_max_right _ _)) bot_le))

section Smooth

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {u : SpatialPoint → X}

theorem holder_of_C1 (h : ContDiffAt ℝ 1 u 0) : HolderAtZero u := by
  obtain ⟨C,s,hs,hc⟩ := h.exists_lipschitzOnWith
  exact ⟨s,hs,C,1,zero_lt_one,holderOnWith_one.mpr hc⟩

theorem HolderAtZero.comp {v : X → Y} (hu : HolderAtZero u)
    (hv : ContDiffAt ℝ 1 v (u 0)) : HolderAtZero (v ∘ u) := by
  obtain ⟨D,t,ht,hd⟩ := hv.exists_lipschitzOnWith
  have h := hu.continuousAt.preimage_mem_nhds ht
  obtain ⟨s,hs,C,α,ha,hc⟩ := hu
  exact ⟨s ∩ u ⁻¹' t,inter_mem hs h,_,_,mul_pos zero_lt_one ha,
    (holderOnWith_one.mpr hd).comp (hc.mono inter_subset_left) (fun _ hx => hx.2)⟩

end Smooth

end JSPPenrose.FixedProfileJet.ExhaustionData
