import JSPPenrose.FullMetricIntrinsicRecovery

/-! Small products of the time coordinate and the two interpolation weights localize all large scales to the same neighborhood. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open SmoothInitialData CollarConstraint FiberBundle
open scoped Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M]

theorem positive_sublevel_of_compact {K : Set M} (hK : IsCompact K)
    (f : M → ℝ) (hf : ContinuousOn f K) (P : M → Prop)
    (hP : ∀ x ∈ K, f x ≤ 0 → ∀ᶠ y in 𝓝 x, P y) :
    ∃ δ > (0:ℝ), ∀ x ∈ K, f x < δ → P x := by
  let U := interior {x | P x}
  have hbad : IsCompact (K \ U) := hK.diff isOpen_interior
  by_cases hb : (K \ U).Nonempty
  · obtain ⟨z,hz,hz'⟩ := hbad.exists_isMinOn hb (hf.mono sdiff_subset)
    have hp : 0 < f z := by
      by_contra! hn
      exact hz.2 (mem_interior_iff_mem_nhds.mpr (hP z hz.1 hn))
    refine ⟨f z,hp,fun x hx hfx => ?_⟩
    have hu : x ∈ U := by
      by_contra hu
      exact (hz' (show x ∈ K \ U from ⟨hx,hu⟩)).not_gt hfx
    exact interior_subset hu
  refine ⟨1,one_pos,fun x hx _ => ?_⟩
  have hu : x ∈ U := by
    by_contra hu
    exact hb ⟨x,hx,hu⟩
  exact interior_subset hu

theorem blend_weight_product (c d l u scale time : ℝ)
    (ho : l < u) (hu : u < 1) (hs : 0 < scale) (ht : 0 ≤ time) :
    scale * ((fullExactBlendWeight c d scale time +
      gaussianMomentumCutoff l u (scale*time)) * time) ≤ 2 := by
  have ht' := mul_nonneg hs.le ht
  have hg : fullExactBlendWeight c d scale time * (scale*time) ≤ 1 := by
    rw [fullExactBlendWeight, mul_assoc,fullMetricBlendWeight_mul_time]
    exact (mul_le_of_le_one_left (gaussianSmoothingCutoff_range_of_nonneg ht').1
      (gaussianMomentumCutoff_range _ _ _).2).trans
      (gaussianSmoothingCutoff_range_of_nonneg ht').2
  have hk : gaussianMomentumCutoff l u (scale*time) * (scale*time) ≤ 1 := by
    rcases le_total u (scale*time) with h|h
    · rw [gaussianMomentumCutoff_eq_zero ho h,zero_mul]
      exact zero_le_one
    exact (mul_le_of_le_one_left ht' (gaussianMomentumCutoff_range _ _ _).2).trans (h.trans hu.le)
  linarith only [hg,hk]

def blendBox (K : Set M) : Set (M × ℝ × ℝ) :=
  K ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)

def blendSize (time : M → ℝ) (x : M × ℝ × ℝ) := (x.2.1 + x.2.2) * time x.1

theorem blend_control {K : Set M} (hK : IsCompact K)
    (time : M → ℝ) (ht : Continuous time) (hp : ∀ p ∈ K, 0 ≤ time p)
    (P : M × ℝ × ℝ → Prop)
    (hP : ∀ x ∈ blendBox K, blendSize time x ≤ 0 → ∀ᶠ y in 𝓝 x, P y) :
    ∃ L > (0:ℝ), ∀ c d l u scale : ℝ, l < u → u < 1 → L ≤ scale → ∀ p ∈ K,
      P (p,fullExactBlendWeight c d scale (time p),gaussianMomentumCutoff l u (scale*time p)) := by
  have hbox : IsCompact (blendBox K) := hK.prod (isCompact_Icc.prod isCompact_Icc)
  have hc : Continuous (blendSize time) := by unfold blendSize; fun_prop
  obtain ⟨δ,hδ,h⟩ := positive_sublevel_of_compact hbox _ hc.continuousOn P hP
  refine ⟨3/δ, by positivity, fun c d l u scale ho hu hs p hpk => ?_⟩
  have hs₀ : 0 < scale := (by positivity : 0 < 3/δ).trans_le hs
  apply h _ ⟨hpk,fullExactBlendWeight_range _ _ _ _,gaussianMomentumCutoff_range _ _ _⟩
  apply (mul_lt_mul_iff_right₀ hs₀).mp
  exact (blend_weight_product c d l u scale (time p) ho hu hs₀ (hp p hpk)).trans_lt
    (lt_of_lt_of_le (by norm_num : (2:ℝ) < 3) ((div_le_iff₀ hδ).mp hs))

end JSPPenrose.FixedProfileJet.ExhaustionData
