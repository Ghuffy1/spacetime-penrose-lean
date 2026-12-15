import JSPPenrose.AMOuterFoldField

/-! The modified tensor agrees with the old metric in a neighborhood of every point outside the tube. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace AMOuter.FoldBox

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {S : Type v} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
    {C : OpenPartialHomeomorph (ℝ × S) M} {g : M → ℝ} {D : SmoothInitialData M}
    {f : ℝ → ℝ} {r a s t : ℝ} {p : M} {b z : S} {x y w : SpatialPoint}

open NormalCollarChart
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
local notation "I₃" => (𝓡∂ 3)
local notation "I₂" => (𝓡 2)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "P₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)
local notation "E₃" => 𝓘(ℝ,SpatialPoint)
local notation "V" => SpatialPoint
local notation "e₀" => spatialDirection 0

variable (B : FoldBox D g r C)
include B

theorem field_tail (H : FoldProfile r a f) (hp : p ∈ C.target) (ht : a ≤ |g p|) :
    B.field f p = D.metric.inner p := by
  have hs := B.chart_cover hp
  rw [B.field_chart H _ hs,← RestCorrection.transported_metric (B.localChart _) D hs]
  unfold CoordinateInitialData.form
  simp only [Function.comp_apply,retime,setTime,shift,B.chart_value _ hs,H.tail _ ht,
    sub_self,zero_smul,add_zero]

theorem field_glue [CompactSpace S] (H : FoldProfile r a f) (hp : p ∉ C.target) :
    ∀ᶠ y in 𝓝 p, B.field f y = D.metric.inner y := by
  let K := Icc (-a) a ×ˢ (univ : Set S)
  have hs : K ⊆ C.source := by
    rw [B.source]
    exact prod_mono (Icc_subset_Ioo (neg_lt_neg H.small) H.small) (Subset.refl _)
  have hc : IsCompact (C '' K) :=
    (isCompact_Icc.prod isCompact_univ).image_of_continuousOn (C.continuousOn.mono hs)
  have ho : p ∈ (C '' K)ᶜ := by
    rintro ⟨z,hz,rfl⟩
    exact hp (C.map_source (hs hz))
  filter_upwards [hc.isClosed.isOpen_compl.eventually_mem ho] with y hy
  by_cases h : y ∈ C.target
  · apply B.field_tail H h
    by_contra! he
    rw [B.time_eq h] at he
    exact hy ⟨C.symm y,⟨(abs_le.mp he.le),trivial⟩,C.right_inv h⟩
  · rw [field,if_neg h]

theorem field_smooth [CompactSpace S] (H : FoldProfile r a f) :
    ContMDiff I₃ ((I₃).prod 𝓘(ℝ,V →L[ℝ] V →L[ℝ] ℝ)) ∞
      (fun p => TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ) p (B.field f p)) := by
  intro q
  by_cases h : q ∈ C.target
  · have hs := B.chart_cover h
    apply (RestCorrection.transported_smooth _ _ (B.field_smooth_chart H _) hs).congr_of_eventuallyEq
    filter_upwards [(B.localChart _).chart.open_source.eventually_mem hs] with y hy
    simp only [B.field_chart H _ hy]
  · apply (D.metric.contMDiff q).congr_of_eventuallyEq
    filter_upwards [B.field_glue H h] with y hy
    simp only [hy]

end AMOuter.FoldBox
end JSPPenrose.FixedProfileJet.ExhaustionData
