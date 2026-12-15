import JSPPenrose.ConeSeparate

/-! The global limit has a smooth local inverse and is an open embedding. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow

universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]


open SmoothInitialData FiberBundle
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable (c : SmoothCoordinateChart M) (g : SmoothInitialData M)
  {V : SpatialVectorField M} {y : SpatialPoint} {p : M}

namespace Cone
variable (D : Cone M) {δ t : ℝ}

open TopologicalSpace
variable [T2Space M]

open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3600000

namespace EuclideanEnd
variable {D} (J : EuclideanEnd D)

lemma limit_smooth (p : M) : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞ J.limit p := by
  let c := interiorSmoothCoordinateChart p
  have hp : p ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source (D.inside p)
  have h := (J.smooth c (c.chart.map_source hp)).contMDiffAt.comp p
    (c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds hp))
  apply h.congr_of_eventuallyEq
  filter_upwards [c.chart.open_source.mem_nhds hp] with x hx
  exact congrArg J.limit (c.chart.left_inv hx).symm

theorem map_nhds (p : M) : map J.limit (𝓝 p) = 𝓝 (J.limit p) := by
  let c := interiorSmoothCoordinateChart p
  have hp : p ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source (D.inside p)
  have hy := c.chart.map_source hp
  have hf := J.smooth c hy
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨L,hL⟩ := J.developed_inverse c hy
  rw [← hL] at hd
  have ht := (hf.hasStrictFDerivAt hd (by simp)).map_nhds_eq_of_equiv
  unfold developed at ht
  rw [← Filter.map_map,c.chart.symm.map_nhds_eq hy,Function.comp_apply,c.chart.left_inv hp] at ht
  exact ht

theorem embedding : Topology.IsOpenEmbedding J.limit :=
  Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨continuous_iff_continuousAt.mpr (fun x => (J.limit_smooth x).continuousAt),
      J.injective,isOpenMap_iff_nhds_le.mpr fun p => (J.map_nhds p).ge⟩

lemma inverse_smooth (p : M) (u : SpatialPoint → M) (hu : Function.LeftInverse u J.limit) :
    ContMDiffAt 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞ u (J.limit p) := by
  let c := interiorSmoothCoordinateChart p
  have hp : p ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source (D.inside p)
  have hy := c.chart.map_source hp
  have hf := J.smooth c hy
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨L,hL⟩ := J.developed_inverse c hy
  rw [← hL] at hd
  let e := hf.toOpenPartialHomeomorph (J.developed c) hd (by simp)
  have he : J.developed c (c.chart p) ∈ e.target := hf.image_mem_toOpenPartialHomeomorph_target hd (by simp)
  have hi : ContDiffAt ℝ ∞ e.symm (J.developed c (c.chart p)) :=
    hf.to_localInverse hd (by simp)
  have h0 : e.symm (J.developed c (c.chart p)) = c.chart p := hf.localInverse_apply_image hd (by simp)
  have h1 : e.symm (J.developed c (c.chart p)) ∈ c.chart.target := h0.symm ▸ hy
  rw [show J.limit p = J.developed c (c.chart p) from congrArg J.limit (c.chart.left_inv hp).symm]
  apply ((c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds h1)).comp _
    hi.contMDiffAt).congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds he] with z hz
  exact (congrArg u (e.right_inv hz)).symm.trans (hu (c.chart.symm (e.symm z)))

end EuclideanEnd
end Cone
end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
