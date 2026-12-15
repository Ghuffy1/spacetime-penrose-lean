import JSPPenrose.ConeRange

/-! A single smooth exterior chart carrying the metric to the standard Euclidean form. -/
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

variable [Nonempty M]

def globalChart : SmoothCoordinateChart M where
  chart := J.embedding.toOpenPartialHomeomorph J.limit
  chart_smooth := fun p _ => (J.limit_smooth p).contMDiffWithinAt
  inverse_smooth := by
    intro y hy
    have hr : y ∈ Set.range J.limit := by
      rwa [← J.embedding.toOpenPartialHomeomorph_target J.limit]
    obtain ⟨p,rfl⟩ := hr
    exact (J.inverse_smooth p _ (fun _ => J.embedding.toOpenPartialHomeomorph_left_inv _)).contMDiffWithinAt

lemma global_source : J.globalChart.chart.source = univ := rfl

lemma global_target : J.globalChart.chart.target = outside D.a := by
  change (J.embedding.toOpenPartialHomeomorph J.limit).target = _
  rw [J.embedding.toOpenPartialHomeomorph_target,J.limit_range]

lemma global_radius (p : M) : ‖J.globalChart.chart p‖ = D.R p := J.norm_limit p

theorem global_form {y : SpatialPoint} (hy : y ∈ J.globalChart.chart.target) (v w : SpatialPoint) :
    form J.globalChart D.g y v w = inner ℝ v w := by
  have he : J.developed J.globalChart =ᶠ[𝓝 y] id := by
    filter_upwards [J.globalChart.chart.open_target.mem_nhds hy] with z hz
    exact J.globalChart.chart.right_inv hz
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [J.preserves_limit J.globalChart hy v w,hd,fderiv_id]
  rfl

theorem global_push (p : M) (v w : SpatialTangent p) :
    D.g.metric.inner p v w =
      inner ℝ (push J.globalChart p v) (push J.globalChart p w) := by
  have hx : p ∈ J.globalChart.chart.source := mem_univ _
  rw [← push_metric J.globalChart D.g hx, J.global_form (J.globalChart.chart.map_source hx)]

end EuclideanEnd
end Cone
end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
