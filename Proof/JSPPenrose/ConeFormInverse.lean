import JSPPenrose.ConeChartMaps

/-! Positive definiteness makes the source form invertible in every interior chart. -/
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


open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 120000

lemma form_symm (y u v : SpatialPoint) : form c g y u v = form c g y v u := by
  rw [form_at,form_at,g.metric.symm]

lemma form_positive (hy : y ∈ c.chart.target) {v : SpatialPoint} (hv : v ≠ 0) :
    0 < form c g y v v := by
  rw [form_at]
  apply g.metric.pos
  intro h
  exact hv (c.inverseDifferential_injective hy (by simpa using h))

lemma form_inverse (hy : y ∈ c.chart.target) : (form c g y).IsInvertible := by
  let L := form c g y
  have hi : Function.Injective L.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hn
    have hh := form_positive c g hy hn
    change L v = 0 at hv
    change 0 < L v v at hh
    rw [hv,zero_apply] at hh
    exact lt_irrefl _ hh
  have hr : Module.finrank ℝ SpatialPoint = Module.finrank ℝ (SpatialPoint →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ SpatialPoint).toLinearEquiv.finrank_eq
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), rfl⟩

end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
