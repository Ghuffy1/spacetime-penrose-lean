import JSPPenrose.PreparedCoupledExistence

/-! A smooth reflection of initial data reverses the extrinsic curvature and preserves the intrinsic geometry. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

structure SheetReflection (data : SmoothInitialData M) where
  map : M ≃ₜ M
  twice : ∀ x, map (map x) = x
  smooth : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ map
  metric : ∀ (x : M) (v w : SpatialTangent x),
    data.metric.inner (map x) (mfderiv (𝓡∂ 3) (𝓡∂ 3) map x v)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) map x w) = data.metric.inner x v w
  tensor : ∀ (x : M) (v w : SpatialTangent x),
    data.secondFundamentalForm (map x) (mfderiv (𝓡∂ 3) (𝓡∂ 3) map x v)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) map x w) = -data.secondFundamentalForm x v w

end JSPPenrose.FixedProfileJet
