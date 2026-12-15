import JSPPenrose.TwistEndMetric

/-! Intrinsic coframes, their Euclidean chart representations and closedness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal
open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace NullAtlas
open Function
local notation "E" => SpatialPoint
local notation "Iₓ" => (𝓡∂ 3)
local notation "Iₑ" => 𝓘(ℝ,SpatialPoint)
local notation "Lin" => SpatialPoint →L[ℝ] SpatialPoint
variable {e : AsymptoticEnd X} {c b : SmoothCoordinateChart X}
  {α : ∀ x : X, SpatialTangent x →L[ℝ] SpatialPoint}
  {s t r : ℝ} {p q : X} {u v w y z : SpatialPoint}

def inChart (α : ∀ x : X, SpatialTangent x →L[ℝ] SpatialPoint)
    (c : SmoothCoordinateChart X) (y : E) : Lin :=
  (α (c.chart.symm y)).comp (c.inverseDifferential y)

structure Closed (e : AsymptoticEnd X)
    (α : ∀ x : X, SpatialTangent x →L[ℝ] SpatialPoint) : Prop where
  invertible : ∀ x, (α x).IsInvertible
  regular : ∀ c : SmoothCoordinateChart X, ∀ y ∈ c.chart.target,
    ContDiffAt ℝ ∞ (inChart α c) y
  symmetric : ∀ c : SmoothCoordinateChart X, ∀ y ∈ c.chart.target, ∀ v w,
    fderiv ℝ (inChart α c) y v w = fderiv ℝ (inChart α c) y w v
  limit : Tendsto (inChart α e.toSmoothCoordinateChart) (cocompact E)
    (𝓝 (ContinuousLinearMap.id ℝ E))

end NullAtlas

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

