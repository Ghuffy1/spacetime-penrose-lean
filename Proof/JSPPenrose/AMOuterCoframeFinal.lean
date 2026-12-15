import JSPPenrose.AMOuterCoframeExistence
import JSPPenrose.AMOuterCoframeMetric
import JSPPenrose.AMOuterCoframeNormal
import JSPPenrose.AMOuterCoframeChart

/-! Closed spatial coframe and recovery of the original second fundamental form. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 105000



local notation "ι₃" => (𝓡∂ 3)
local notation "ι₁" => 𝓘(ℝ,ℝ)
local notation "∂₃" => mvfderiv (I:=𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
variable {e : AsymptoticEnd X} {L : ℝ} {y : E} {p : X}
    {ℓ : Λ} {u : ℝ} {v : E}

namespace Coframe

open scoped Develop.Instances RealInnerProductSpace
local notation "I" => SpatialIndex
local notation "𝓕" => cocompact SpatialPoint
local notation "C" => e.toSmoothCoordinateChart
local notation "D" => fderiv ℝ
variable {T : Potentials d} {t : ℝ} {w : E} {c : SmoothCoordinateChart X}

variable (F : Coframe e d)

theorem closed (hd : e.HasRequiredDecay d) : NullAtlas.Closed e F.alpha :=
  ⟨F.invertible,F.alpha_regular,F.alpha_symmetric,F.alpha_limit hd⟩

theorem curvature (v w : SpatialTangent x) :
    d.secondFundamentalForm x v w =
      ⟪∂₃ F.normal x v,F.alpha x w⟫ - ∂₃ F.time.u x v * F.beta x w := by
  rw [F.normal_deriv,F.time_deriv,← F.metric,shape_pair]

end Coframe

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
