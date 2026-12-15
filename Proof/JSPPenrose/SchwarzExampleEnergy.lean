import JSPPenrose.SchwarzExampleBase
import JSPPenrose.SchwarzExampleHarmonic
import JSPPenrose.TimeMomentumCost
import JSPPenrose.IntegrableConstraints

/-! Both constraint densities vanish on every component of the model. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)

variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

namespace Base
variable (B : Base X) {p : X} {y : V}

set_option synthInstance.maxHeartbeats 150000
theorem mu (p : X) : B.d.intrinsicEnergyDensity p = 0 := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨B.d.metric.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (SpatialTangent p)
  rw [SmoothInitialData.intrinsicEnergyDensity, B.scalar,
    B.d.intrinsicTrace_eq_sum _ p b,B.d.intrinsicTensorNormSq_eq_sum _ p b]
  simp [B.K]

theorem j (p : X) : B.d.intrinsicMomentumNorm p = 0 := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨B.d.metric.toRiemannianMetric⟩
  rw [SmoothInitialData.intrinsicMomentumNorm,
    B.d.intrinsicMomentumNormSq_eq_sum p (stdOrthonormalBasis ℝ (SpatialTangent p))]
  simp [zero_tensor_momentum B.K]

theorem dominant : B.d.SatisfiesDominantEnergyCondition := by
  intro p
  change B.d.intrinsicMomentumNorm p ≤ B.d.intrinsicEnergyDensity p
  rw [B.j,B.mu]

theorem integrable : B.d.HasIntegrableConstraints := by
  unfold SmoothInitialData.HasIntegrableConstraints
  rw [show B.d.intrinsicEnergyDensity = 0 from funext B.mu,
      show B.d.intrinsicMomentumNorm = 0 from funext B.j]
  exact ⟨integrable_zero _ _ _,integrable_zero _ _ _⟩

end Base

end SchwarzExample

end JSPPenrose.FixedProfileJet.ExhaustionData
