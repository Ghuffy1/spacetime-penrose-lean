import JSPPenrose.BrayExampleSphere
import JSPPenrose.BrayExampleProjection

/-! Sharp lower bound for the smooth enclosing area of the
time-symmetric mass-two Schwarzschild exterior. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "W" => EuclideanSpace ℝ (Fin 2)
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)


variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X]

namespace Base
variable (B : Base X)
variable [T2Space X]

theorem area_cut (S : SmoothClosedSurface X) (hS : S.Encloses ((I₃).boundary X)) :
    64 * Real.pi ≤ S.realArea B.d := by
  let : EMetricSpace X := B.d.metricEMetricSpace
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let c : ℝ≥0 := (4:ℝ≥0)⁻¹
  have hlip : LipschitzOnWith c B.shadow S.carrier := B.shadow_lipschitz.lipschitzOnWith
  have hbound : ENNReal.ofReal (4 * Real.pi) ≤ (c:ℝ≥0∞)^2 * S.area B.d := by
    calc
      _ ≤ GeometricMeasure.ofDimension 2 V (Metric.sphere 0 1) := Archimedes.sphere_lower
      _ ≤ GeometricMeasure.ofDimension 2 V (B.shadow '' S.carrier) :=
        measure_mono (B.shadow_covers hS)
      _ ≤ _ := by
        change _ ≤ (c:ℝ≥0∞)^2 * GeometricMeasure.ofDimension 2 X S.carrier
        simpa only [ENNReal.rpow_natCast] using GeometricMeasure.lipschitzOn_image_le 2 hlip
  have hf : S.area B.d ≠ ⊤ := (S.area_lt_top B.d).ne
  have hright : (c:ℝ≥0∞)^2 * S.area B.d ≠ ⊤ := by finiteness
  have hreal := ENNReal.toReal_mono hright hbound
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.coe_toReal, ← SmoothClosedSurface.realArea] at hreal
  norm_num [c] at hreal
  linarith only [hreal]

theorem area_lower : 64 * Real.pi ≤ B.d.minimumSmoothEnclosingArea := by
  apply le_csInf (B.d.smoothEnclosingSurfaces_nonempty.image (fun S => S.realArea B.d))
  rintro _ ⟨S,hS,rfl⟩
  exact B.area_cut S hS

end Base

end JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
