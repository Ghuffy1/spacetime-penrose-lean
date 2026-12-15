import JSPPenrose.MeanCore

/-! Transport of volume integrals under a dilation around an arbitrary point in an arbitrary linear frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Mean
open Twist SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 105000

local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
local notation "G" => Develop.Form SpatialPoint

variable {x y z v : E} {t r : ℝ}

variable {w k : E → ℝ} (J : E ≃L[ℝ] E)

local notation "I₀" => ContinuousLinearEquiv.refl ℝ E

lemma shifted (x : E) (ht : 0 < t) (F : E → ℝ) :
    (∫ y, F (sample I₀ x t y)) = (t^3)⁻¹ * ∫ z, F z := by
  have h := dilation_integral (fun z => F (x + z)) ht
  rw [integral_add_left_eq_self x (f := F)] at h
  exact h

lemma axes_zero (F : E → ℝ) (he : (∫ y, F y) = 0) : (∫ y, F (J y)) = 0 := by
  have hd : J.toLinearEquiv.toLinearMap.det ≠ 0 := J.toLinearEquiv.isUnit_det'.ne_zero
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E) hd
  have hj : MeasurableEmbedding J := J.toHomeomorph.measurableEmbedding
  rw [← hj.integral_map]
  change (∫ z, F z ∂Measure.map J.toLinearEquiv.toLinearMap volume) = 0
  rw [hm,integral_smul_measure,he,smul_zero]

lemma sample_zero (x : E) (ht : 0 < t) (F : E → ℝ) (he : (∫ z, F z) = 0) :
    (∫ y, F (sample J x t y)) = 0 := by
  apply axes_zero J (fun y => F (sample I₀ x t y))
  rw [shifted x ht F,he,mul_zero]

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
