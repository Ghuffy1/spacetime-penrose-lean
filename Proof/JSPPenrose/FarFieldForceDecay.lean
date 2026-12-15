import JSPPenrose.FarFieldForce

/-! First derivative decay of the inverse-square field with explicit constants. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Normalization
open SmoothFlow Develop ContinuousLinearMap Twist Mean RestCorrection
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 150000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
local notation "𝓕" => cocompact SpatialPoint
variable {x y z p v : E} {L t r c : ℝ}


namespace FarField
open Asymptotics EndJet
open scoped Matrix.Norms.Elementwise
variable {u w : E} {i j k : SpatialIndex}
local notation "F" => Mean.force 1
local notation "I₃" => SpatialIndex
local notation "ℯ" => spatialDirection

lemma force_bound (hz : 3 < ‖z‖) : ‖D F z‖ ≤ 4 * (‖z‖⁻¹ ^ 3) := by
  have hp : 0 < ‖z‖ := by linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [force_deriv hz]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (show 0 ≤ ‖z‖⁻¹ ^ 3 by positivity),
    norm_mul,norm_mul,norm_neg,Real.norm_of_nonneg (show 0 ≤ ‖z‖⁻¹ ^ 5 by positivity),
    Real.norm_of_nonneg (show (0:ℝ) ≤ 3 by norm_num)]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_inner_le_norm z v (𝕜:=ℝ))
      (by positivity : (0:ℝ) ≤ 3 * ‖z‖⁻¹ ^ 5)) (norm_nonneg z))) ?_
  apply le_of_eq
  field_simp
  ring

lemma force_decay : DerivativeDecay 1 2 F := by
  refine ⟨4,by norm_num,3,by norm_num,?_⟩
  intro n hn z hz
  have hp : 0 < ‖z‖ := by linarith
  interval_cases n
  · rw [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero,Real.rpow_neg hp.le,
      Real.rpow_two,force_val hz,inv_pow]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  rw [norm_iteratedFDeriv_one,Nat.cast_one,Real.rpow_neg hp.le,Real.rpow_add hp,
    Real.rpow_one,Real.rpow_two,← pow_succ,← inv_pow]
  exact force_bound hz

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
