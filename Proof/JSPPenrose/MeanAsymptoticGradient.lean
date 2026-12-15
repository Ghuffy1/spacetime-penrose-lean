import JSPPenrose.MeanOperator

/-! The scalar equation with the computed mass flux forces the gradient coefficient in the Euclidean end chart. -/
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

variable {m : ℝ} {w f : E → ℝ} {V U : E → E} {B : E → G}
  (S : ScalarEnd w V B m)

lemma model_size (hm : 0 < m) (hx : 3 < ‖x‖) :
    ‖x‖^2 * ‖fderiv ℝ (model m) x‖ = m := by
  have hn : 0 < ‖x‖ := by linarith
  rw [model_gradient m hx,eucl_norm,force,norm_smul,norm_smul,RestCorrection.weight,
    RestCorrection.coulomb_value hx.le,Real.norm_of_nonneg hm.le,
    Real.norm_of_nonneg (by positivity)]
  field_simp

include S in
theorem gradient (hm : 0 < m) :
    Tendsto (fun z => ‖z‖^2 * ‖fderiv ℝ w z‖) (cocompact E) (𝓝 m) := by
  obtain ⟨f,U,D⟩ := difference S
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' _ _ (derivative_small S D)
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [neighborhoods D.value,S.limit.regular,
    tendsto_norm_cocompact_atTop.eventually_gt_atTop 3] with z he hd hz
  have hh : f =ᶠ[𝓝 z] w - model m := he
  have ht : ‖z‖ ^ 2 * ‖fderiv ℝ w z‖ - m =
      ‖z‖ ^ 2 * (‖fderiv ℝ w z‖ - ‖fderiv ℝ (model m) z‖) := by
    rw [mul_sub,model_size hm hz]
  rw [ht,norm_mul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs,
    hh.fderiv_eq,fderiv_sub hd ((model_smooth m).differentiable (by simp) _)]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (sq_nonneg _)

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
