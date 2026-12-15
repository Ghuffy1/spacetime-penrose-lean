import JSPPenrose.EndStressFamily

/-! Radial inverse-square field, derivative symmetry and zero divergence outside the cutoff. -/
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

lemma force_val (hz : 3 < ‖z‖) : ‖F z‖ = ‖z‖⁻¹ ^ 2 := by
  have h := force_scale hz
  have hp : 0 < ‖z‖ := by linarith
  rw [inv_pow,← one_div,eq_div_iff (by positivity : ‖z‖ ^ 2 ≠ 0),mul_comm]
  exact h

lemma force_deriv (hz : 3 < ‖z‖) (v : E) :
    D F z v = ‖z‖⁻¹ ^ 3 • v + (-3 * ‖z‖⁻¹ ^ 5 * ⟪z,v⟫) • z := by
  have he : F = fun y => RestCorrection.weight y • y := by
    funext y
    rw [Mean.force,one_smul]
  rw [he,fderiv_fun_smul (RestCorrection.weight_smooth.differentiable (by simp) z)
    differentiableAt_fun_id,add_apply,smul_apply,fderiv_fun_id,id_apply,smulRight_apply]
  unfold RestCorrection.weight
  rw [fderiv_fun_pow 3 (coulomb_diff hz).differentiableAt,(coulomb_diff hz).fderiv,
    coulomb_value hz.le]
  simp only [smul_apply,smul_eq_mul,innerSL_apply_apply,nsmul_eq_mul]
  norm_num
  ring_nf

lemma force_symmetric (hz : 3 < ‖z‖) (v u : E) :
    ⟪D F z v,u⟫ = ⟪D F z u,v⟫ := by
  rw [force_deriv hz,force_deriv hz]
  simp only [inner_add_left,real_inner_smul_left,real_inner_comm u v]
  ring

lemma force_component (i : I₃) (z v : E) :
    D (fun y => F y i) z v = (D F z v) i := by
  let L : E →L[ℝ] ℝ := EuclideanSpace.proj i
  change D (L ∘ F) z v = _
  rw [fderiv_comp z L.differentiableAt ((Mean.force_smooth 1).differentiable (by simp) z),
    L.fderiv,comp_apply]
  rfl

lemma force_div (hz : 3 < ‖z‖) : ∑ i, (D F z (ℯ i)) i = 0 := by
  have h := radial_weight_exterior hz
  rw [divergence_rows (radial_smooth RestCorrection.weight_smooth)] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [← force_component]
  have he : (fun y => F y i) = fun y => radialVector RestCorrection.weight y i := by
    funext y
    rw [Mean.force,one_smul]
    rfl
  rw [he]
  rfl

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
