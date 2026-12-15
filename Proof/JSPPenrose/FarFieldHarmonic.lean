import JSPPenrose.FarFieldMomentum
import JSPPenrose.FarFieldCoulomb

/-! The flat trace of the Coulomb Hessian vanishes, while its individual entries decay at third order. -/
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

lemma coulomb_partial (hz : 3 < ‖z‖) (i : I₃) :
    partialDerivative i coulomb z = - F z i := by
  rw [partialDerivative,coulomb_force hz,neg_apply]
  change -⟪F z,ℯ i⟫ = _
  rw [real_inner_comm,basis_inner]

lemma coulomb_second (hz : 3 < ‖z‖) (i j : I₃) :
    partialDerivative i (partialDerivative j coulomb) z = - (D F z (ℯ i)) j := by
  have he : partialDerivative j coulomb =ᶠ[𝓝 z] -(fun y => F y j) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with y hy
    exact coulomb_partial hy j
  rw [partialDerivative,he.fderiv_eq,fderiv_neg,neg_apply,force_component]

lemma coulomb_harmonic (hz : 3 < ‖z‖) :
    ∑ i, partialDerivative i (partialDerivative i coulomb) z = 0 := by
  simp only [coulomb_second hz,Finset.sum_neg_distrib,force_div hz,neg_zero]

lemma partial_rate (i : I₃) : Rate 2 (partialDerivative i coulomb) := by
  apply (Rate.value force_decay).dominated
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (3:ℝ)] with y hy
  rw [coulomb_partial hy,norm_neg]
  exact PiLp.norm_apply_le _ _

lemma second_rate (i j : I₃) : Rate 3 (partialDerivative i (partialDerivative j coulomb)) := by
  have h : Rate 3 (D F) := by
    convert Rate.first force_decay le_rfl using 1
    norm_num
  apply h.dominated
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (3:ℝ)] with y hy
  rw [coulomb_second hy,norm_neg]
  have he : ‖ℯ i‖ = 1 := by simp [spatialDirection]
  exact (PiLp.norm_apply_le _ _).trans (by simpa only [he,mul_one] using (D F y).le_opNorm (ℯ i))

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
