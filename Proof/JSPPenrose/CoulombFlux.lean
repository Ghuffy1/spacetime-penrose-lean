import JSPPenrose.CoulombPotential
import JSPPenrose.EulerFlux

/-! Flux normalization of the Newtonian field by a smooth interior cutoff. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative


def weight (x : E) := coulomb x ^ 3

theorem weight_smooth : ContDiff ℝ ∞ weight := coulomb_smooth.pow 3

theorem radial_weight_exterior {x : E} (hx : 3 < ‖x‖) :
    spatialDivergence (radialVector weight) x = 0 := by
  have hp : 0 < ‖x‖ := by linarith
  rw [radial_divergence weight_smooth]
  unfold weight
  rw [fderiv_fun_pow 3 (coulomb_diff hx).differentiableAt,(coulomb_diff hx).fderiv]
  simp only [smul_apply,smul_eq_mul,show innerSL ℝ x x = ⟪x,x⟫ from rfl,
    real_inner_self_eq_norm_sq,coulomb_value hx.le,nsmul_eq_mul]
  norm_num
  field_simp
  ring

theorem weight_integrable : Integrable (spatialDivergence (radialVector weight)) := by
  apply (continuous_spatialDivergence ((radial_smooth weight_smooth).of_le
    (by simp))).integrable_of_hasCompactSupport
  apply (isCompact_closedBall (0:E) 3).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hx (radial_weight_exterior h)

theorem weight_flux {r : ℝ} (hr : 3 < r) :
    coordinateSphereIntegral r (radialContraction (radialVector weight)) =
      4 * Real.pi := by
  have hp : 0 < r := by linarith
  have he : coordinateSphereIntegral r (radialContraction (radialVector weight)) =
      coordinateSphereIntegral r (fun _ => r⁻¹ ^ 3 * r) := by
    unfold coordinateSphereIntegral
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    have hz := norm_coordinateSpherePoint hp.le x
    rw [radial_value _ _ (hz.symm ▸ hp),weight,coulomb_value (hz.symm ▸ hr.le),hz]
  rw [he,coordinateSphereIntegral_const]
  field_simp

theorem weight_total : (∫ x, spatialDivergence (radialVector weight) x) = 4 * Real.pi := by
  apply tendsto_nhds_unique (whole_space_flux (radial_smooth weight_smooth) weight_integrable)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (3:ℝ)] with r hr
  exact (weight_flux hr).symm

end JSPPenrose.RestCorrection
