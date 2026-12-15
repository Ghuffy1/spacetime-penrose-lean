import JSPPenrose.ADMEnergyExistence
import JSPPenrose.EnergyFluxLimit

/-! Total integral from the flux at infinity for a smooth vector field on the full chart. -/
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


variable {F : E → CartesianPoint}

theorem flux_continuous_origin (hf : Continuous F) :
    ContinuousAt (fun r => coordinateSphereIntegral r (radialContraction F)) (0:ℝ) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn hf.continuousOn
  change Tendsto _ _ (𝓝 (coordinateSphereIntegral 0 _))
  rw [show coordinateSphereIntegral 0 (radialContraction F) = 0 by simp [coordinateSphereIntegral]]
  apply squeeze_zero_norm' (a := fun r : ℝ => 4 * Real.pi * r ^ 2 * (3*C))
  · filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1)] with r hr
    apply norm_coordinateSphereIntegral_le
    intro v
    let x := r • (v:E)
    have hx : x ∈ closedBall (0:E) 1 := by
      have hv : ‖(v:E)‖ = 1 := by simp
      simpa [x,norm_smul,hv,mem_closedBall] using
        (show ‖r‖ ≤ 1 by simpa [mem_ball] using (mem_ball.mp hr).le)
    calc
      _ ≤ ∑ _i : I, C := by
        apply norm_sum_le_of_le
        intro i _
        have h₁ : ‖x i / ‖x‖‖ ≤ 1 := by
          by_cases hz : x = 0
          · simp [hz]
          exact norm_radialCoordinate_le (norm_pos_iff.mpr hz) i
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) h₁).trans
          ((norm_le_pi_norm (F x) i).trans (hC x hx))
      _ = _ := by simp [SpatialIndex]
  · simpa [ContinuousAt] using (show Continuous (fun r : ℝ => 4 * Real.pi * r ^ 2 * (3*C)) from
      by fun_prop).continuousAt (x := 0)

theorem whole_space_flux (hf : ContDiff ℝ ∞ F) (h : Integrable (spatialDivergence F)) :
    Tendsto (fun r => coordinateSphereIntegral r (radialContraction F))
      atTop (𝓝 (∫ x, spatialDivergence F x)) := by
  obtain ⟨m,hm⟩ := exists_coordinateFlux_limit (field := F) (radius := 1)
    one_pos (fun _ _ => hf.contDiffAt) h.integrableOn
  have he := integral_Ioi_of_hasDerivAt_of_tendsto
    (flux_continuous_origin hf.continuous).continuousWithinAt
    (fun x hx => hasDerivAt_coordinateFlux (radius := x/2) (half_pos (show 0 < x from hx))
      (field := F) (fun _ _ => hf.contDiffAt) (half_lt_self hx))
    (integrable_coordinateSphereIntegral h) hm
  rw [integral_eq_integral_coordinateSphereIntegral h,he]
  simpa [coordinateSphereIntegral] using hm

end JSPPenrose.RestCorrection
