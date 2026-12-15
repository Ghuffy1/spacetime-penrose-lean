import JSPPenrose.RadialTerms
import JSPPenrose.RepairHessian

/-! Exact scaling of the second fundamental form term in the conformal margin estimate. -/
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


variable {B C t m R ε r : ℝ} {x : E}

variable {g k : TensorField}


theorem repair_gradient (g : TensorField) (B C R ε : ℝ) (hx : 0 < ‖x‖) (a : I) :
    coordinateGradient g (repairFactor B C R ε) x a =
      repairSlope B C R ε ‖x‖ * (∑ j, (g x)⁻¹ a j * radialUnit x j) := by
  simp only [coordinateGradient,repair_part B C R ε hx,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem repair_covector (g k : TensorField) (B C ε : ℝ) (hR : 0 < R) (hx : 0 < ‖x‖) (i : I) :
    formGradient g k (repairFactor B C R ε) x i =
      (-(ε/R^3) * repairSpeed B C (‖x‖/R)) * radialCovector (firstData R g k x) (radialUnit x) i := by
  simp only [formGradient,repair_gradient g B C R ε hx,radialCovector,firstData,Matrix.smul_apply,
    smul_eq_mul,repairSlope,Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [← Finset.mul_sum]
  field_simp

theorem repair_cost (g k : TensorField) (B C : ℝ) (he : 0 < ε) (hR : 0 < R) (hx : 0 < ‖x‖) :
    formCost g k (repairFactor B C R ε) x =
      ε/R^3 * repairSpeed B C (‖x‖/R) * radialCost (firstData R g k x) (radialUnit x) := by
  have hp := repairSpeed_nonneg B C (‖x‖/R)
  have ht : 0 ≤ ε/R^3 * repairSpeed B C (‖x‖/R) := by positivity
  rw [formCost,radialCost,← Real.sqrt_sq ht,← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp only [repair_covector g k B C ε hR hx,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change (g x)⁻¹ i j * _ * _ = _ * ((g x)⁻¹ i j * _ * _)
  ring

end JSPPenrose.RestCorrection
