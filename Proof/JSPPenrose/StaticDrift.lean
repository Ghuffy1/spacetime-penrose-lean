import JSPPenrose.StaticConnection

/-! The exact radial Laplace coefficients of the rest metric. -/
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

variable {n : E}


theorem static_weight (hm : 0 < m) (hx : 0 < ‖x‖) (R : ℝ) :
    radialWeight (firstData R (staticMetric m) zeroTensorField x) (radialUnit x) =
      (staticSize m ‖x‖)⁻¹ := by
  have he (c : ℝ) (v : E) : normForm (c • 1) v = c * ‖v‖^2 := by
    rw [← flat_norm_form]
    simp only [normForm,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  change normForm (staticMetric m x)⁻¹ _ = _
  rw [static_inverse hm hx,he,radialUnit_norm hx,one_pow,mul_one]

theorem zero_cost (g : TensorField) (z : E) (R : ℝ) (v : E) :
    radialCost (firstData R g zeroTensorField z) v = 0 := by
  simp [radialCost,firstData,radialCovector,zeroTensorField]

theorem inverse_trace (hm : 0 < m) (hx : 0 < ‖x‖) (f : I → I → ℝ) :
    (∑ i, ∑ j, (staticMetric m x)⁻¹ i j * f i j) =
      (staticSize m ‖x‖)⁻¹ * ∑ i, f i i := by
  simp only [static_inverse hm hx,Matrix.smul_apply,smul_eq_mul,mul_assoc,
    ← Finset.mul_sum,sum_diagonal]

theorem radial_project_trace (hx : 0 < ‖x‖) (t : ℝ) :
    (∑ i, ((1:CovariantTensor) i i - radialUnit x i * radialUnit x i)/t) = 2/t := by
  rw [← Finset.sum_div,Finset.sum_sub_distrib,← norm_components,radialUnit_norm hx]
  simp [SpatialIndex]
  ring

theorem static_drift (hm : 0 < m) (hx : 0 < ‖x‖) (hR : 0 < R) :
    radialDrift (firstData R (staticMetric m) zeroTensorField x) (radialUnit x) (‖x‖/R) =
      (staticSize m ‖x‖)⁻¹ * (2/(‖x‖/R + m/(2*R))) := by
  unfold radialDrift
  change (∑ i, ∑ j, (staticMetric m x)⁻¹ i j * _) = _
  rw [inverse_trace hm hx,Finset.sum_sub_distrib,radial_project_trace hx,
    static_radial_connection hm hx]
  congr 1
  unfold staticRate
  field_simp
  ring

end JSPPenrose.RestCorrection
