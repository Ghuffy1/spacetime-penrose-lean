import JSPPenrose.PlaneProfiles

/-! Scaling identities for the exact plane and its two leading terms. -/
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


variable (b : Boost)

theorem Boost.time_smul (t : ℝ) (x : E) : b.time (t • x) = t * b.time x :=
  real_inner_smul_right _ _ _

theorem Boost.axis_smul (t : ℝ) (x : E) (i : I) :
    b.axis i (t • x) = t * b.axis i x := by
  rw [axis,axis,PiLp.smul_apply,smul_eq_mul,b.time_smul]
  ring

theorem Boost.radius_inv_smul {t : ℝ} (ht : 0 < t) (x : E) :
    (b.radius (t⁻¹ • x))⁻¹ = t * (b.radius x)⁻¹ := by
  rw [radius,map_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht).le,mul_inv,inv_inv,radius]

theorem Boost.scale_smul {t : ℝ} (ht : 0 < t) (x : E) :
    b.scale (t⁻¹ • x) = t * b.scale x := by
  rw [scale,scale,b.radius_inv_smul ht]
  ring

theorem Boost.terms_smul (s t : ℝ) (x : E) (i j : I) :
    b.planeTerms s (t • x) i j = t * b.planeTerms s x i j := by
  simp only [planeTerms,b.axis_smul,b.time_smul]
  ring

theorem Boost.metric_scaling {t : ℝ} (ht : 0 < t) (x : E) :
    b.planeMetric (t⁻¹ • x) - 1 = (t^1) • b.scaledMetric t x := by
  ext i j
  simp only [planeMetric,scaledMetric,Matrix.sub_apply,Matrix.of_apply,Matrix.smul_apply,
    smul_eq_mul,b.scale_smul ht]
  rw [tilt_eq (mul_nonneg ht.le (b.scale_nonneg x)),staticFactor_eq]
  ring

theorem Boost.form_scaling {t : ℝ} (ht : 0 < t) (x : E) :
    b.planeK (t⁻¹ • x) = (t^2) • b.scaledK t x := by
  ext i j
  simp only [planeK,scaledK,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    b.scale_smul ht,b.radius_inv_smul ht,b.terms_smul]
  ring_nf
  field_simp

theorem Boost.leading_metric_scale {t : ℝ} (ht : 0 < t) (x : E) (hx : 3*t < ‖x‖) :
    toTensor b.leadingMetric (t⁻¹ • x) = t^1 • b.scaledMetric 0 x := by
  ext i j
  simp only [toTensor,leadingMetric,scaledMetric,Matrix.of_apply,Matrix.smul_apply,
    smul_eq_mul,b.potential_eq (norm_scaled ht hx).le,b.radius_inv_smul ht,shape,
    zero_mul,tiltSlope,metricSlope]
  rw [scale]
  ring

theorem Boost.leading_tensor_scale {t : ℝ} (ht : 0 < t) (x : E) (hx : 3*t < ‖x‖) :
    toTensor b.leadingTensor (t⁻¹ • x) = t^2 • b.scaledK 0 x := by
  ext i j
  simp only [toTensor,leadingTensor,scaledK,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    b.potential_eq (norm_scaled ht hx).le,b.radius_inv_smul ht,shape,zero_mul,
    b.normal_zero,planeTerms,staticLapse,b.axis_smul,b.time_smul]
  norm_num
  field_simp

end JSPPenrose.RestCorrection
