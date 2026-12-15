import JSPPenrose.BendLimits

/-! Exact mass and length rescaling for the two asymptotic models. -/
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

local notation "V" => World
local notation "∂ᵥ" => spacePart

variable (b : Boost) {x : E}

variable {R : ℝ}

def Boost.normalized (b : Boost) {R : ℝ} (hr : 0 < R) :=
  b.atMass (b.m/R) (div_pos b.positive hr)

theorem Boost.normalized_scale (hr : 0 < R) (z : E) :
    (b.normalized hr).scale (R⁻¹ • z) = b.scale z := by
  change b.m/R/2 * (b.radius (R⁻¹ • z))⁻¹ = _
  rw [b.radius_inv_smul hr,scale]
  field_simp

theorem Boost.normalized_metric (hr : 0 < R) (z : E) :
    (b.normalized hr).planeMetric (R⁻¹ • z) = b.planeMetric z := by
  simp only [planeMetric,b.normalized_scale hr]
  rfl

theorem Boost.normalized_form (hr : 0 < R) (z : E) :
    R⁻¹ • (b.normalized hr).planeK (R⁻¹ • z) = b.planeK z := by
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,planeK,Matrix.of_apply,b.normalized_scale hr]
  change R⁻¹ * (b.m/R * b.normalScale (b.scale z) * (b.radius (R⁻¹ • z))⁻¹ ^ 3 *
    b.planeTerms (b.scale z) (R⁻¹ • z) i j) = _
  rw [b.terms_smul,b.radius_inv_smul hr,planeK,Matrix.of_apply]
  field_simp

theorem static_normalized (m : ℝ) (hr : 0 < R) (z : E) :
    staticMetric (m/R) (R⁻¹ • z) = staticMetric m z := by
  have he : potentialAt (m/R) ‖R⁻¹ • z‖ = potentialAt m ‖z‖ := by
    rw [potentialAt,potentialAt,norm_undo hr,inv_div,div_eq_mul_inv R]
    field_simp
  rw [staticMetric,staticMetric,he]

end JSPPenrose.RestCorrection
