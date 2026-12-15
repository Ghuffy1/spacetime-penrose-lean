import JSPPenrose.NearFlatFields
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! Exact scaling rules for directional derivatives under a nonzero dilation. This version also applies off the differentiability locus. -/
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

theorem derivative_zoom (f : E → ℝ) {R : ℝ} (hr : 0 < R) (i : I) (x : E) :
    ∂ₑ i (fun y => R * f (R • y)) x = R^2 * ∂ₑ i f (R • x) := by
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 R hr.ne')
  let S : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 R hr.ne')
  change fderiv ℝ (S ∘ (f ∘ L)) x (spatialDirection i) = _
  rw [S.comp_fderiv,L.comp_right_fderiv]
  change R * (fderiv ℝ f (R • x) (R • spatialDirection i)) = _
  rw [map_smul,smul_eq_mul,partialDerivative,pow_two,mul_assoc]

theorem zoom_value (G : Field) (R c : ℝ) (x : E) :
    toTensor (zoom R c G) x = c • toTensor G (R • x) := rfl

theorem zoom_one (G : Field) (R : ℝ) (x : E) :
    toTensor (zoom R 1 G) x = toTensor G (R • x) := by
  rw [zoom_value,one_smul]

end JSPPenrose.RestCorrection
