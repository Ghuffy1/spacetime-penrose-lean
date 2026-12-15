module

public import JSPPenrose.MetricViscousFluxBounds
public import JSPPenrose.CoordinateConstraints
public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-! The actual slope derivative of the metric profile flux is symmetric and coercive. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open scoped Topology RealInnerProductSpace

theorem coupledPrincipal_isSymmetric
    (lapse : ℝ → ℝ) (height : ℝ) (slope : SpatialPoint) :
    (coupledPrincipal lapse height slope).IsSymmetric := by
  intro first second
  change inner ℝ (coupledPrincipal lapse height slope first) second =
    inner ℝ first (coupledPrincipal lapse height slope second)
  simp only [coupledPrincipal, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm first (normalizedSlope lapse height slope)]
  ring

def metricProfileSlopeDerivative
    (scale : ℝ) (hscale : 0 < scale)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (density prescribed : SpatialPoint → ℝ) (viscosity : ℝ)
    (point slope : SpatialPoint) : SpatialPoint →L[ℝ] SpatialPoint :=
  density point • (frame point).adjoint.comp
    ((fluxWeight (profileLapse scale)
      (profileHeight scale hscale (prescribed point, frame point slope)) (frame point slope) •
        coupledPrincipal (profileLapse scale)
          (profileHeight scale hscale (prescribed point, frame point slope)) (frame point slope) +
      viscosity • ContinuousLinearMap.id ℝ SpatialPoint).comp (frame point))

theorem hasFDerivAt_metricViscousProfileFlux
    (scale : ℝ) (hscale : 0 < scale)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (density prescribed : SpatialPoint → ℝ) (viscosity : ℝ)
    (point slope : SpatialPoint) :
    HasFDerivAt (metricViscousProfileFlux scale hscale frame density prescribed viscosity point)
      (metricProfileSlopeDerivative scale hscale frame density prescribed viscosity point slope) slope := by
  have hinner := hasFDerivAt_viscousScalarFlux_slope (profileLapse scale) (profileLapse_contDiff scale)
    (profileLapse_pos scale) (profileLapse_monotone hscale.le) (profileHeight scale hscale)
    (profileHeight_equation scale hscale) (prescribed point) (frame point slope) viscosity
  have hcomposed := hinner.comp slope (frame point).hasFDerivAt
  have hresult := ((frame point).adjoint.hasFDerivAt.comp slope hcomposed).const_smul (density point)
  apply hresult.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun _ => rfl

theorem metricProfileSlopeDerivative_symmetric
    (scale : ℝ) (hscale : 0 < scale)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (density prescribed : SpatialPoint → ℝ) (viscosity : ℝ)
    (point slope : SpatialPoint) :
    (metricProfileSlopeDerivative scale hscale frame density prescribed viscosity point slope).IsSymmetric := by
  let height := profileHeight scale hscale (prescribed point, frame point slope)
  have hsymmetric := coupledPrincipal_isSymmetric (profileLapse scale) height (frame point slope)
  change (coupledPrincipal (profileLapse scale)
    (profileHeight scale hscale (prescribed point, frame point slope)) (frame point slope)).IsSymmetric at hsymmetric
  intro first second
  change inner ℝ (metricProfileSlopeDerivative scale hscale frame density prescribed viscosity point slope first) second =
    inner ℝ first (metricProfileSlopeDerivative scale hscale frame density prescribed viscosity point slope second)
  simp only [metricProfileSlopeDerivative, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
    inner_add_left, inner_add_right]
  have h := hsymmetric (frame point first) (frame point second)
  change inner ℝ (coupledPrincipal _ _ _ (frame point first)) (frame point second) =
    inner ℝ (frame point first) (coupledPrincipal _ _ _ (frame point second)) at h
  rw [h]

theorem metricProfileSlopeDerivative_coercive
    (scale : ℝ) (hscale : 0 < scale)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (density prescribed : SpatialPoint → ℝ) (viscosity densityLower matrixLower : ℝ)
    (hviscosity : 0 ≤ viscosity) (hdensityLower : 0 ≤ densityLower)
    (point slope : SpatialPoint) (hdensity : densityLower ≤ density point)
    (hframe : ∀ vector : SpatialPoint, matrixLower * ‖vector‖ ^ 2 ≤ ‖frame point vector‖ ^ 2)
    (vector : SpatialPoint) :
    (densityLower * viscosity * matrixLower) * ‖vector‖ ^ 2 ≤
      inner ℝ vector
        (metricProfileSlopeDerivative scale hscale frame density prescribed viscosity point slope vector) := by
  let height := profileHeight scale hscale (prescribed point, frame point slope)
  have hweight := fluxWeight_pos (profileLapse scale) (profileLapse_pos scale) height (frame point slope)
  have hprincipal := (coupledPrincipal_quadratic_bounds (profileLapse scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) height (frame point slope) (frame point vector)).1
  have haxial := axialCoefficient_pos (profileLapse scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) height (frame point slope)
  have hprincipalNonnegative : 0 ≤ inner ℝ (frame point vector)
      (coupledPrincipal (profileLapse scale) height (frame point slope) (frame point vector)) :=
    (mul_nonneg haxial.le (sq_nonneg _)).trans hprincipal
  have hnorm := hframe vector
  have hdensityNonnegative := hdensityLower.trans hdensity
  have hscaled := mul_le_mul_of_nonneg_left hnorm (mul_nonneg hdensityLower hviscosity)
  have hdensityScaled := mul_le_mul_of_nonneg_right hdensity
    (mul_nonneg hviscosity (sq_nonneg ‖frame point vector‖))
  have hnonlinear := mul_nonneg hdensityNonnegative (mul_nonneg hweight.le hprincipalNonnegative)
  dsimp only [height] at hnonlinear
  simp only [metricProfileSlopeDerivative, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.id_apply, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, inner_add_right, real_inner_self_eq_norm_sq]
  nlinarith only [hscaled, hdensityScaled, hnonlinear]

theorem metricViscousProfileFlux_joint_slope_derivative
    (scale : ℝ) (hscale : 0 < scale)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (density prescribed : SpatialPoint → ℝ) (viscosity : ℝ)
    (point slope : SpatialPoint)
    (hdifferentiable : DifferentiableAt ℝ
      (fun pair : SpatialPoint × SpatialPoint =>
        metricViscousProfileFlux scale hscale frame density prescribed viscosity pair.1 pair.2)
      (point, slope)) :
    (fderiv ℝ (fun pair : SpatialPoint × SpatialPoint =>
      metricViscousProfileFlux scale hscale frame density prescribed viscosity pair.1 pair.2)
      (point, slope)).comp (ContinuousLinearMap.inr ℝ SpatialPoint SpatialPoint) =
        metricProfileSlopeDerivative scale hscale frame density prescribed viscosity point slope := by
  have hjoint := hdifferentiable.hasFDerivAt.comp slope (hasFDerivAt_prodMk_right point slope)
  exact hjoint.unique (hasFDerivAt_metricViscousProfileFlux scale hscale frame density prescribed
    viscosity point slope)

end

end JSPPenrose.CoupledWarp
