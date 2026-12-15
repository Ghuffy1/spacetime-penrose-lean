module

public import PoissonPorts.ConstantGradientOscillation
public import JSPPenrose.HessianRescaling

/-!
Linear normalization of a scalar preserves its gradient under an affine
coordinate dilation. Its gradient excess changes by the volume factor.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff RealInnerProductSpace
open EllipticPdes.Sobolev

def gradientRescale (function : SpatialPoint → ℝ) (center : SpatialPoint) (scale : ℝ) :
    SpatialPoint → ℝ := fun point => scale⁻¹ * function (center + scale • point)

theorem gradientRescale_contDiffAt (function : SpatialPoint → ℝ) (center : SpatialPoint)
    (scale : ℝ) (point : SpatialPoint) {order : ℕ∞ω}
    (hsmooth : ContDiffAt ℝ order function (center + scale • point)) :
    ContDiffAt ℝ order (gradientRescale function center scale) point :=
  by
    have haff : ContDiffAt ℝ order (fun y : SpatialPoint => center + scale • y) point := by fun_prop
    exact contDiffAt_const.mul (hsmooth.comp point haff)

theorem gradientRescale_gradient (function : SpatialPoint → ℝ) (center : SpatialPoint)
    {scale : ℝ} (hscale : 0 < scale) (point : SpatialPoint) :
    gradient (gradientRescale function center scale) point = gradient function (center + scale • point) := by
  have hcomposition : fderiv ℝ (fun other => function (center + scale • other)) point =
      scale • fderiv ℝ function (center + scale • point) := by
    apply ContinuousLinearMap.ext
    intro direction
    have h := congrArg (fun derivative => derivative (fun _ : Fin 1 => direction))
      (iteratedFDeriv_affine_rescale function center scale hscale 1 point)
    simpa only [iteratedFDeriv_one_apply, ContinuousMultilinearMap.smul_apply, pow_one,
      ContinuousLinearMap.smul_apply] using h
  have hderivative : fderiv ℝ (gradientRescale function center scale) point =
      fderiv ℝ function (center + scale • point) := by
    change fderiv ℝ (fun other => scale⁻¹ • function (center + scale • other)) point = _
    rw [show (fun other => scale⁻¹ • function (center + scale • other)) =
      scale⁻¹ • (fun other => function (center + scale • other)) from rfl,
      fderiv_const_smul_field, Pi.smul_apply, hcomposition,
      smul_smul, inv_mul_cancel₀ hscale.ne', one_smul]
  simp only [gradient, hderivative]

theorem gradientRescale_excess_integral (function : SpatialPoint → ℝ) (center : SpatialPoint)
    {scale : ℝ} (hscale : 0 < scale) (reference : SpatialPoint) (radius : ℝ) :
    (∫ point in closedBall (0 : SpatialPoint) radius,
      gradientExcessSquare (gradientRescale function center scale) reference point) =
      (scale ^ 3)⁻¹ * (∫ point in closedBall center (scale * radius),
        gradientExcessSquare function reference point) := by
  simp only [gradientExcessSquare, gradientRescale_gradient function center hscale]
  simpa only [smul_eq_mul, gradientExcessSquare] using
    integral_closedBall_affine_rescale (gradientExcessSquare function reference) center hscale radius

theorem gradientRescale_principal (matrix : CovariantTensor) (function : SpatialPoint → ℝ)
    (center : SpatialPoint) {scale : ℝ} (hscale : 0 < scale) (point : SpatialPoint)
    (hsmooth : ContDiffAt ℝ 2 function (center + scale • point)) :
    principalValue (fun _ => matrix) (gradientRescale function center scale) point =
      scale * principalValue (fun _ => matrix) function (center + scale • point) := by
  have hfunction : gradientRescale function center scale =
      scale • hessianRescale function center scale := by
    funext other
    dsimp only [gradientRescale, hessianRescale, Pi.smul_apply, smul_eq_mul]
    field_simp [hscale.ne']
  have hpartial (index : SpatialIndex) : partialD index (scale • hessianRescale function center scale) =
      scale • partialD index (hessianRescale function center scale) := by
    funext other
    simp only [partialD, fderiv_const_smul_field, Pi.smul_apply,
      ContinuousLinearMap.smul_apply]
  rw [hfunction]
  unfold principalValue
  simp only [hpartial]
  have hsecond (row column : SpatialIndex) :
      partialD row (scale • partialD column (hessianRescale function center scale)) point =
        scale * partialD row (partialD column (hessianRescale function center scale)) point := by
    simp only [partialD, fderiv_const_smul_field, Pi.smul_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
  simp only [hsecond, hessianRescale_second_partial function center hscale point hsmooth]
  symm
  rw [mul_neg, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro row _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro column _
  ring

end

end JSPPenrose.CompactFlatHessian
