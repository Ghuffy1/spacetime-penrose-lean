module

public import JSPPenrose.ConstantHarmonicHessianHolder
public import JSPPenrose.ScaledDecayBounds
public import JSPPenrose.AffineBallIntegrals
public import JSPPenrose.ComponentwiseDecay

/-!
Quadratic normalization of a scalar preserves the value of its Hessian
under the affine coordinate map. Its Hessian excess energy changes only
by the volume scaling factor. These identities are used to repeat a
fixed-ball comparison at smaller radii.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise
open EllipticPdes.Sobolev

def hessianRescale (function : SpatialPoint → ℝ) (center : SpatialPoint) (scale : ℝ) :
    SpatialPoint → ℝ := fun point => (scale ^ 2)⁻¹ * function (center + scale • point)

theorem hessianRescale_contDiffAt (function : SpatialPoint → ℝ) (center : SpatialPoint)
    (scale : ℝ) (point : SpatialPoint) {order : ℕ∞ω}
    (hsmooth : ContDiffAt ℝ order function (center + scale • point)) :
    ContDiffAt ℝ order (hessianRescale function center scale) point :=
  contDiffAt_const.mul (hsmooth.comp point
    (contDiffAt_const.add (contDiffAt_id.const_smul scale)))

theorem hessianRescale_second_partial
    (function : SpatialPoint → ℝ) (center : SpatialPoint) {scale : ℝ} (hscale : 0 < scale)
    (point : SpatialPoint) (hsmooth : ContDiffAt ℝ 2 function (center + scale • point))
    (row column : SpatialIndex) :
    partialD row (partialD column (hessianRescale function center scale)) point =
      partialD row (partialD column function) (center + scale • point) := by
  have hcomposition : ContDiffAt ℝ 2 (fun other => function (center + scale • other)) point :=
    hsmooth.comp point (contDiffAt_const.add (contDiffAt_id.const_smul scale))
  have hiterated : iteratedFDeriv ℝ 2 (hessianRescale function center scale) point =
      iteratedFDeriv ℝ 2 function (center + scale • point) := by
    change iteratedFDeriv ℝ 2
      (fun other => (scale ^ 2)⁻¹ • function (center + scale • other)) point = _
    rw [iteratedFDeriv_const_smul_apply' hcomposition,
      iteratedFDeriv_affine_rescale function center scale hscale, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero _ hscale.ne'), one_smul]
  have hvalue := congrArg (fun derivative => derivative
    (fun index : Fin 2 => spatialDirection (![row, column] index))) hiterated
  rw [iteratedFDeriv_two_partial (hessianRescale_contDiffAt function center scale point hsmooth)
    ![row, column], iteratedFDeriv_two_partial hsmooth ![row, column]] at hvalue
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, partialD_eq_partialDerivative] using hvalue

theorem hessianRescale_principal
    (coefficient : TensorField) (function : SpatialPoint → ℝ) (center : SpatialPoint)
    {scale : ℝ} (hscale : 0 < scale) (point : SpatialPoint)
    (hsmooth : ContDiffAt ℝ 2 function (center + scale • point)) :
    principalValue (fun other => coefficient (center + scale • other))
        (hessianRescale function center scale) point =
      principalValue coefficient function (center + scale • point) := by
  simp only [principalValue, hessianRescale_second_partial function center hscale point hsmooth]

theorem hessianRescale_excess_square
    (function : SpatialPoint → ℝ) (center : SpatialPoint) {scale : ℝ} (hscale : 0 < scale)
    (reference : CovariantTensor) (point : SpatialPoint)
    (hsmooth : ContDiffAt ℝ 2 function (center + scale • point)) :
    hessianExcessSquare (hessianRescale function center scale) reference point =
      hessianExcessSquare function reference (center + scale • point) := by
  simp only [hessianExcessSquare, hessianRescale_second_partial function center hscale point hsmooth]

theorem hessianRescale_excess_integral
    (function : SpatialPoint → ℝ) (center : SpatialPoint) {scale : ℝ} (hscale : 0 < scale)
    (reference : CovariantTensor) (radius : ℝ)
    (hsmooth : ∀ point ∈ closedBall center (scale * radius), ContDiffAt ℝ 2 function point) :
    (∫ point in closedBall (0 : SpatialPoint) radius,
      hessianExcessSquare (hessianRescale function center scale) reference point) =
      (scale ^ 3)⁻¹ * (∫ point in closedBall center (scale * radius),
        hessianExcessSquare function reference point) := by
  have himage := image_closedBall_affine_rescale center hscale radius
  have hmap (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) radius) :
      center + scale • point ∈ closedBall center (scale * radius) := by
    rw [← himage]
    exact mem_image_of_mem _ hpoint
  rw [setIntegral_congr_fun isClosed_closedBall.measurableSet
    (fun point hpoint => hessianRescale_excess_square function center hscale reference point
      (hsmooth _ (hmap point hpoint)))]
  simpa only [smul_eq_mul] using integral_closedBall_affine_rescale
    (hessianExcessSquare function reference) center hscale radius

end

end JSPPenrose.CompactFlatHessian
