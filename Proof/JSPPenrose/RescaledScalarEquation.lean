module

public import JSPPenrose.ScaledDecayBounds
public import JSPPenrose.MetricSourceNormalization
public import JSPPenrose.FiniteCoordinateLaplacian

/-!
The inverse-radius normalization of the actual scalar equation on an
affinely rescaled coordinate ball. All coefficients refer to the same
coordinate point and the same original scalar function.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold BigOperators RealInnerProductSpace Matrix.Norms.Elementwise

def rescaledCoordinateScalar (function : SpatialPoint → ℝ)
    (center : SpatialPoint) (scale : ℝ) : SpatialPoint → ℝ :=
  fun point => scale * function (center + scale • point)

theorem rescaledCoordinateScalar_contDiffAt (function : SpatialPoint → ℝ)
    (center : SpatialPoint) (scale : ℝ) (point : SpatialPoint)
    (hfunction : ContDiffAt ℝ 2 function (center + scale • point)) :
    ContDiffAt ℝ 2 (rescaledCoordinateScalar function center scale) point :=
  contDiffAt_const.mul (hfunction.comp point
    (contDiffAt_const.add (contDiffAt_id.const_smul scale)))

theorem iteratedFDeriv_rescaledCoordinateScalar
    (function : SpatialPoint → ℝ) (center : SpatialPoint) (scale : ℝ)
    (hscale : 0 < scale) (point : SpatialPoint) {order : ℕ}
    (hfunction : ContDiffAt ℝ order function (center + scale • point)) :
    iteratedFDeriv ℝ order (rescaledCoordinateScalar function center scale) point =
      scale ^ (order + 1) • iteratedFDeriv ℝ order function (center + scale • point) := by
  have hcomposition : ContDiffAt ℝ order (fun other => function (center + scale • other)) point :=
    hfunction.comp point (contDiffAt_const.add (contDiffAt_id.const_smul scale))
  change iteratedFDeriv ℝ order (fun other => scale • function (center + scale • other)) point = _
  rw [iteratedFDeriv_const_smul_apply' hcomposition,
    iteratedFDeriv_affine_rescale function center scale hscale, smul_smul]
  rw [pow_succ']

theorem fderiv_rescaledCoordinateScalar (function : SpatialPoint → ℝ)
    (center : SpatialPoint) (scale : ℝ) (hscale : 0 < scale) (point : SpatialPoint)
    (hfunction : ContDiffAt ℝ 1 function (center + scale • point)) :
    fderiv ℝ (rescaledCoordinateScalar function center scale) point =
      scale ^ 2 • fderiv ℝ function (center + scale • point) := by
  have h := iteratedFDeriv_rescaledCoordinateScalar function center scale hscale point hfunction
  apply ContinuousLinearMap.ext
  intro vector
  have hv := congrArg (fun derivative => derivative ![vector]) h
  simpa only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, ContinuousMultilinearMap.smul_apply,
    Nat.reduceAdd, ContinuousLinearMap.smul_apply] using hv

theorem gradient_rescaledCoordinateScalar (function : SpatialPoint → ℝ)
    (center : SpatialPoint) (scale : ℝ) (hscale : 0 < scale) (point : SpatialPoint)
    (hfunction : ContDiffAt ℝ 1 function (center + scale • point)) :
    gradient (rescaledCoordinateScalar function center scale) point =
      scale ^ 2 • gradient function (center + scale • point) := by
  ext index
  rw [PiLp.smul_apply, gradient_coordinate_apply, gradient_coordinate_apply]
  unfold partialDerivative
  simp only [fderiv_rescaledCoordinateScalar function center scale hscale point hfunction,
    ContinuousLinearMap.smul_apply]

theorem traceHessian_rescaledCoordinateScalar (function : SpatialPoint → ℝ)
    (center : SpatialPoint) (scale : ℝ) (hscale : 0 < scale)
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint) (point : SpatialPoint)
    (hfunction : ContDiffAt ℝ 2 function (center + scale • point)) :
    Elliptic.traceHessian coefficient (rescaledCoordinateScalar function center scale) point =
      scale ^ 3 * Elliptic.traceHessian coefficient function (center + scale • point) := by
  rw [Elliptic.traceHessian_eq_sum_iteratedFDeriv (EuclideanSpace.basisFun SpatialIndex ℝ),
    Elliptic.traceHessian_eq_sum_iteratedFDeriv (EuclideanSpace.basisFun SpatialIndex ℝ),
    iteratedFDeriv_rescaledCoordinateScalar function center scale hscale point hfunction]
  simp only [Nat.reduceAdd, ContinuousMultilinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem rescaled_nondiv_regularized_equation
    (function : SpatialPoint → ℝ) (principal : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (connectionDrift : SpatialPoint → SpatialPoint) (drift regularizer forcing : SpatialPoint → ℝ)
    (center : SpatialPoint) (scale : ℝ) (hscale : 0 < scale) (point : SpatialPoint)
    (hfunction : ContDiffAt ℝ 2 function (center + scale • point))
    (hequation : Elliptic.nondivOperator principal connectionDrift (fun _ => 0) function
        (center + scale • point) =
      drift (center + scale • point) *
        RegularizedNorm.metricValue (principal (center + scale • point))
          (gradient function (center + scale • point)) (regularizer (center + scale • point)) +
        forcing (center + scale • point)) :
    Elliptic.nondivOperator
      (fun other => principal (center + scale • other))
      (fun other => scale • connectionDrift (center + scale • other)) (fun _ => 0)
      (rescaledCoordinateScalar function center scale) point =
      (scale * drift (center + scale • point)) *
        RegularizedNorm.metricValue (principal (center + scale • point))
          (gradient (rescaledCoordinateScalar function center scale) point)
          (scale ^ 2 * regularizer (center + scale • point)) +
        scale ^ 3 * forcing (center + scale • point) := by
  rw [gradient_rescaledCoordinateScalar function center scale hscale point
    (hfunction.of_le (by norm_num)), RegularizedNorm.metricValue_smul,
    abs_of_pos (sq_pos_of_pos hscale)]
  simp only [Elliptic.nondivOperator, zero_mul, add_zero] at hequation ⊢
  rw [traceHessian_rescaledCoordinateScalar function center scale hscale _ point hfunction,
    fderiv_rescaledCoordinateScalar function center scale hscale point (hfunction.of_le (by norm_num))]
  simp only [ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul]
  calc
    _ = scale ^ 3 *
        (-Elliptic.traceHessian (principal (center + scale • point)) function (center + scale • point) +
          fderiv ℝ function (center + scale • point) (connectionDrift (center + scale • point))) := by ring
    _ = _ := by rw [hequation]; ring

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem rescaled_intrinsic_regularized_equation
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (function drift regularizer forcing : M → ℝ)
    (center : SpatialPoint) (scale : ℝ) (hscale : 0 < scale) (point : SpatialPoint)
    (htarget : center + scale • point ∈ endChart.chart.target)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function)
    (hequation : -data.laplacian function (endChart.chart.symm (center + scale • point)) =
      data.regularizedLaplacianSource function drift regularizer forcing
        (endChart.chart.symm (center + scale • point))) :
    Elliptic.nondivOperator
      (fun other => coordinatePrincipal (endChart.metricInCoordinates data) (center + scale • other))
      (fun other => scale • coordinateLaplacianDrift (endChart.metricInCoordinates data)
        (center + scale • other)) (fun _ => 0)
      (rescaledCoordinateScalar (function ∘ endChart.chart.symm) center scale) point =
      (scale * drift (endChart.chart.symm (center + scale • point))) *
        RegularizedNorm.metricValue
          (coordinatePrincipal (endChart.metricInCoordinates data) (center + scale • point))
          (gradient (rescaledCoordinateScalar (function ∘ endChart.chart.symm) center scale) point)
          (scale ^ 2 * regularizer (endChart.chart.symm (center + scale • point))) +
        scale ^ 3 * forcing (endChart.chart.symm (center + scale • point)) := by
  have hcoordinate := endChart.toSmoothCoordinateChart.scalar_contDiffAt_two function hfunction htarget
  apply rescaled_nondiv_regularized_equation (function ∘ endChart.chart.symm)
    (coordinatePrincipal (endChart.metricInCoordinates data))
    (coordinateLaplacianDrift (endChart.metricInCoordinates data))
    (drift ∘ endChart.chart.symm) (regularizer ∘ endChart.chart.symm)
    (forcing ∘ endChart.chart.symm) center scale hscale point hcoordinate
  have hoperator := coordinateLaplacian_eq_ellipticOperator (endChart.metricInCoordinates data)
    (fun _ => 0) (function ∘ endChart.chart.symm) (center + scale • point) hcoordinate
  simp only [sub_zero, map_zero, sub_zero] at hoperator
  have hlaplacian :=
    endChart.toSmoothCoordinateChart.laplacian_eq_coordinates_two data function hfunction htarget
  change data.laplacian function (endChart.chart.symm (center + scale • point)) =
    coordinateLaplacian (endChart.metricInCoordinates data)
      (function ∘ endChart.chart.symm) (center + scale • point) at hlaplacian
  rw [hoperator, ← hlaplacian]
  rw [hequation]
  unfold SmoothInitialData.regularizedLaplacianSource SmoothInitialData.regularizedGradientNorm
  have hgradient :=
    endChart.toSmoothCoordinateChart.gradientNorm_sq_eq_coordinate_inner_at data function htarget
      (hfunction.mdifferentiableAt (by norm_num))
  change data.tangentNorm (endChart.chart.symm (center + scale • point))
      (data.gradient function (endChart.chart.symm (center + scale • point))) ^ 2 =
    ⟪coordinatePrincipal (endChart.metricInCoordinates data) (center + scale • point)
      (gradient (function ∘ endChart.chart.symm) (center + scale • point)),
      gradient (function ∘ endChart.chart.symm) (center + scale • point)⟫ at hgradient
  rw [hgradient]
  rfl

end AsymptoticEnd

end

end JSPPenrose
