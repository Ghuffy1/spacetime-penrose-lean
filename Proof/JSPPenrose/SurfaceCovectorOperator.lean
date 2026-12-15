import JSPPenrose.SurfaceConformalCurvature

/-!
The two-dimensional scalar drift operator in terms of its fixed covector.
Its conformal transformation includes exactly the Laplacian of the factor.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

def covectorNormSq (metric : MetricField) (covector : SurfacePoint → CartesianSurfacePoint)
    (point : SurfacePoint) : ℝ :=
  ∑ first, ∑ second, (metric point)⁻¹ first second * covector point first * covector point second

def covectorDerivativePairing (metric : MetricField) (covector : SurfacePoint → CartesianSurfacePoint)
    (function : SurfacePoint → ℝ) (point : SurfacePoint) : ℝ :=
  ∑ first, ∑ second, (metric point)⁻¹ first second * partialDerivative first function point * covector point second

def covectorOperator (metric : MetricField) (covector : SurfacePoint → CartesianSurfacePoint)
    (function : SurfacePoint → ℝ) (point : SurfacePoint) : ℝ :=
  -coordinateLaplacian metric function point + 2 * covectorDerivativePairing metric covector function point +
    (coordinateGaussCurvature metric point + covectorDivergence metric covector point -
      covectorNormSq metric covector point) * function point

theorem covectorNormSq_conformal (metric : MetricField) (factor : SurfacePoint → ℝ)
    (covector : SurfacePoint → CartesianSurfacePoint) (point : SurfacePoint)
    (hdet : (metric point).det ≠ 0) :
    covectorNormSq (conformalMetric metric factor) covector point =
      Real.exp (-(2 * factor point)) * covectorNormSq metric covector point := by
  unfold covectorNormSq
  rw [conformalMetric_inverse metric factor point hdet, Real.exp_neg]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem covectorDerivativePairing_conformal (metric : MetricField) (factor : SurfacePoint → ℝ)
    (covector : SurfacePoint → CartesianSurfacePoint) (function : SurfacePoint → ℝ)
    (point : SurfacePoint) (hdet : (metric point).det ≠ 0) :
    covectorDerivativePairing (conformalMetric metric factor) covector function point =
      Real.exp (-(2 * factor point)) * covectorDerivativePairing metric covector function point := by
  unfold covectorDerivativePairing
  rw [conformalMetric_inverse metric factor point hdet, Real.exp_neg]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem covectorOperator_conformal {metric : MetricField} {factor function : SurfacePoint → ℝ}
    {covector : SurfacePoint → CartesianSurfacePoint} {point : SurfacePoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hfactor : ContDiffAt ℝ ∞ factor point)
    (hfunction : ContDiffAt ℝ 2 function point) (hcovector : ContDiffAt ℝ 1 covector point)
    (hdet : 0 < (metric point).det)
    (hsymmetric : ∀ other first second, metric other first second = metric other second first) :
    covectorOperator (conformalMetric metric factor) covector function point =
      Real.exp (-(2 * factor point)) *
        (covectorOperator metric covector function point - function point * coordinateLaplacian metric factor point) := by
  unfold covectorOperator
  rw [conformalMetric_laplacian hmetric hfactor hfunction hdet hsymmetric,
    conformalMetric_gaussCurvature hmetric hfactor hdet.ne' hsymmetric,
    conformalMetric_covectorDivergence hmetric hfactor hcovector hdet hsymmetric,
    covectorNormSq_conformal metric factor covector point hdet.ne',
    covectorDerivativePairing_conformal metric factor covector function point hdet.ne']
  ring

end

end JSPPenrose.SurfaceCalculus
