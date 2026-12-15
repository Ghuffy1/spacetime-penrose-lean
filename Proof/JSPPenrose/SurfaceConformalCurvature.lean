import JSPPenrose.SurfaceConformalConnectionDerivative
import JSPPenrose.SurfaceCurvatureSymmetry

/-!
The Ricci and Gaussian curvature transformations of the actual conformal
metric matrix in dimension two.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Filter Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

theorem conformalMetric_ricci_difference {metric : MetricField} {factor : SurfacePoint → ℝ}
    {point : SurfacePoint} (hmetric : ContDiffAt ℝ ∞ metric point)
    (hfactor : ContDiffAt ℝ ∞ factor point) (hdet : (metric point).det ≠ 0)
    (hsymmetric : ∀ other first second, metric other first second = metric other second first)
    (first second : Fin 2) :
    coordinateRicci (conformalMetric metric factor) point first second =
      coordinateRicci metric point first second +
        metricJetConformalRicciCorrection (metric point) (fun index => metricPartial index metric point)
          (fun index => partialDerivative index factor point)
          (fun row column => partialDerivative row (partialDerivative column factor) point) first second := by
  have hchristoffel (upper first second : Fin 2) :
      coordinateChristoffel metric point upper first second =
        metricJetChristoffel (metric point) (fun index => metricPartial index metric point)
          upper first second := rfl
  have hcorrection (upper first second : Fin 2) :
      conformalChristoffelCorrection metric factor point upper first second =
        metricJetConformalCorrection (metric point) (fun index => partialDerivative index factor point)
          upper first second := rfl
  unfold coordinateRicci metricJetConformalRicciCorrection
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro upper _
  unfold coordinateRiemann
  simp_rw [partialDerivative_conformalMetric_christoffel hmetric hfactor hdet hsymmetric,
    conformalMetric_christoffel (hmetric.differentiableAt (by simp))
      (hfactor.differentiableAt (by simp)) hdet (hsymmetric point), hchristoffel, hcorrection]
  simp only [Finset.sum_sub_distrib]
  ring

theorem conformalMetric_ricci {metric : MetricField} {factor : SurfacePoint → ℝ}
    {point : SurfacePoint} (hmetric : ContDiffAt ℝ ∞ metric point)
    (hfactor : ContDiffAt ℝ ∞ factor point) (hdet : (metric point).det ≠ 0)
    (hsymmetric : ∀ other first second, metric other first second = metric other second first)
    (first second : Fin 2) :
    coordinateRicci (conformalMetric metric factor) point first second =
      coordinateRicci metric point first second -
        metric point first second * coordinateLaplacian metric factor point := by
  rw [conformalMetric_ricci_difference hmetric hfactor hdet hsymmetric]
  rw [metricJetConformalRicciCorrection_eq (metric point)
    (fun index => metricPartial index metric point) (fun index => partialDerivative index factor point)
    (fun row column => partialDerivative row (partialDerivative column factor) point)
    hdet (hsymmetric point)
    (fun index row column => metricPartial_symmetric metric hsymmetric point index row column)
    (fun row column => secondPartial_comm (hfactor.of_le (by simp)) row column)]
  change coordinateRicci metric point first second +
      (-metric point first second) * coordinateLaplacian metric factor point = _
  ring

theorem conformal_inverse_metric_trace (metric : MetricMatrix) (hdet : metric.det ≠ 0)
    (hsymmetric : ∀ first second, metric first second = metric second first) :
    (∑ first, ∑ second, metric⁻¹ first second * metric first second) = 2 := by
  calc
    (∑ first, ∑ second, metric⁻¹ first second * metric first second) =
        ∑ first, ∑ second, metric⁻¹ first second * metric second first := by
      apply Finset.sum_congr rfl
      intro first _
      apply Finset.sum_congr rfl
      intro second _
      rw [hsymmetric first second]
    _ = ∑ first : Fin 2, (1 : MetricMatrix) first first := by
      apply Finset.sum_congr rfl
      intro first _
      simpa only [Matrix.mul_apply] using congrArg (fun matrix : MetricMatrix => matrix first first)
        (Matrix.nonsing_inv_mul metric (isUnit_iff_ne_zero.mpr hdet))
    _ = 2 := by norm_num [Fin.sum_univ_succ, Matrix.one_apply]

theorem conformalMetric_scalarCurvature {metric : MetricField} {factor : SurfacePoint → ℝ}
    {point : SurfacePoint} (hmetric : ContDiffAt ℝ ∞ metric point)
    (hfactor : ContDiffAt ℝ ∞ factor point) (hdet : (metric point).det ≠ 0)
    (hsymmetric : ∀ other first second, metric other first second = metric other second first) :
    coordinateScalarCurvature (conformalMetric metric factor) point =
      Real.exp (-(2 * factor point)) *
        (coordinateScalarCurvature metric point - 2 * coordinateLaplacian metric factor point) := by
  unfold coordinateScalarCurvature
  rw [conformalMetric_inverse metric factor point hdet, Real.exp_neg]
  simp only [Matrix.smul_apply, smul_eq_mul]
  simp_rw [conformalMetric_ricci hmetric hfactor hdet hsymmetric]
  have hexpand (first second : Fin 2) :
      ((Real.exp (2 * factor point))⁻¹ * (metric point)⁻¹ first second) *
        (coordinateRicci metric point first second -
          metric point first second * coordinateLaplacian metric factor point) =
      (Real.exp (2 * factor point))⁻¹ *
        ((metric point)⁻¹ first second * coordinateRicci metric point first second) -
      ((Real.exp (2 * factor point))⁻¹ * coordinateLaplacian metric factor point) *
        ((metric point)⁻¹ first second * metric point first second) := by ring
  calc
    _ = (Real.exp (2 * factor point))⁻¹ *
          (∑ first, ∑ second, (metric point)⁻¹ first second * coordinateRicci metric point first second) -
        ((Real.exp (2 * factor point))⁻¹ * coordinateLaplacian metric factor point) *
          (∑ first, ∑ second, (metric point)⁻¹ first second * metric point first second) := by
      simp_rw [hexpand, Finset.sum_sub_distrib]
      simp only [← Finset.mul_sum]
    _ = _ := by
      rw [conformal_inverse_metric_trace (metric point) hdet (hsymmetric point)]
      ring

theorem conformalMetric_gaussCurvature {metric : MetricField} {factor : SurfacePoint → ℝ}
    {point : SurfacePoint} (hmetric : ContDiffAt ℝ ∞ metric point)
    (hfactor : ContDiffAt ℝ ∞ factor point) (hdet : (metric point).det ≠ 0)
    (hsymmetric : ∀ other first second, metric other first second = metric other second first) :
    coordinateGaussCurvature (conformalMetric metric factor) point =
      Real.exp (-(2 * factor point)) *
        (coordinateGaussCurvature metric point - coordinateLaplacian metric factor point) := by
  unfold coordinateGaussCurvature
  rw [conformalMetric_scalarCurvature hmetric hfactor hdet hsymmetric]
  ring

end

end JSPPenrose.SurfaceCalculus
