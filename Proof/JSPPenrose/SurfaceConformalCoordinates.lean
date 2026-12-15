module

public import JSPPenrose.SurfaceCovectorDivergence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.GroupWithZero.Invertible

/-!
Conformal change of the actual two-dimensional coordinate metric.
The area-weighted inverse matrix is invariant. Its divergence identities
therefore give the conformal laws for the Laplacian and covector divergence.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Filter Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

def conformalMetric (metric : MetricField) (factor : SurfacePoint → ℝ) : MetricField :=
  fun point => Real.exp (2 * factor point) • metric point

theorem conformalMetric_contDiffAt {metric : MetricField} {factor : SurfacePoint → ℝ}
    {point : SurfacePoint} (hmetric : ContDiffAt ℝ ∞ metric point)
    (hfactor : ContDiffAt ℝ ∞ factor point) :
    ContDiffAt ℝ ∞ (conformalMetric metric factor) point :=
  (contDiffAt_const.mul hfactor).exp.smul hmetric

theorem conformalMetric_symmetric (metric : MetricField) (factor : SurfacePoint → ℝ)
    (hsymmetric : ∀ point first second, metric point first second = metric point second first) :
    ∀ point first second, conformalMetric metric factor point first second =
      conformalMetric metric factor point second first := by
  intro point first second
  change Real.exp (2 * factor point) * metric point first second =
    Real.exp (2 * factor point) * metric point second first
  rw [hsymmetric]

theorem conformalMetric_inverse (metric : MetricField) (factor : SurfacePoint → ℝ)
    (point : SurfacePoint) (hdet : (metric point).det ≠ 0) :
    (conformalMetric metric factor point)⁻¹ =
      (Real.exp (2 * factor point))⁻¹ • (metric point)⁻¹ := by
  letI : Invertible (Real.exp (2 * factor point)) := invertibleOfNonzero (Real.exp_ne_zero _)
  simpa only [conformalMetric, invOf_eq_inv] using
    Matrix.inv_smul (metric point) (Real.exp (2 * factor point)) (isUnit_iff_ne_zero.mpr hdet)

theorem conformalMetric_det (metric : MetricField) (factor : SurfacePoint → ℝ)
    (point : SurfacePoint) :
    (conformalMetric metric factor point).det =
      Real.exp (2 * factor point) ^ 2 * (metric point).det := by
  simp only [conformalMetric, Matrix.det_smul, Fintype.card_fin]

theorem conformalMetric_det_pos (metric : MetricField) (factor : SurfacePoint → ℝ)
    (point : SurfacePoint) (hdet : 0 < (metric point).det) :
    0 < (conformalMetric metric factor point).det := by
  rw [conformalMetric_det]
  exact mul_pos (sq_pos_of_pos (Real.exp_pos _)) hdet

theorem conformalMetric_areaDensity (metric : MetricField) (factor : SurfacePoint → ℝ)
    (point : SurfacePoint) :
    Real.sqrt (conformalMetric metric factor point).det =
      Real.exp (2 * factor point) * Real.sqrt (metric point).det := by
  rw [conformalMetric_det, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

theorem weightedInverseMetric_conformalMetric (metric : MetricField)
    (factor : SurfacePoint → ℝ) (point : SurfacePoint) (hdet : (metric point).det ≠ 0) :
    weightedInverseMetric (conformalMetric metric factor) point = weightedInverseMetric metric point := by
  unfold weightedInverseMetric
  rw [conformalMetric_areaDensity, conformalMetric_inverse metric factor point hdet, smul_smul]
  have hscalar : (Real.exp (2 * factor point) * Real.sqrt (metric point).det) *
      (Real.exp (2 * factor point))⁻¹ = Real.sqrt (metric point).det := by
    field_simp [Real.exp_ne_zero]
  rw [hscalar]

theorem weightedInverseMetric_conformalMetric_eventuallyEq {metric : MetricField}
    (factor : SurfacePoint → ℝ) {point : SurfacePoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hdet : (metric point).det ≠ 0) :
    weightedInverseMetric (conformalMetric metric factor) =ᶠ[𝓝 point] weightedInverseMetric metric := by
  have hentries (first second : Fin 2) :
      ContDiffAt ℝ ∞ (fun other => metric other first second) point :=
    (entryMap first second).contDiff.contDiffAt.comp point hmetric
  have hnonzero : ∀ᶠ other in 𝓝 point, (metric other).det ≠ 0 :=
    (det_contDiffAt hentries).continuousAt.eventually_ne hdet
  exact hnonzero.mono fun other hother => weightedInverseMetric_conformalMetric metric factor other hother

theorem covectorFlux_conformalMetric_eventuallyEq {metric : MetricField}
    (factor : SurfacePoint → ℝ) (covector : SurfacePoint → CartesianSurfacePoint)
    {point : SurfacePoint} (hmetric : ContDiffAt ℝ ∞ metric point) (hdet : (metric point).det ≠ 0) :
    covectorFlux (conformalMetric metric factor) covector =ᶠ[𝓝 point] covectorFlux metric covector := by
  filter_upwards [weightedInverseMetric_conformalMetric_eventuallyEq factor hmetric hdet] with other hother
  unfold covectorFlux
  rw [hother]

theorem conformalMetric_covectorDivergence {metric : MetricField} {factor : SurfacePoint → ℝ}
    {covector : SurfacePoint → CartesianSurfacePoint} {point : SurfacePoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hfactor : ContDiffAt ℝ ∞ factor point)
    (hcovector : ContDiffAt ℝ 1 covector point) (hdet : 0 < (metric point).det)
    (hsymmetric : ∀ other first second, metric other first second = metric other second first) :
    covectorDivergence (conformalMetric metric factor) covector point =
      Real.exp (-(2 * factor point)) * covectorDivergence metric covector point := by
  have hflux := (covectorFlux_conformalMetric_eventuallyEq factor covector hmetric hdet.ne').fderiv_eq (𝕜 := ℝ)
  have hdivergence : divergence (covectorFlux (conformalMetric metric factor) covector) point =
      divergence (covectorFlux metric covector) point := by
    unfold divergence
    rw [hflux]
  rw [divergence_covectorFlux (conformalMetric_contDiffAt hmetric hfactor) hcovector
      (conformalMetric_det_pos metric factor point hdet) (conformalMetric_symmetric metric factor hsymmetric),
    divergence_covectorFlux hmetric hcovector hdet hsymmetric,
    conformalMetric_areaDensity] at hdivergence
  have hdensity : 0 < Real.sqrt (metric point).det := Real.sqrt_pos.mpr hdet
  have hcancel : Real.exp (2 * factor point) * covectorDivergence (conformalMetric metric factor) covector point =
      covectorDivergence metric covector point := by
    apply (mul_left_cancel₀ hdensity.ne')
    nlinarith only [hdivergence]
  rw [Real.exp_neg]
  calc
    covectorDivergence (conformalMetric metric factor) covector point =
        (Real.exp (2 * factor point))⁻¹ *
          (Real.exp (2 * factor point) * covectorDivergence (conformalMetric metric factor) covector point) := by
      rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul]
    _ = _ := by rw [hcancel]

theorem conformalMetric_laplacian {metric : MetricField} {factor function : SurfacePoint → ℝ}
    {point : SurfacePoint} (hmetric : ContDiffAt ℝ ∞ metric point)
    (hfactor : ContDiffAt ℝ ∞ factor point) (hfunction : ContDiffAt ℝ 2 function point)
    (hdet : 0 < (metric point).det)
    (hsymmetric : ∀ other first second, metric other first second = metric other second first) :
    coordinateLaplacian (conformalMetric metric factor) function point =
      Real.exp (-(2 * factor point)) * coordinateLaplacian metric function point := by
  have hflux : laplacianFluxVector (conformalMetric metric factor) function =ᶠ[𝓝 point]
      laplacianFluxVector metric function := by
    filter_upwards [weightedInverseMetric_conformalMetric_eventuallyEq factor hmetric hdet.ne'] with other hother
    unfold laplacianFluxVector
    rw [hother]
  have hdivergence : divergence (laplacianFluxVector (conformalMetric metric factor) function) point =
      divergence (laplacianFluxVector metric function) point := by
    unfold divergence
    rw [hflux.fderiv_eq]
  rw [divergence_laplacianFlux (conformalMetric_contDiffAt hmetric hfactor) hfunction
      (conformalMetric_det_pos metric factor point hdet) (conformalMetric_symmetric metric factor hsymmetric),
    divergence_laplacianFlux hmetric hfunction hdet hsymmetric,
    conformalMetric_areaDensity] at hdivergence
  have hdensity : 0 < Real.sqrt (metric point).det := Real.sqrt_pos.mpr hdet
  have hcancel : Real.exp (2 * factor point) * coordinateLaplacian (conformalMetric metric factor) function point =
      coordinateLaplacian metric function point := by
    apply (mul_left_cancel₀ hdensity.ne')
    nlinarith only [hdivergence]
  rw [Real.exp_neg]
  calc
    coordinateLaplacian (conformalMetric metric factor) function point =
        (Real.exp (2 * factor point))⁻¹ *
          (Real.exp (2 * factor point) * coordinateLaplacian (conformalMetric metric factor) function point) := by
      rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul]
    _ = _ := by rw [hcancel]

end

end JSPPenrose.SurfaceCalculus
