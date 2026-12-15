module

public import JSPPenrose.SurfaceConformalCoordinates

/-!
The Christoffel symbols of the conformally scaled two-dimensional metric.
The inverse contractions use the actual nonsingular metric matrix.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Filter Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

theorem partialDerivative_conformalMetric {metric : MetricField} {factor : SurfacePoint → ℝ}
    {point : SurfacePoint} (hmetric : DifferentiableAt ℝ metric point)
    (hfactor : DifferentiableAt ℝ factor point) (index first second : Fin 2) :
    partialDerivative index (fun other => conformalMetric metric factor other first second) point =
      Real.exp (2 * factor point) *
        (partialDerivative index (fun other => metric other first second) point +
          2 * partialDerivative index factor point * metric point first second) := by
  have hentry : DifferentiableAt ℝ (fun other => metric other first second) point :=
    (entryMap first second).differentiableAt.comp point hmetric
  have hscale : DifferentiableAt ℝ (fun other => Real.exp (2 * factor other)) point :=
    (hfactor.const_mul 2).exp
  change partialDerivative index (fun other =>
    Real.exp (2 * factor other) * metric other first second) point = _
  rw [partialDerivative_mul hscale hentry]
  have hderivative : partialDerivative index (fun other => Real.exp (2 * factor other)) point =
      Real.exp (2 * factor point) * (2 * partialDerivative index factor point) := by
    unfold partialDerivative
    rw [fderiv_exp (hfactor.const_mul 2), fderiv_const_mul hfactor]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [hderivative]
  ring

def conformalChristoffelCorrection (metric : MetricField) (factor : SurfacePoint → ℝ)
    (point : SurfacePoint) (upper first second : Fin 2) : ℝ :=
  (if upper = second then partialDerivative first factor point else 0) +
    (if upper = first then partialDerivative second factor point else 0) -
      metric point first second *
        ∑ lower, (metric point)⁻¹ upper lower * partialDerivative lower factor point

theorem conformalChristoffelCorrection_eq_sum (metric : MetricField)
    (factor : SurfacePoint → ℝ) (point : SurfacePoint)
    (hdet : (metric point).det ≠ 0)
    (hsymmetric : ∀ first second, metric point first second = metric point second first)
    (upper first second : Fin 2) :
    conformalChristoffelCorrection metric factor point upper first second =
      ∑ lower, (metric point)⁻¹ upper lower *
        (partialDerivative first factor point * metric point lower second +
          partialDerivative second factor point * metric point first lower -
          partialDerivative lower factor point * metric point first second) := by
  have hinverse (row column : Fin 2) :
      (∑ lower, (metric point)⁻¹ row lower * metric point lower column) =
        if row = column then 1 else 0 := by
    have hentry := congrArg (fun matrix : MetricMatrix => matrix row column)
      (Matrix.nonsing_inv_mul (metric point) (isUnit_iff_ne_zero.mpr hdet))
    simpa only [Matrix.mul_apply, Matrix.one_apply] using hentry
  calc
    conformalChristoffelCorrection metric factor point upper first second =
        partialDerivative first factor point *
          (∑ lower, (metric point)⁻¹ upper lower * metric point lower second) +
        partialDerivative second factor point *
          (∑ lower, (metric point)⁻¹ upper lower * metric point lower first) -
        metric point first second *
          (∑ lower, (metric point)⁻¹ upper lower * partialDerivative lower factor point) := by
      rw [hinverse, hinverse]
      unfold conformalChristoffelCorrection
      split_ifs <;> ring
    _ = _ := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro lower _
      rw [hsymmetric first lower]
      ring

theorem conformalMetric_christoffel {metric : MetricField} {factor : SurfacePoint → ℝ}
    {point : SurfacePoint} (hmetric : DifferentiableAt ℝ metric point)
    (hfactor : DifferentiableAt ℝ factor point) (hdet : (metric point).det ≠ 0)
    (hsymmetric : ∀ first second, metric point first second = metric point second first)
    (upper first second : Fin 2) :
    coordinateChristoffel (conformalMetric metric factor) point upper first second =
      coordinateChristoffel metric point upper first second +
        conformalChristoffelCorrection metric factor point upper first second := by
  unfold coordinateChristoffel
  rw [conformalMetric_inverse metric factor point hdet]
  simp only [Matrix.smul_apply, smul_eq_mul]
  simp_rw [partialDerivative_conformalMetric hmetric hfactor]
  rw [conformalChristoffelCorrection_eq_sum metric factor point hdet hsymmetric]
  calc
    _ = (∑ lower, ((metric point)⁻¹ upper lower *
          (partialDerivative first (fun other => metric other lower second) point +
            partialDerivative second (fun other => metric other first lower) point -
            partialDerivative lower (fun other => metric other first second) point) +
        2 * ((metric point)⁻¹ upper lower *
          (partialDerivative first factor point * metric point lower second +
            partialDerivative second factor point * metric point first lower -
            partialDerivative lower factor point * metric point first second)))) / 2 := by
      congr 1
      apply Finset.sum_congr rfl
      intro lower _
      field_simp [Real.exp_ne_zero]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [← Finset.mul_sum]
      ring

theorem conformalMetric_christoffel_eventuallyEq {metric : MetricField}
    {factor : SurfacePoint → ℝ} {point : SurfacePoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hfactor : ContDiffAt ℝ ∞ factor point)
    (hdet : (metric point).det ≠ 0)
    (hsymmetric : ∀ other first second, metric other first second = metric other second first)
    (upper first second : Fin 2) :
    (fun other => coordinateChristoffel (conformalMetric metric factor) other upper first second)
      =ᶠ[𝓝 point]
    (fun other => coordinateChristoffel metric other upper first second +
      conformalChristoffelCorrection metric factor other upper first second) := by
  have hentries (row column : Fin 2) :
      ContDiffAt ℝ ∞ (fun other => metric other row column) point :=
    (entryMap row column).contDiff.contDiffAt.comp point hmetric
  have hnonzero : ∀ᶠ other in 𝓝 point, (metric other).det ≠ 0 :=
    (det_contDiffAt hentries).continuousAt.eventually_ne hdet
  have hmetricNear : ∀ᶠ other in 𝓝 point, DifferentiableAt ℝ metric other :=
    ((hmetric.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
      fun _ hsmooth => hsmooth.differentiableAt (by simp)
  have hfactorNear : ∀ᶠ other in 𝓝 point, DifferentiableAt ℝ factor other :=
    ((hfactor.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
      fun _ hsmooth => hsmooth.differentiableAt (by simp)
  filter_upwards [hnonzero, hmetricNear, hfactorNear] with other hnonzero hmetric hfactor
  exact conformalMetric_christoffel hmetric hfactor hnonzero (hsymmetric other) upper first second

end

end JSPPenrose.SurfaceCalculus
