import JSPPenrose.SurfaceConformalCurvatureAlgebra
import JSPPenrose.SurfaceCurvatureCoordinates

/-!
The derivative of the conformal connection correction is its explicit
first-metric-jet and second-scalar-jet expression.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Filter Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

theorem conformal_partialDerivative_add {first second : SurfacePoint → ℝ}
    {point : SurfacePoint} (hfirst : DifferentiableAt ℝ first point)
    (hsecond : DifferentiableAt ℝ second point) (index : Fin 2) :
    partialDerivative index (fun other => first other + second other) point =
      partialDerivative index first point + partialDerivative index second point := by
  exact congrArg (fun derivative : SurfacePoint →L[ℝ] ℝ => derivative (direction index))
    (fderiv_fun_add hfirst hsecond)

theorem conformal_partialDerivative_sub {first second : SurfacePoint → ℝ}
    {point : SurfacePoint} (hfirst : DifferentiableAt ℝ first point)
    (hsecond : DifferentiableAt ℝ second point) (index : Fin 2) :
    partialDerivative index (fun other => first other - second other) point =
      partialDerivative index first point - partialDerivative index second point := by
  exact congrArg (fun derivative : SurfacePoint →L[ℝ] ℝ => derivative (direction index))
    (fderiv_fun_sub hfirst hsecond)

theorem conformalChristoffelCorrection_contDiffAt {metric : MetricField}
    {factor : SurfacePoint → ℝ} {point : SurfacePoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hfactor : ContDiffAt ℝ ∞ factor point)
    (hdet : (metric point).det ≠ 0) (upper first second : Fin 2) :
    ContDiffAt ℝ ∞ (fun other => conformalChristoffelCorrection metric factor other upper first second)
      point := by
  have hpartial (index : Fin 2) : ContDiffAt ℝ ∞ (partialDerivative index factor) point :=
    (hfactor.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hfirst : ContDiffAt ℝ ∞
      (fun other => if upper = second then partialDerivative first factor other else 0) point := by
    split_ifs
    · exact hpartial first
    · exact contDiffAt_const
  have hsecond : ContDiffAt ℝ ∞
      (fun other => if upper = first then partialDerivative second factor other else 0) point := by
    split_ifs
    · exact hpartial second
    · exact contDiffAt_const
  have hentry : ContDiffAt ℝ ∞ (fun other => metric other first second) point :=
    (entryMap first second).contDiff.contDiffAt.comp point hmetric
  have hraised : ContDiffAt ℝ ∞
      (fun other => ∑ lower, (metric other)⁻¹ upper lower * partialDerivative lower factor other) point :=
    ContDiffAt.sum fun lower _ =>
      ((entryMap upper lower).contDiff.contDiffAt.comp point (inverse_contDiffAt hmetric hdet)).mul
        (hpartial lower)
  exact (hfirst.add hsecond).sub (hentry.mul hraised)

theorem partialDerivative_conformalChristoffelCorrection {metric : MetricField}
    {factor : SurfacePoint → ℝ} {point : SurfacePoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hfactor : ContDiffAt ℝ ∞ factor point)
    (hdet : (metric point).det ≠ 0) (directionIndex upper first second : Fin 2) :
    partialDerivative directionIndex
      (fun other => conformalChristoffelCorrection metric factor other upper first second) point =
    metricJetConformalDerivative (metric point) (fun index => metricPartial index metric point)
      (fun index => partialDerivative index factor point)
      (fun row column => partialDerivative row (partialDerivative column factor) point)
      directionIndex upper first second := by
  have hpartial (index : Fin 2) : DifferentiableAt ℝ (partialDerivative index factor) point :=
    ((hfactor.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hfirst : DifferentiableAt ℝ
      (fun other => if upper = second then partialDerivative first factor other else 0) point := by
    split_ifs
    · exact hpartial first
    · exact differentiableAt_const _
  have hsecond : DifferentiableAt ℝ
      (fun other => if upper = first then partialDerivative second factor other else 0) point := by
    split_ifs
    · exact hpartial second
    · exact differentiableAt_const _
  have hentry : DifferentiableAt ℝ (fun other => metric other first second) point :=
    ((entryMap first second).contDiff.contDiffAt.comp point hmetric).differentiableAt (by simp)
  have hinverse (row column : Fin 2) : DifferentiableAt ℝ
      (fun other => (metric other)⁻¹ row column) point :=
    ((entryMap row column).contDiff.contDiffAt.comp point (inverse_contDiffAt hmetric hdet)).differentiableAt
      (by simp)
  have hraised : DifferentiableAt ℝ
      (fun other => ∑ lower, (metric other)⁻¹ upper lower * partialDerivative lower factor other) point :=
    DifferentiableAt.fun_sum fun lower _ => (hinverse upper lower).mul (hpartial lower)
  have hfirstDerivative : partialDerivative directionIndex
      (fun other => if upper = second then partialDerivative first factor other else 0) point =
      if upper = second then partialDerivative directionIndex (partialDerivative first factor) point else 0 := by
    split_ifs <;> simp only [partialDerivative, fderiv_const_apply, _root_.zero_apply]; rfl
  have hsecondDerivative : partialDerivative directionIndex
      (fun other => if upper = first then partialDerivative second factor other else 0) point =
      if upper = first then partialDerivative directionIndex (partialDerivative second factor) point else 0 := by
    split_ifs <;> simp only [partialDerivative, fderiv_const_apply, _root_.zero_apply]; rfl
  have hraisedDerivative : partialDerivative directionIndex
      (fun other => ∑ lower, (metric other)⁻¹ upper lower * partialDerivative lower factor other) point =
      ∑ lower,
        ((-(∑ row, ∑ column, (metric point)⁻¹ upper row *
            metricPartial directionIndex metric point row column * (metric point)⁻¹ column lower)) *
          partialDerivative lower factor point +
        (metric point)⁻¹ upper lower * partialDerivative directionIndex (partialDerivative lower factor) point) := by
    erw [partialDerivative_sum Finset.univ
      (fun lower _ => (hinverse upper lower).mul (hpartial lower))]
    apply Finset.sum_congr rfl
    intro lower _
    have hproduct := partialDerivative_mul (hinverse upper lower) (hpartial lower) directionIndex
    rw [partialDerivative_inverse_entry hmetric hdet] at hproduct
    exact hproduct
  unfold conformalChristoffelCorrection
  erw [conformal_partialDerivative_sub (hfirst.add hsecond) (hentry.mul hraised),
    conformal_partialDerivative_add hfirst hsecond, partialDerivative_mul hentry hraised,
    hfirstDerivative, hsecondDerivative, hraisedDerivative]
  unfold metricJetConformalDerivative metricPartial
  ring

theorem partialDerivative_conformalMetric_christoffel {metric : MetricField}
    {factor : SurfacePoint → ℝ} {point : SurfacePoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hfactor : ContDiffAt ℝ ∞ factor point)
    (hdet : (metric point).det ≠ 0)
    (hsymmetric : ∀ other first second, metric other first second = metric other second first)
    (directionIndex upper first second : Fin 2) :
    partialDerivative directionIndex
      (fun other => coordinateChristoffel (conformalMetric metric factor) other upper first second) point =
      partialDerivative directionIndex (fun other => coordinateChristoffel metric other upper first second) point +
        metricJetConformalDerivative (metric point) (fun index => metricPartial index metric point)
          (fun index => partialDerivative index factor point)
          (fun row column => partialDerivative row (partialDerivative column factor) point)
          directionIndex upper first second := by
  have hnear := conformalMetric_christoffel_eventuallyEq hmetric hfactor hdet hsymmetric upper first second
  have hderivative := congrArg (fun derivative : SurfacePoint →L[ℝ] ℝ => derivative (direction directionIndex))
    (hnear.fderiv_eq (𝕜 := ℝ))
  change partialDerivative directionIndex
      (fun other => coordinateChristoffel (conformalMetric metric factor) other upper first second) point =
    partialDerivative directionIndex (fun other => coordinateChristoffel metric other upper first second +
      conformalChristoffelCorrection metric factor other upper first second) point at hderivative
  rw [conformal_partialDerivative_add
    ((coordinateChristoffel_contDiffAt hmetric hdet upper first second).differentiableAt (by simp))
    ((conformalChristoffelCorrection_contDiffAt hmetric hfactor hdet upper first second).differentiableAt (by simp)),
    partialDerivative_conformalChristoffelCorrection hmetric hfactor hdet] at hderivative
  exact hderivative

end

end JSPPenrose.SurfaceCalculus
