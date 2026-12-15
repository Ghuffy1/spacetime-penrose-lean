module

public import JSPPenrose.SurfaceCompactDivergence
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
Differentiation of the two-dimensional metric matrix, its inverse and
the positive square-root determinant used by the surface area measure.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Filter Matrix
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise

abbrev MetricMatrix := Matrix (Fin 2) (Fin 2) ℝ
abbrev MetricField := SurfacePoint → MetricMatrix

def entryMap (row column : Fin 2) : MetricMatrix →L[ℝ] ℝ := by
  let rowMap : MetricMatrix →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.proj row
  let columnMap : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj column
  exact columnMap.comp rowMap

def metricPartial (index : Fin 2) (metric : MetricField) : MetricField :=
  fun point row column => partialDerivative index (fun other => metric other row column) point

theorem partialDerivative_sum {index : Type*} (indices : Finset index)
    {functions : index → SurfacePoint → ℝ} {point : SurfacePoint}
    (hfunctions : ∀ i ∈ indices, DifferentiableAt ℝ (functions i) point) (directionIndex : Fin 2) :
    partialDerivative directionIndex (fun other => ∑ i ∈ indices, functions i other) point =
      ∑ i ∈ indices, partialDerivative directionIndex (functions i) point := by
  unfold partialDerivative
  rw [fderiv_fun_sum hfunctions]
  simp

theorem partialDerivative_mul {first second : SurfacePoint → ℝ} {point : SurfacePoint}
    (hfirst : DifferentiableAt ℝ first point) (hsecond : DifferentiableAt ℝ second point)
    (index : Fin 2) :
    partialDerivative index (fun other => first other * second other) point =
      partialDerivative index first point * second point +
        first point * partialDerivative index second point := by
  unfold partialDerivative
  rw [fderiv_fun_mul hfirst hsecond]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem metricPartial_mul {first second : MetricField} {point : SurfacePoint}
    (hfirst : DifferentiableAt ℝ first point) (hsecond : DifferentiableAt ℝ second point)
    (index : Fin 2) :
    metricPartial index (fun other => first other * second other) point =
      metricPartial index first point * second point +
        first point * metricPartial index second point := by
  have hfirstEntry (row column : Fin 2) :
      DifferentiableAt ℝ (fun other => first other row column) point :=
    by simpa +instances only [entryMap, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply] using! (entryMap row column).differentiableAt.comp point hfirst
  have hsecondEntry (row column : Fin 2) :
      DifferentiableAt ℝ (fun other => second other row column) point :=
    by simpa +instances only [entryMap, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply] using! (entryMap row column).differentiableAt.comp point hsecond
  ext row column
  simp only [metricPartial, Matrix.mul_apply, Matrix.add_apply]
  rw [partialDerivative_sum Finset.univ
    (functions := fun (k : Fin 2) (other : SurfacePoint) => first other row k * second other k column)
    (fun k _ => by simpa only [Pi.mul_apply] using!
      (hfirstEntry row k).mul (hsecondEntry k column)) index]
  simp_rw [partialDerivative_mul (hfirstEntry _ _) (hsecondEntry _ _), Finset.sum_add_distrib]

theorem det_contDiffAt {metric : MetricField} {point : SurfacePoint}
    (hmetric : ∀ row column, ContDiffAt ℝ ∞ (fun other => metric other row column) point) :
    ContDiffAt ℝ ∞ (fun other => (metric other).det) point := by
  classical
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun permutation _ =>
    contDiffAt_const.mul (contDiffAt_prod fun index _ => hmetric (permutation index) index)

theorem adjugate_entry_contDiffAt {metric : MetricField} {point : SurfacePoint}
    (hmetric : ∀ row column, ContDiffAt ℝ ∞ (fun other => metric other row column) point)
    (row column : Fin 2) :
    ContDiffAt ℝ ∞ (fun other => (metric other).adjugate row column) point := by
  simp only [Matrix.adjugate_apply]
  apply det_contDiffAt (metric := fun other => (metric other).updateRow column (Pi.single row (1 : ℝ)))
  intro first second
  by_cases hfirst : first = column
  · subst first
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simpa only [Matrix.updateRow_ne hfirst] using hmetric first second

theorem inverse_contDiffAt {metric : MetricField} {point : SurfacePoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hdet : (metric point).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun other => (metric other)⁻¹) point := by
  have hentry (row column : Fin 2) :
      ContDiffAt ℝ ∞ (fun other => metric other row column) point :=
    by simpa +instances only [entryMap, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply] using! (entryMap row column).contDiff.contDiffAt.comp point hmetric
  apply contDiffAt_pi.mpr
  intro row
  apply contDiffAt_pi.mpr
  intro column
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact ((det_contDiffAt hentry).inv hdet).mul (adjugate_entry_contDiffAt hentry row column)

theorem metricPartial_inverse {metric : MetricField} {point : SurfacePoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hdet : (metric point).det ≠ 0) (index : Fin 2) :
    metricPartial index (fun other => (metric other)⁻¹) point =
      -((metric point)⁻¹ * metricPartial index metric point * (metric point)⁻¹) := by
  have hdiff := hmetric.differentiableAt (by simp)
  have hinverse := (inverse_contDiffAt hmetric hdet).differentiableAt (by simp)
  have hentry (row column : Fin 2) :
      ContDiffAt ℝ ∞ (fun other => metric other row column) point :=
    by simpa +instances only [entryMap, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply] using! (entryMap row column).contDiff.contDiffAt.comp point hmetric
  have hnonzero : ∀ᶠ other in 𝓝 point, (metric other).det ≠ 0 :=
    (det_contDiffAt hentry).continuousAt.eventually (isOpen_compl_singleton.mem_nhds hdet)
  have hzero : metricPartial index (fun other => (metric other)⁻¹ * metric other) point = 0 := by
    ext row column
    have hequal : (fun other => ((metric other)⁻¹ * metric other) row column) =ᶠ[𝓝 point]
        (fun _ => (1 : MetricMatrix) row column) :=
      hnonzero.mono fun other hother => congrArg (fun matrix : MetricMatrix => matrix row column)
        (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hother))
    have h := congrArg (fun derivative : SurfacePoint →L[ℝ] ℝ => derivative (direction index))
      hequal.fderiv_eq
    simpa [metricPartial, partialDerivative] using h
  rw [metricPartial_mul hinverse hdiff] at hzero
  have hmul := congrArg (fun matrix : MetricMatrix => matrix * (metric point)⁻¹) hzero
  rw [add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
    mul_one, zero_mul] at hmul
  exact eq_neg_of_add_eq_zero_left hmul

theorem partialDerivative_det_adjugate {metric : MetricField} {point : SurfacePoint}
    (hmetric : DifferentiableAt ℝ metric point) (index : Fin 2) :
    partialDerivative index (fun other => (metric other).det) point =
      ∑ row, ∑ column, (metric point).adjugate column row *
        partialDerivative index (fun other => metric other row column) point := by
  have hentry (row column : Fin 2) : HasFDerivAt (𝕜 := ℝ)
      (fun other => metric other row column)
      (fderiv ℝ (fun other => metric other row column) point) point :=
    by simpa +instances only [entryMap, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply] using! ((entryMap row column).differentiableAt.comp point hmetric).hasFDerivAt
  have hpolynomial := ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
  have hdet := hpolynomial.congr_of_eventuallyEq
    (Eventually.of_forall fun other => Matrix.det_fin_two (metric other))
  unfold partialDerivative
  rw [hdet.fderiv]
  simp [Matrix.adjugate_fin_two, Fin.sum_univ_succ, smul_eq_mul]
  ring

theorem partialDerivative_det_inverse {metric : MetricField} {point : SurfacePoint}
    (hmetric : DifferentiableAt ℝ metric point) (hdet : (metric point).det ≠ 0) (index : Fin 2) :
    partialDerivative index (fun other => (metric other).det) point =
      (metric point).det * ∑ row, ∑ column, (metric point)⁻¹ column row *
        partialDerivative index (fun other => metric other row column) point := by
  have hinverse (row column : Fin 2) :
      (metric point).adjugate column row = (metric point).det * (metric point)⁻¹ column row := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    field_simp [hdet]
  rw [partialDerivative_det_adjugate hmetric index]
  simp_rw [hinverse]
  simp only [Finset.mul_sum, mul_assoc]

theorem partialDerivative_sqrt_det {metric : MetricField} {point : SurfacePoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hdet : 0 < (metric point).det) (index : Fin 2) :
    partialDerivative index (fun other => Real.sqrt (metric other).det) point =
      Real.sqrt (metric point).det / 2 *
        ∑ row, ∑ column, (metric point)⁻¹ column row *
          partialDerivative index (fun other => metric other row column) point := by
  have hentry (row column : Fin 2) :
      ContDiffAt ℝ ∞ (fun other => metric other row column) point :=
    by simpa +instances only [entryMap, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply] using! (entryMap row column).contDiff.contDiffAt.comp point hmetric
  have hdetSmooth := det_contDiffAt hentry
  have hdensity := (hdetSmooth.sqrt hdet.ne').differentiableAt (by simp)
  have heventually : ∀ᶠ other in 𝓝 point, 0 < (metric other).det :=
    hdetSmooth.continuousAt.eventually (isOpen_Ioi.mem_nhds hdet)
  have hequal : (fun other => Real.sqrt (metric other).det * Real.sqrt (metric other).det) =ᶠ[𝓝 point]
      (fun other => (metric other).det) := by
    filter_upwards [heventually] with other hother
    simpa only [sq] using Real.sq_sqrt hother.le
  have hderivative := congrArg (fun derivative : SurfacePoint →L[ℝ] ℝ => derivative (direction index))
    hequal.fderiv_eq
  change partialDerivative index (fun other => Real.sqrt (metric other).det *
      Real.sqrt (metric other).det) point = partialDerivative index (fun other => (metric other).det)
        point at hderivative
  rw [partialDerivative_mul hdensity hdensity index,
    partialDerivative_det_inverse (hmetric.differentiableAt (by simp)) hdet.ne' index] at hderivative
  have hpositive := Real.sqrt_pos.mpr hdet
  apply mul_left_cancel₀ hpositive.ne'
  calc
    _ = (metric point).det *
        (∑ row, ∑ column, (metric point)⁻¹ column row *
          partialDerivative index (fun other => metric other row column) point) / 2 := by
      linarith
    _ = _ := by
      conv_lhs => rw [← Real.sq_sqrt hdet.le]
      ring

end

end JSPPenrose.SurfaceCalculus
