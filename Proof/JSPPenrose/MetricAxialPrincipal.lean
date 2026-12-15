module

public import JSPPenrose.AxisProjectionError
public import JSPPenrose.CoordinateCovariantHessian
public import JSPPenrose.DifferentiatedNondivergenceSource

/-! The normalized metric axial matrix is uniformly close to the Euclidean axial matrix. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open NormedSpace
open scoped BigOperators RealInnerProductSpace Matrix.Norms.Elementwise
open CompactFlatHessian

def metricAxialPrincipal (inverseMetric : CovariantTensor) (coefficient : ℝ)
    (covector : SpatialPoint) : CovariantTensor :=
  inverseMetric - ((1 - coefficient) /
    ⟪Elliptic.matrixCLM inverseMetric covector, covector⟫) •
      axialProjection (Elliptic.matrixCLM inverseMetric covector)

theorem metricAxialPrincipal_zero (inverseMetric : CovariantTensor) (coefficient : ℝ) :
    metricAxialPrincipal inverseMetric coefficient 0 = inverseMetric := by
  simp only [metricAxialPrincipal, map_zero, inner_zero_left, div_zero, zero_smul, sub_zero]

theorem metricAxialPrincipal_smul (inverseMetric : CovariantTensor) (coefficient : ℝ)
    (covector : SpatialPoint) (factor : ℝ) (hfactor : factor ≠ 0) :
    metricAxialPrincipal inverseMetric coefficient (factor • covector) =
      metricAxialPrincipal inverseMetric coefficient covector := by
  ext row column
  simp only [metricAxialPrincipal, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    map_smul, real_inner_smul_left, real_inner_smul_right, axialProjection, PiLp.smul_apply]
  by_cases hquadratic : ⟪Elliptic.matrixCLM inverseMetric covector, covector⟫ = 0
  · simp only [hquadratic, mul_zero, div_zero, zero_mul]
  · field_simp [hfactor, hquadratic]


theorem metricAxialPrincipal_normalize (inverseMetric : CovariantTensor) (coefficient : ℝ)
    (covector : SpatialPoint) :
    metricAxialPrincipal inverseMetric coefficient covector =
      metricAxialPrincipal inverseMetric coefficient (normalize covector) := by
  by_cases hcovector : covector = 0
  · simp only [hcovector, normalize_zero_eq_zero]
  · have hnorm : ‖covector‖ ≠ 0 := norm_ne_zero_iff.mpr hcovector
    have h := metricAxialPrincipal_smul inverseMetric coefficient (normalize covector) ‖covector‖ hnorm
    simpa only [norm_smul_normalize] using h

private theorem unit_metric_rank_one_entry_bound
    (inverseMetric : CovariantTensor) (axis : SpatialPoint) (haxis : ‖axis‖ = 1)
    (error : ℝ) (herror : 0 ≤ error) (hsmall : error ≤ 1 / 2)
    (hclose : ‖Elliptic.matrixCLM inverseMetric - 1‖ ≤ error)
    (row column : SpatialIndex) :
    |(Elliptic.matrixCLM inverseMetric axis row * Elliptic.matrixCLM inverseMetric axis column) /
        ⟪Elliptic.matrixCLM inverseMetric axis, axis⟫ - axis row * axis column| ≤ 8 * error := by
  let image := Elliptic.matrixCLM inverseMetric axis
  let quadratic := ⟪image, axis⟫
  have hdifference : ‖image - axis‖ ≤ error := by
    have h := (Elliptic.matrixCLM inverseMetric - 1).le_opNorm axis
    simpa only [sub_apply, one_apply_eq_self, haxis, mul_one]
      using h.trans (mul_le_mul_of_nonneg_right hclose (norm_nonneg axis))
  have himage : ‖image‖ ≤ 2 := by
    have htriangle : ‖image‖ ≤ ‖image - axis‖ + ‖axis‖ := norm_le_norm_sub_add _ _
    linarith
  have haxisEntry (direction : SpatialIndex) : |axis direction| ≤ 1 := by
    simpa only [Real.norm_eq_abs, haxis] using PiLp.norm_apply_le axis direction
  have himageEntry (direction : SpatialIndex) : |image direction| ≤ 2 := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le image direction).trans himage
  have hdifferenceEntry (direction : SpatialIndex) : |image direction - axis direction| ≤ error := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (image - axis) direction).trans hdifference
  have hquadratic : |quadratic - 1| ≤ error := by
    have ha : inner ℝ axis axis = 1 := by rw [real_inner_self_eq_norm_sq,haxis,one_pow]
    have hid : quadratic-1 = inner ℝ (image-axis) axis := by rw [inner_sub_left,ha]
    rw [hid]
    exact (abs_real_inner_le_norm _ _).trans (by simpa only [haxis,mul_one] using hdifference)
  have hquadraticLower : 1 / 2 ≤ quadratic := by linarith [(abs_le.mp hquadratic).1]
  have hquadraticPositive : 0 < quadratic := by linarith
  have hproduct : |image row * image column - axis row * axis column| ≤ 3 * error := by
    have hidentity : image row * image column - axis row * axis column =
        image row * (image column - axis column) + (image row - axis row) * axis column := by ring
    rw [hidentity]
    calc
      _ ≤ |image row * (image column - axis column)| +
          |(image row - axis row) * axis column| := abs_add_le _ _
      _ = |image row| * |image column - axis column| +
          |image row - axis row| * |axis column| := by rw [abs_mul, abs_mul]
      _ ≤ 2 * error + error * 1 := add_le_add
        (mul_le_mul (himageEntry row) (hdifferenceEntry column) (abs_nonneg _) (by norm_num))
        (mul_le_mul (hdifferenceEntry row) (haxisEntry column) (abs_nonneg _) herror)
      _ = _ := by ring
  have haxisProduct : |axis row * axis column| ≤ 1 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul (haxisEntry row) (haxisEntry column)
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hnumerator : |image row * image column - quadratic * (axis row * axis column)| ≤
      4 * error := by
    have hidentity : image row * image column - quadratic * (axis row * axis column) =
        (image row * image column - axis row * axis column) +
          (1 - quadratic) * (axis row * axis column) := by ring
    rw [hidentity]
    calc
      _ ≤ |image row * image column - axis row * axis column| +
          |(1 - quadratic) * (axis row * axis column)| := abs_add_le _ _
      _ ≤ 3 * error + error * 1 := add_le_add hproduct (by
        rw [abs_mul]
        exact mul_le_mul (by simpa only [abs_sub_comm] using hquadratic)
          haxisProduct (abs_nonneg _) herror)
      _ = _ := by ring
  have hidentity : image row * image column / quadratic - axis row * axis column =
      (image row * image column - quadratic * (axis row * axis column)) / quadratic := by
    field_simp [ne_of_gt hquadraticPositive]
  change |image row * image column / quadratic - axis row * axis column| ≤ 8 * error
  rw [hidentity, abs_div, abs_of_pos hquadraticPositive]
  apply (div_le_iff₀ hquadraticPositive).mpr
  nlinarith [mul_le_mul_of_nonneg_left hquadraticLower herror]

theorem metric_axial_entry_difference_le
    (inverseMetric : CovariantTensor) (coefficient : ℝ)
    (hcoefficient : 0 ≤ coefficient) (hcoefficientUpper : coefficient ≤ 1)
    (covector : SpatialPoint) (error : ℝ) (herror : 0 ≤ error) (hsmall : error ≤ 1 / 2)
    (hclose : ‖Elliptic.matrixCLM inverseMetric - 1‖ ≤ error)
    (row column : SpatialIndex) :
    |metricAxialPrincipal inverseMetric coefficient covector row column -
        axialPrincipalMatrix coefficient (normalize covector) row column| ≤ 9 * error := by
  have hmatrix : ‖inverseMetric - 1‖ ≤ error := by
    have h : ‖inverseMetric - 1‖ ≤ ‖Elliptic.matrixCLM inverseMetric - 1‖ := by
      simpa only [Elliptic.matrixCLM, map_sub, map_one] using
        matrix_norm_le_operator_norm (inverseMetric - 1)
    exact h.trans hclose
  have hentry : |inverseMetric row column - (1 : CovariantTensor) row column| ≤ error := by
    simpa only [Matrix.sub_apply, Real.norm_eq_abs] using
      (Matrix.norm_apply_le_norm (inverseMetric - 1) (i := row) (j := column)).trans hmatrix
  by_cases hcovector : covector = 0
  · have hbound : error ≤ 9 * error := by linarith
    simpa only [hcovector, metricAxialPrincipal_zero, normalize_zero_eq_zero,
      axialPrincipalMatrix, axialProjection, PiLp.zero_apply, mul_zero, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, sub_zero] using hentry.trans hbound
  · rw [metricAxialPrincipal_normalize]
    have hunit : ‖normalize covector‖ = 1 := norm_normalize hcovector
    have hrank := unit_metric_rank_one_entry_bound inverseMetric (normalize covector) hunit
      error herror hsmall hclose row column
    have hfactor : |1 - coefficient| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hcoefficientUpper)]
      linarith
    have hidentity :
        metricAxialPrincipal inverseMetric coefficient (normalize covector) row column -
          axialPrincipalMatrix coefficient (normalize covector) row column =
        (inverseMetric row column - (1 : CovariantTensor) row column) -
          (1 - coefficient) *
            ((Elliptic.matrixCLM inverseMetric (normalize covector) row *
              Elliptic.matrixCLM inverseMetric (normalize covector) column) /
                ⟪Elliptic.matrixCLM inverseMetric (normalize covector), normalize covector⟫ -
              normalize covector row * normalize covector column) := by
      simp only [metricAxialPrincipal, axialPrincipalMatrix, axialProjection, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hidentity]
    calc
      _ ≤ |inverseMetric row column - (1 : CovariantTensor) row column| +
          |(1 - coefficient) *
            ((Elliptic.matrixCLM inverseMetric (normalize covector) row *
              Elliptic.matrixCLM inverseMetric (normalize covector) column) /
                ⟪Elliptic.matrixCLM inverseMetric (normalize covector), normalize covector⟫ -
              normalize covector row * normalize covector column)| := abs_sub _ _
      _ ≤ error + 1 * (8 * error) := add_le_add hentry (by
        rw [abs_mul]
        exact mul_le_mul hfactor hrank (abs_nonneg _) (by norm_num))
      _ = _ := by ring

theorem metric_axial_frobenius_difference_le
    (inverseMetric : CovariantTensor) (coefficient : ℝ)
    (hcoefficient : 0 ≤ coefficient) (hcoefficientUpper : coefficient ≤ 1)
    (covector : SpatialPoint) (error : ℝ) (herror : 0 ≤ error) (hsmall : error ≤ 1 / 2)
    (hclose : ‖Elliptic.matrixCLM inverseMetric - 1‖ ≤ error) :
    (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      (metricAxialPrincipal inverseMetric coefficient covector row column -
        axialPrincipalMatrix coefficient (normalize covector) row column) ^ 2) ≤
      729 * error ^ 2 := by
  have hentry (row column : SpatialIndex) :
      (metricAxialPrincipal inverseMetric coefficient covector row column -
        axialPrincipalMatrix coefficient (normalize covector) row column) ^ 2 ≤ (9 * error) ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
      (metric_axial_entry_difference_le inverseMetric coefficient hcoefficient hcoefficientUpper
        covector error herror hsmall hclose row column)
    simpa only [sq_abs] using h
  calc
    _ ≤ ∑ _row : SpatialIndex, ∑ _column : SpatialIndex, (9 * error) ^ 2 :=
      Finset.sum_le_sum fun row _ => Finset.sum_le_sum fun column _ => hentry row column
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem metric_axial_contraction_difference_sq_le
    (inverseMetric : CovariantTensor) (coefficient : ℝ)
    (hcoefficient : 0 ≤ coefficient) (hcoefficientUpper : coefficient ≤ 1)
    (covector : SpatialPoint) (error : ℝ) (herror : 0 ≤ error) (hsmall : error ≤ 1 / 2)
    (hclose : ‖Elliptic.matrixCLM inverseMetric - 1‖ ≤ error) (hessian : CovariantTensor) :
    (matrixContraction (metricAxialPrincipal inverseMetric coefficient covector -
      axialPrincipalMatrix coefficient (normalize covector)) hessian) ^ 2 ≤
      729 * error ^ 2 * ∑ row : SpatialIndex, ∑ column : SpatialIndex, hessian row column ^ 2 := by
  exact (matrix_contraction_sq_le_frobenius _ _).trans
    (mul_le_mul_of_nonneg_right
      (by simpa only [Matrix.sub_apply] using (metric_axial_frobenius_difference_le
        inverseMetric coefficient hcoefficient hcoefficientUpper covector error herror hsmall hclose))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))

end

end JSPPenrose
