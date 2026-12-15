module

public import JSPPenrose.AxisDirectionMeasure
public import JSPPenrose.CompactCordesL2

/-! Entrywise and Frobenius control of the axial principal-matrix error. -/

@[expose] public section

noncomputable section

namespace JSPPenrose

open CompactFlatHessian
open scoped BigOperators

def axialProjection (axis : SpatialPoint) : CovariantTensor :=
  fun row column => axis row * axis column

def axialPrincipalMatrix (coefficient : ℝ) (axis : SpatialPoint) : CovariantTensor :=
  1 - (1 - coefficient) • axialProjection axis

theorem axial_projection_entry_difference_le
    (first second : SpatialPoint) (hfirst : ‖first‖ ≤ 1) (hsecond : ‖second‖ ≤ 1)
    (row column : SpatialIndex) :
    |axialProjection first row column - axialProjection second row column| ≤
      2 * ‖first - second‖ := by
  have hfirstEntry : |first row| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le first row).trans hfirst
  have hsecondEntry : |second column| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le second column).trans hsecond
  have hdifferenceRow : |first row - second row| ≤ ‖first - second‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (first - second) row
  have hdifferenceColumn : |first column - second column| ≤ ‖first - second‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (first - second) column
  have hidentity : axialProjection first row column - axialProjection second row column =
      first row * (first column - second column) + (first row - second row) * second column := by
    dsimp only [axialProjection]
    ring
  rw [hidentity]
  calc
    _ ≤ |first row * (first column - second column)| +
        |(first row - second row) * second column| := abs_add_le _ _
    _ = |first row| * |first column - second column| +
        |first row - second row| * |second column| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * ‖first - second‖ + ‖first - second‖ * 1 :=
      add_le_add
        (mul_le_mul hfirstEntry hdifferenceColumn (abs_nonneg _) (by norm_num))
        (mul_le_mul hdifferenceRow hsecondEntry (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem axial_principal_entry_difference_le
    (coefficient : ℝ) (hcoefficient : 0 ≤ coefficient) (hcoefficientUpper : coefficient ≤ 1)
    (first second : SpatialPoint) (hfirst : ‖first‖ ≤ 1) (hsecond : ‖second‖ ≤ 1)
    (row column : SpatialIndex) :
    |axialPrincipalMatrix coefficient first row column -
        axialPrincipalMatrix coefficient second row column| ≤ 2 * ‖first - second‖ := by
  have hidentity : axialPrincipalMatrix coefficient first row column -
        axialPrincipalMatrix coefficient second row column =
      -(1 - coefficient) * (axialProjection first row column - axialProjection second row column) := by
    simp only [axialPrincipalMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hidentity, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hcoefficientUpper)]
  have hsmall : 1 - coefficient ≤ 1 := by linarith
  have hproduct := mul_le_mul hsmall
    (axial_projection_entry_difference_le first second hfirst hsecond row column)
    (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  simpa only [one_mul] using hproduct

theorem axial_principal_frobenius_difference_le
    (coefficient : ℝ) (hcoefficient : 0 ≤ coefficient) (hcoefficientUpper : coefficient ≤ 1)
    (first second : SpatialPoint) (hfirst : ‖first‖ ≤ 1) (hsecond : ‖second‖ ≤ 1) :
    (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      (axialPrincipalMatrix coefficient first row column -
        axialPrincipalMatrix coefficient second row column) ^ 2) ≤
      36 * ‖first - second‖ ^ 2 := by
  have hentry (row column : SpatialIndex) :
      (axialPrincipalMatrix coefficient first row column -
        axialPrincipalMatrix coefficient second row column) ^ 2 ≤
      (2 * ‖first - second‖) ^ 2 := by
    have hsquare := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
      (axial_principal_entry_difference_le coefficient hcoefficient hcoefficientUpper
        first second hfirst hsecond row column)
    simpa only [sq_abs] using hsquare
  calc
    _ ≤ ∑ _row : SpatialIndex, ∑ _column : SpatialIndex, (2 * ‖first - second‖) ^ 2 :=
      Finset.sum_le_sum fun row _ => Finset.sum_le_sum fun column _ => hentry row column
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem axial_principal_contraction_error_sq_le
    (coefficient : ℝ) (hcoefficient : 0 ≤ coefficient) (hcoefficientUpper : coefficient ≤ 1)
    (first second : SpatialPoint) (hfirst : ‖first‖ ≤ 1) (hsecond : ‖second‖ ≤ 1)
    (hessian : CovariantTensor) :
    (matrixContraction (axialPrincipalMatrix coefficient first - axialPrincipalMatrix coefficient second)
      hessian) ^ 2 ≤
      36 * ‖first - second‖ ^ 2 *
        (∑ row : SpatialIndex, ∑ column : SpatialIndex, hessian row column ^ 2) := by
  exact (matrix_contraction_sq_le_frobenius _ _).trans
    (mul_le_mul_of_nonneg_right
      (by simpa only [Matrix.sub_apply] using
        (axial_principal_frobenius_difference_le coefficient hcoefficient hcoefficientUpper
          first second hfirst hsecond))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))

end JSPPenrose
