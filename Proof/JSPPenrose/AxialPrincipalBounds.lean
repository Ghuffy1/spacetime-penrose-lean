module

public import JSPPenrose.AxisProjectionError

/-! The exact Frobenius defect and entry bound of the axial principal matrix. -/

@[expose] public section

noncomputable section

namespace JSPPenrose

open scoped BigOperators

theorem axial_principal_defect_square (coefficient : ℝ) (axis : SpatialPoint) :
    (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      (axialPrincipalMatrix coefficient axis row column - (1 : CovariantTensor) row column) ^ 2) =
      (1 - coefficient) ^ 2 * (‖axis‖ ^ 2) ^ 2 := by
  have hentry (row column : SpatialIndex) :
      axialPrincipalMatrix coefficient axis row column - (1 : CovariantTensor) row column =
      -(1 - coefficient) * axis row * axis column := by
    simp only [axialPrincipalMatrix, axialProjection, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  calc
    _ = (1 - coefficient) ^ 2 *
        ((∑ index : SpatialIndex, axis index ^ 2) * (∑ index : SpatialIndex, axis index ^ 2)) := by
      simp only [hentry, mul_pow, neg_sq, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      apply Finset.sum_congr rfl
      intro row _
      apply Finset.sum_congr rfl
      intro column _
      ring
    _ = _ := by rw [← EuclideanSpace.real_norm_sq_eq]; ring

theorem axial_principal_defect_le
    (coefficient lower : ℝ) (hlower : lower ≤ coefficient) (hupper : coefficient ≤ 1)
    (axis : SpatialPoint) (haxis : ‖axis‖ ≤ 1) :
    (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      (axialPrincipalMatrix coefficient axis row column - (1 : CovariantTensor) row column) ^ 2) ≤
      (1 - lower) ^ 2 := by
  rw [axial_principal_defect_square]
  have haxisSquare : ‖axis‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg axis]
  have haxisFourth : (‖axis‖ ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖axis‖]
  have hcoefficient : (1 - coefficient) ^ 2 ≤ (1 - lower) ^ 2 := by
    nlinarith
  calc
    _ ≤ (1 - coefficient) ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left haxisFourth (sq_nonneg _)
    _ ≤ _ := by simpa only [mul_one] using hcoefficient

theorem axial_principal_entry_abs_le_two
    (coefficient : ℝ) (hcoefficient : 0 ≤ coefficient) (hupper : coefficient ≤ 1)
    (axis : SpatialPoint) (haxis : ‖axis‖ ≤ 1) (row column : SpatialIndex) :
    |axialPrincipalMatrix coefficient axis row column| ≤ 2 := by
  have hrow : |axis row| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le axis row).trans haxis
  have hcolumn : |axis column| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le axis column).trans haxis
  have hidentity : |(1 : CovariantTensor) row column| ≤ 1 := by
    by_cases hequal : row = column <;> simp [Matrix.one_apply, hequal]
  have hweight : |1 - coefficient| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hupper)]
    linarith
  have hproduct : |(1 - coefficient) * (axis row * axis column)| ≤ 1 := by
    rw [abs_mul, abs_mul]
    have houter := mul_le_mul hrow hcolumn (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have h := mul_le_mul hweight houter (by positivity) (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [one_mul] using h
  change |(1 : CovariantTensor) row column - (1 - coefficient) * (axis row * axis column)| ≤ 2
  exact (abs_sub _ _).trans (by linarith)

end JSPPenrose
