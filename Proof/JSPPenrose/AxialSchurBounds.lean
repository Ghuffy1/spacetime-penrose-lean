module

public import JSPPenrose.AxialSchurFactor
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Algebra.Order.Star.Real

/-!
The axial rank modification has an explicit inverse. A quadratic upper
bound for the original inverse gives a transverse bound independent of
the axial weight and a linear lower bound for the axial remainder.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AxialSchur

noncomputable section

open Matrix
open scoped Matrix

private theorem rank_one_apply (column vector : Vector3) :
    Matrix.vecMulVec column column *ᵥ vector = (vector ⬝ᵥ column) • column := by
  ext row
  change (∑ col, (column row * column col) * vector col) =
    (vector ⬝ᵥ column) * column row
  calc
    _ = column row * (column ⬝ᵥ vector) := by
      simp only [dotProduct, Finset.mul_sum, mul_assoc]
    _ = _ := by rw [dotProduct_comm column vector]; ring

theorem modifiedMatrix_inverse (matrix : Matrix3) (hmatrix : matrix.PosDef)
    (axialWeight : ℝ) (hpositive : 0 < axialWeight) :
    (modifiedMatrix matrix axialWeight)⁻¹ = matrix⁻¹ +
      ((axialWeight⁻¹ - 1) / matrix 0 0) •
        Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1) := by
  letI := hmatrix.isUnit.invertible
  let axis : Vector3 := Pi.single 0 1
  let column := matrix.col 0
  let correction := (axialWeight⁻¹ - 1) / matrix 0 0
  let defect := (1 - axialWeight) / matrix 0 0
  have hdiagonal : 0 < matrix 0 0 := hmatrix.diag_pos
  have hrow : column ᵥ* matrix⁻¹ = axis := by
    ext col
    change (∑ row, matrix row 0 * matrix⁻¹ row col) = axis col
    have hsymmetric (row : Fin 3) : matrix row 0 = matrix 0 row := by
      simpa only [star_trivial] using hmatrix.isHermitian.apply 0 row
    simp_rw [hsymmetric]
    change (matrix * matrix⁻¹) 0 col = axis col
    rw [Matrix.mul_inv_of_invertible]
    simp [axis, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hcolumn : matrix *ᵥ axis = column := Matrix.mulVec_single_one matrix 0
  have hpair : column ⬝ᵥ axis = matrix 0 0 := by
    simp only [axis, column, dotProduct_single_one, Matrix.col_apply]
  have hidentity : modifiedMatrix matrix axialWeight *
      (matrix⁻¹ + correction • Matrix.vecMulVec axis axis) = 1 := by
    rw [modifiedMatrix, mul_add, sub_mul, Matrix.mul_smul, sub_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_inv_of_invertible,
      Matrix.vecMulVec_mul, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul_vecMulVec, hrow, hcolumn, hpair]
    ext row col
    change (1 : Matrix3) row col - defect * (column row * axis col) +
      correction * (column row * axis col - defect *
        (column row * (matrix 0 0 * axis col))) = (1 : Matrix3) row col
    dsimp only [defect, correction]
    field_simp [hdiagonal.ne', hpositive.ne'] <;> ring
  exact Matrix.inv_eq_right_inv hidentity

theorem axialRemainder_eq_inv_entry (matrix : Matrix3) (hmatrix : matrix.PosDef) :
    axialRemainder matrix = (matrix⁻¹ 0 0)⁻¹ := by
  letI := hmatrix.isUnit.invertible
  let firstRoot := Real.sqrt (matrix 1 1)
  let ratio := matrix 1 2 / firstRoot
  let secondRoot := Real.sqrt (matrix 2 2 - ratio ^ 2)
  let firstAxial := matrix 0 1 / firstRoot
  let secondAxial := (matrix 0 2 - firstAxial * ratio) / secondRoot
  let vector : Vector3 :=
    ![1, -firstAxial / firstRoot + secondAxial * ratio / (firstRoot * secondRoot),
      -secondAxial / secondRoot]
  have hfactor := positive_matrix_factor matrix hmatrix
  have hfirst : 0 < firstRoot := hfactor.1
  have hsecond : 0 < secondRoot := hfactor.2.1
  have hfirstColumn : firstColumn matrix = ![firstAxial, firstRoot, ratio] := rfl
  have hsecondColumn : secondColumn matrix = ![secondAxial, 0, secondRoot] := rfl
  have hfirstPairing : vector ⬝ᵥ firstColumn matrix = 0 := by
    rw [hfirstColumn]
    simp [vector, dotProduct, Fin.sum_univ_succ] <;>
      field_simp [hfirst.ne', hsecond.ne'] <;> ring
  have hsecondPairing : vector ⬝ᵥ secondColumn matrix = 0 := by
    rw [hsecondColumn]
    simp [vector, dotProduct, Fin.sum_univ_succ] <;>
      field_simp [hsecond.ne'] <;> ring
  have haxisPairing : vector ⬝ᵥ (![1, 0, 0] : Vector3) = 1 := by
    simp [vector, dotProduct, Fin.sum_univ_succ]
  have hproduct : matrix *ᵥ vector = axialRemainder matrix •
      (Pi.single 0 1 : Vector3) := by
    conv_lhs => rw [hfactor.2.2.2]
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      rank_one_apply, rank_one_apply, rank_one_apply,
      hfirstPairing, hsecondPairing, haxisPairing]
    ext row
    fin_cases row <;> simp
  have hback := congrArg (fun other : Vector3 => matrix⁻¹ *ᵥ other) hproduct
  rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_single_one] at hback
  have hentry : axialRemainder matrix * matrix⁻¹ 0 0 = 1 := by
    simpa only [vector, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
      Matrix.col_apply] using (congrFun hback (0 : Fin 3)).symm
  have hentryPositive : 0 < matrix⁻¹ 0 0 :=
    (Matrix.posDef_inv_iff.mpr hmatrix).diag_pos
  simpa only [one_div] using (eq_div_iff hentryPositive.ne').mpr hentry

theorem modified_axialRemainder_formula (matrix : Matrix3) (hmatrix : matrix.PosDef)
    (axialWeight : ℝ) (hpositive : 0 < axialWeight) (hupper : axialWeight ≤ 1) :
    axialRemainder (modifiedMatrix matrix axialWeight) =
      (matrix⁻¹ 0 0 + (axialWeight⁻¹ - 1) / matrix 0 0)⁻¹ := by
  rw [axialRemainder_eq_inv_entry _
    (modifiedMatrix_posDef matrix hmatrix axialWeight hpositive hupper),
    modifiedMatrix_inverse matrix hmatrix axialWeight hpositive]
  simp [Matrix.vecMulVec, Pi.single_apply]

theorem quadratic_lower_of_inverse_upper (matrix : Matrix3) (hmatrix : matrix.PosDef)
    (upperBound : ℝ) (hupper : ∀ vector : Vector3,
      vector ⬝ᵥ (matrix⁻¹ *ᵥ vector) ≤ upperBound * (vector ⬝ᵥ vector))
    (vector : Vector3) :
    vector ⬝ᵥ vector ≤ upperBound * (vector ⬝ᵥ (matrix *ᵥ vector)) := by
  letI := hmatrix.isUnit.invertible
  by_cases hzero : vector = 0
  · simp [hzero]
  have hnorm : 0 < vector ⬝ᵥ vector := by
    simpa only [star_trivial] using (Matrix.dotProduct_star_self_pos_iff.mpr hzero)
  have hquadratic : 0 < vector ⬝ᵥ (matrix *ᵥ vector) := by
    simpa only [star_trivial] using hmatrix.dotProduct_mulVec_pos hzero
  have hsolve : matrix *ᵥ (matrix⁻¹ *ᵥ vector) = vector := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hcauchy : (vector ⬝ᵥ vector) ^ 2 ≤
      (vector ⬝ᵥ (matrix *ᵥ vector)) * (vector ⬝ᵥ (matrix⁻¹ *ᵥ vector)) := by
    simpa only [star_trivial, hsolve, pow_two, dotProduct_comm] using
      hmatrix.star_dotProduct_mulVec_mul_le vector (matrix⁻¹ *ᵥ vector)
  have hscaled := mul_le_mul_of_nonneg_left (hupper vector) hquadratic.le
  have hcancel : (vector ⬝ᵥ vector) * (vector ⬝ᵥ vector) ≤
      (upperBound * (vector ⬝ᵥ (matrix *ᵥ vector))) * (vector ⬝ᵥ vector) := by
    nlinarith [hcauchy, hscaled]
  exact (mul_le_mul_iff_left₀ hnorm).mp hcancel

theorem modified_axialRemainder_lower (matrix : Matrix3) (hmatrix : matrix.PosDef)
    (axialWeight upperBound : ℝ) (hpositive : 0 < axialWeight)
    (hweight : axialWeight ≤ 1) (hbound : 0 < upperBound)
    (hupper : ∀ vector : Vector3,
      vector ⬝ᵥ (matrix⁻¹ *ᵥ vector) ≤ upperBound * (vector ⬝ᵥ vector)) :
    axialWeight / upperBound ≤ axialRemainder (modifiedMatrix matrix axialWeight) := by
  let axis : Vector3 := Pi.single 0 1
  have hdiagonal : 0 < matrix 0 0 := hmatrix.diag_pos
  have hinversePositive : 0 < matrix⁻¹ 0 0 :=
    (Matrix.posDef_inv_iff.mpr hmatrix).diag_pos
  have hinverseUpper : matrix⁻¹ 0 0 ≤ upperBound := by
    simpa [axis, Matrix.mulVec_single_one, Matrix.col_apply] using hupper axis
  have hcauchy : 1 ≤ matrix 0 0 * matrix⁻¹ 0 0 := by
    letI := hmatrix.isUnit.invertible
    have hsolve : matrix *ᵥ (matrix⁻¹ *ᵥ axis) = axis := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
    have h := hmatrix.star_dotProduct_mulVec_mul_le axis (matrix⁻¹ *ᵥ axis)
    simp only [star_trivial, hsolve] at h
    simpa [axis, Matrix.mulVec_single_one, Matrix.col_apply] using h
  have hreciprocal : (matrix 0 0)⁻¹ ≤ matrix⁻¹ 0 0 := by
    rw [← one_div]
    apply (div_le_iff₀ hdiagonal).mpr
    simpa only [one_div, mul_comm] using hcauchy
  have hcorrection : 0 ≤ axialWeight⁻¹ - 1 :=
    sub_nonneg.mpr ((one_le_inv₀ hpositive).mpr hweight)
  have hsum : matrix⁻¹ 0 0 + (axialWeight⁻¹ - 1) / matrix 0 0 ≤
      upperBound / axialWeight := by
    have hscaled := mul_le_mul_of_nonneg_left
      (hreciprocal.trans hinverseUpper) hcorrection
    rw [div_eq_mul_inv]
    have halgebra : upperBound / axialWeight =
        upperBound + (axialWeight⁻¹ - 1) * upperBound := by
      rw [div_eq_mul_inv]
      ring
    rw [halgebra]
    exact add_le_add hinverseUpper hscaled
  have hsumPositive : 0 < matrix⁻¹ 0 0 + (axialWeight⁻¹ - 1) / matrix 0 0 :=
    add_pos_of_pos_of_nonneg hinversePositive (div_nonneg hcorrection hdiagonal.le)
  rw [modified_axialRemainder_formula matrix hmatrix axialWeight hpositive hweight]
  rw [← one_div (matrix⁻¹ 0 0 + (axialWeight⁻¹ - 1) / matrix 0 0)]
  apply (le_div_iff₀ hsumPositive).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hbound).mpr
  have hscaled := mul_le_mul_of_nonneg_left hsum hpositive.le
  have halgebra : axialWeight * (upperBound / axialWeight) = upperBound := by
    field_simp [hpositive.ne']
  rw [halgebra] at hscaled
  nlinarith [hscaled]

theorem modified_transverse_lower (matrix : Matrix3) (hmatrix : matrix.PosDef)
    (axialWeight upperBound : ℝ) (hpositive : 0 < axialWeight)
    (hbound : 0 < upperBound)
    (hupper : ∀ vector : Vector3,
      vector ⬝ᵥ (matrix⁻¹ *ᵥ vector) ≤ upperBound * (vector ⬝ᵥ vector))
    (vector : Fin 2 → ℝ) :
    vector ⬝ᵥ vector ≤ upperBound *
      (vector ⬝ᵥ (transverseBlock (modifiedMatrix matrix axialWeight) *ᵥ vector)) := by
  let pairing := matrix 0 1 * vector 0 + matrix 0 2 * vector 1
  let completion : Vector3 := ![-pairing / matrix 0 0, vector 0, vector 1]
  have hdiagonal : 0 < matrix 0 0 := hmatrix.diag_pos
  have hsymmetric (row col : Fin 3) : matrix col row = matrix row col := by
    simpa only [star_trivial] using hmatrix.isHermitian.apply row col
  have hnorm : vector ⬝ᵥ vector ≤ completion ⬝ᵥ completion := by
    simp [completion, dotProduct, Fin.sum_univ_succ] <;>
      nlinarith [sq_nonneg (-pairing / matrix 0 0)]
  have hformula :
      vector ⬝ᵥ (transverseBlock (modifiedMatrix matrix axialWeight) *ᵥ vector) =
        completion ⬝ᵥ (matrix *ᵥ completion) +
          axialWeight / matrix 0 0 * pairing ^ 2 := by
    simp [completion, transverseBlock, modifiedMatrix, pairing, dotProduct,
      Matrix.mulVec, Matrix.submatrix, Matrix.col_apply, Matrix.vecMulVec,
      Fin.sum_univ_succ, hsymmetric 0 1, hsymmetric 0 2, hsymmetric 1 2] <;>
      field_simp [hdiagonal.ne'] <;> ring
  have hquadratic : completion ⬝ᵥ (matrix *ᵥ completion) ≤
      vector ⬝ᵥ (transverseBlock (modifiedMatrix matrix axialWeight) *ᵥ vector) := by
    rw [hformula]
    exact le_add_of_nonneg_right
      (mul_nonneg (div_nonneg hpositive.le hdiagonal.le) (sq_nonneg pairing))
  exact hnorm.trans ((quadratic_lower_of_inverse_upper matrix hmatrix upperBound
    hupper completion).trans (mul_le_mul_of_nonneg_left hquadratic hbound.le))

end

end JSPPenrose.AxialSchur
