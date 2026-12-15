module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
The rank modification of a positive matrix along its first coordinate has
two explicit transverse factor columns and one positive axial remainder.
The columns use the Cholesky factor of the transverse two by two block.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AxialSchur

noncomputable section

open Matrix
open scoped Matrix

abbrev Matrix3 := Matrix (Fin 3) (Fin 3) ℝ
abbrev Vector3 := Fin 3 → ℝ

def modifiedMatrix (matrix : Matrix3) (axialWeight : ℝ) : Matrix3 :=
  matrix - ((1 - axialWeight) / matrix 0 0) •
    Matrix.vecMulVec (matrix.col 0) (matrix.col 0)

def transverseBlock (matrix : Matrix3) : Matrix (Fin 2) (Fin 2) ℝ :=
  matrix.submatrix Fin.succ Fin.succ

def firstColumn (matrix : Matrix3) : Vector3 :=
  let firstRoot := Real.sqrt (matrix 1 1)
  ![matrix 0 1 / firstRoot, firstRoot, matrix 1 2 / firstRoot]

def secondColumn (matrix : Matrix3) : Vector3 :=
  let firstRoot := Real.sqrt (matrix 1 1)
  let ratio := matrix 1 2 / firstRoot
  let secondRoot := Real.sqrt (matrix 2 2 - ratio ^ 2)
  ![(matrix 0 2 - (matrix 0 1 / firstRoot) * ratio) / secondRoot, 0, secondRoot]

def axialRemainder (matrix : Matrix3) : ℝ :=
  matrix 0 0 - firstColumn matrix 0 ^ 2 - secondColumn matrix 0 ^ 2

private theorem rank_one_quadratic (column vector : Vector3) :
    vector ⬝ᵥ (Matrix.vecMulVec column column *ᵥ vector) =
      (vector ⬝ᵥ column) ^ 2 := by
  change (∑ row, vector row * ∑ col, (column row * column col) * vector col) = _
  calc
    _ = ∑ row, (vector row * column row) * (column ⬝ᵥ vector) := by
      apply Finset.sum_congr rfl
      intro row _
      have hrow : (∑ col, (column row * column col) * vector col) =
          column row * (column ⬝ᵥ vector) := by
        simp only [dotProduct, Finset.mul_sum, mul_assoc]
      rw [hrow]
      ring
    _ = (vector ⬝ᵥ column) * (column ⬝ᵥ vector) := by
      simp only [dotProduct, Finset.sum_mul]
    _ = _ := by rw [dotProduct_comm column vector]; ring

private theorem modified_quadratic (matrix : Matrix3) (axialWeight : ℝ)
    (vector : Vector3) :
    vector ⬝ᵥ (modifiedMatrix matrix axialWeight *ᵥ vector) =
      vector ⬝ᵥ (matrix *ᵥ vector) -
        ((1 - axialWeight) / matrix 0 0) * (vector ⬝ᵥ matrix.col 0) ^ 2 := by
  simp only [modifiedMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, rank_one_quadratic]

theorem modifiedMatrix_posDef (matrix : Matrix3) (hmatrix : matrix.PosDef)
    (axialWeight : ℝ) (hpositive : 0 < axialWeight) (hupper : axialWeight ≤ 1) :
    (modifiedMatrix matrix axialWeight).PosDef := by
  have hdiagonal : 0 < matrix 0 0 := hmatrix.diag_pos
  have hsymmetric (row col : Fin 3) : matrix col row = matrix row col := by
    simpa only [star_trivial] using hmatrix.isHermitian.apply row col
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.ext
    intro row col
    change matrix col row - ((1 - axialWeight) / matrix 0 0) *
        (matrix col 0 * matrix row 0) =
      matrix row col - ((1 - axialWeight) / matrix 0 0) *
        (matrix row 0 * matrix col 0)
    rw [hsymmetric row col]
    ring
  · intro vector hvector
    have hquadratic : 0 < vector ⬝ᵥ (matrix *ᵥ vector) := by
      simpa only [star_trivial] using hmatrix.dotProduct_mulVec_pos hvector
    have hcauchy : (vector ⬝ᵥ matrix.col 0) ^ 2 ≤
        matrix 0 0 * (vector ⬝ᵥ (matrix *ᵥ vector)) := by
      simpa only [star_trivial, Matrix.mulVec_single_one, single_one_dotProduct,
        Matrix.col_apply, pow_two, mul_comm] using
          hmatrix.star_dotProduct_mulVec_mul_le vector (Pi.single 0 1)
    have hcoefficient : 0 ≤ (1 - axialWeight) / matrix 0 0 :=
      div_nonneg (sub_nonneg.mpr hupper) hdiagonal.le
    have hscaled := mul_le_mul_of_nonneg_left hcauchy hcoefficient
    have hcancel : ((1 - axialWeight) / matrix 0 0) *
        (matrix 0 0 * (vector ⬝ᵥ (matrix *ᵥ vector))) =
          (1 - axialWeight) * (vector ⬝ᵥ (matrix *ᵥ vector)) := by
      field_simp [hdiagonal.ne'] <;> ring
    rw [hcancel] at hscaled
    rw [star_trivial, modified_quadratic]
    nlinarith [mul_pos hpositive hquadratic]

theorem transverseBlock_posDef (matrix : Matrix3) (hmatrix : matrix.PosDef) :
    (transverseBlock matrix).PosDef :=
  hmatrix.submatrix (fun _ _ h => Fin.succ_inj.mp h)

theorem positive_matrix_factor (matrix : Matrix3) (hmatrix : matrix.PosDef) :
    0 < Real.sqrt (matrix 1 1) ∧
    0 < Real.sqrt (matrix 2 2 - (matrix 1 2 / Real.sqrt (matrix 1 1)) ^ 2) ∧
    0 < axialRemainder matrix ∧
    matrix = Matrix.vecMulVec (firstColumn matrix) (firstColumn matrix) +
      Matrix.vecMulVec (secondColumn matrix) (secondColumn matrix) +
      axialRemainder matrix • Matrix.vecMulVec ![1, 0, 0] ![1, 0, 0] := by
  let firstRoot := Real.sqrt (matrix 1 1)
  let ratio := matrix 1 2 / firstRoot
  let secondRoot := Real.sqrt (matrix 2 2 - ratio ^ 2)
  let firstAxial := matrix 0 1 / firstRoot
  let secondAxial := (matrix 0 2 - firstAxial * ratio) / secondRoot
  have hfirst : 0 < firstRoot := Real.sqrt_pos.mpr hmatrix.diag_pos
  have hfirstSquare : firstRoot ^ 2 = matrix 1 1 :=
    Real.sq_sqrt (hmatrix.diag_pos.le)
  have hratio : firstRoot * ratio = matrix 1 2 := by
    dsimp only [ratio]
    field_simp [hfirst.ne']
  have hsymmetric (row col : Fin 3) : matrix col row = matrix row col := by
    simpa only [star_trivial] using hmatrix.isHermitian.apply row col
  let transverseTest : Vector3 := ![0, -ratio, firstRoot]
  have htransverseTest : transverseTest ≠ 0 := by
    intro hzero
    have hentry := congrFun hzero (2 : Fin 3)
    have : firstRoot = 0 := by simpa [transverseTest] using hentry
    exact hfirst.ne' this
  have htest : 0 < transverseTest ⬝ᵥ (matrix *ᵥ transverseTest) := by
    simpa only [star_trivial] using hmatrix.dotProduct_mulVec_pos htransverseTest
  have htestFormula : transverseTest ⬝ᵥ (matrix *ᵥ transverseTest) =
      firstRoot ^ 2 * (matrix 2 2 - ratio ^ 2) := by
    calc
      _ = (-ratio) * (matrix 1 1 * (-ratio) + matrix 1 2 * firstRoot) +
          firstRoot * (matrix 2 1 * (-ratio) + matrix 2 2 * firstRoot) := by
        simp [transverseTest, dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
      _ = _ := by
        rw [hsymmetric 1 2, ← hfirstSquare, ← hratio]
        ring
  have hradicand : 0 < matrix 2 2 - ratio ^ 2 := by
    rw [htestFormula] at htest
    exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hfirst)).mp htest
  have hsecond : 0 < secondRoot := Real.sqrt_pos.mpr hradicand
  have hsecondSquare : secondRoot ^ 2 = matrix 2 2 - ratio ^ 2 :=
    Real.sq_sqrt hradicand.le
  have hfirstAxial : firstAxial * firstRoot = matrix 0 1 := by
    dsimp only [firstAxial]
    field_simp [hfirst.ne']
  have hsecondAxial : secondAxial * secondRoot = matrix 0 2 - firstAxial * ratio := by
    dsimp only [secondAxial]
    field_simp [hsecond.ne']
  have hfactor : matrix =
      Matrix.vecMulVec ![firstAxial, firstRoot, ratio] ![firstAxial, firstRoot, ratio] +
      Matrix.vecMulVec ![secondAxial, 0, secondRoot] ![secondAxial, 0, secondRoot] +
      (matrix 0 0 - firstAxial ^ 2 - secondAxial ^ 2) •
        Matrix.vecMulVec ![1, 0, 0] ![1, 0, 0] := by
    ext row col
    fin_cases row <;> fin_cases col <;>
      simp [Matrix.vecMulVec, hsymmetric 0 1, hsymmetric 0 2, hsymmetric 1 2] <;>
      nlinarith [hfirstSquare, hsecondSquare, hratio, hfirstAxial, hsecondAxial]
  let axialTest : Vector3 :=
    ![1, -firstAxial / firstRoot + secondAxial * ratio / (firstRoot * secondRoot),
      -secondAxial / secondRoot]
  have haxialTest : axialTest ≠ 0 := by
    intro hzero
    have hentry := congrFun hzero (0 : Fin 3)
    norm_num [axialTest] at hentry
  have hfirstPairing : axialTest ⬝ᵥ ![firstAxial, firstRoot, ratio] = 0 := by
    simp [axialTest, dotProduct, Fin.sum_univ_succ] <;>
      field_simp [hfirst.ne', hsecond.ne'] <;> ring
  have hsecondPairing : axialTest ⬝ᵥ ![secondAxial, 0, secondRoot] = 0 := by
    simp [axialTest, dotProduct, Fin.sum_univ_succ] <;>
      field_simp [hsecond.ne'] <;> ring
  have haxisPairing : axialTest ⬝ᵥ (![1, 0, 0] : Vector3) = 1 := by
    simp [axialTest, dotProduct, Fin.sum_univ_succ]
  have hremainder : 0 < matrix 0 0 - firstAxial ^ 2 - secondAxial ^ 2 := by
    have hpositive := hmatrix.dotProduct_mulVec_pos haxialTest
    rw [hfactor] at hpositive
    simpa only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, rank_one_quadratic,
      hfirstPairing, hsecondPairing, haxisPairing, zero_pow two_ne_zero,
      one_pow, mul_one, zero_add] using hpositive
  have hfirstColumn : firstColumn matrix = ![firstAxial, firstRoot, ratio] := rfl
  have hsecondColumn : secondColumn matrix = ![secondAxial, 0, secondRoot] := rfl
  refine ⟨hfirst, hsecond, ?_, ?_⟩
  · simpa only [axialRemainder, hfirstColumn, hsecondColumn, Matrix.cons_val_zero] using hremainder
  · simpa only [axialRemainder, hfirstColumn, hsecondColumn, Matrix.cons_val_zero] using hfactor

theorem modifiedMatrix_factor (matrix : Matrix3) (hmatrix : matrix.PosDef)
    (axialWeight : ℝ) (hpositive : 0 < axialWeight) (hupper : axialWeight ≤ 1) :
    let modified := modifiedMatrix matrix axialWeight
    (transverseBlock modified).PosDef ∧
      0 < axialRemainder modified ∧
      modified = Matrix.vecMulVec (firstColumn modified) (firstColumn modified) +
        Matrix.vecMulVec (secondColumn modified) (secondColumn modified) +
        axialRemainder modified • Matrix.vecMulVec ![1, 0, 0] ![1, 0, 0] := by
  have hmodified := modifiedMatrix_posDef matrix hmatrix axialWeight hpositive hupper
  have hfactor := positive_matrix_factor (modifiedMatrix matrix axialWeight) hmodified
  exact ⟨transverseBlock_posDef _ hmodified, hfactor.2.2.1, hfactor.2.2.2⟩

end

end JSPPenrose.AxialSchur
