import JSPPenrose.ProfileDirichletReflection
import JSPPenrose.PositiveMatrixFrame
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! A positive square root of the actual face metric block preserves the
normal half-space and makes the center coefficient the identity. -/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Matrix Filter Metric Set
open NeumannReflection ViscousJangReflection
open scoped BigOperators ContDiff Topology RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

private theorem face_reflection_commute
    (normal : SpatialIndex) (matrix : CovariantTensor)
    (hmixed : ∀ row column : SpatialIndex, ¬(row = normal ↔ column = normal) → matrix row column = 0) :
    Commute matrix (Matrix.diagonal (reflectionSign normal)) := by
  change matrix * Matrix.diagonal (reflectionSign normal) =
    Matrix.diagonal (reflectionSign normal) * matrix
  ext row column
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hrow : row = normal <;> by_cases hcolumn : column = normal
  · simp only [hrow, hcolumn, mul_comm]
  · rw [hmixed row column (by simp [hrow, hcolumn])]
    simp only [zero_mul, mul_zero]
  · rw [hmixed row column (by simp [hrow, hcolumn])]
    simp only [zero_mul, mul_zero]
  · simp only [reflectionSign, hrow, hcolumn, ite_false, mul_one, one_mul]

private theorem face_sqrt_mixed_zero
    (normal : SpatialIndex) (matrix : CovariantTensor)
    (hmixed : ∀ row column : SpatialIndex, ¬(row = normal ↔ column = normal) → matrix row column = 0) :
    ∀ row column : SpatialIndex, ¬(row = normal ↔ column = normal) →
      CFC.sqrt matrix row column = 0 := by
  have hcommute : Commute (CFC.sqrt matrix) (Matrix.diagonal (reflectionSign normal)) := by
    simpa only [CFC.sqrt] using (face_reflection_commute normal matrix hmixed).cfcₙ_nnreal NNReal.sqrt
  intro row column hparity
  have hentry := congrArg (fun value : CovariantTensor => value row column) hcommute.eq
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
  by_cases hrow : row = normal
  · have hcolumn : column ≠ normal := by intro hequal; exact hparity (by simp [hrow, hequal])
    simp only [reflectionSign, hrow, hcolumn, ite_true, ite_false, mul_one, neg_one_mul] at hentry
    subst row
    linarith
  · have hcolumn : column = normal := by
      by_contra hcolumn
      exact hparity (by simp [hrow, hcolumn])
    simp only [reflectionSign, hrow, hcolumn, ite_true, ite_false, mul_neg, mul_one, one_mul] at hentry
    subst column
    linarith

def faceMetricWhitening (matrix : CovariantTensor) (hpositive : matrix.PosDef) :
    SpatialPoint ≃L[ℝ] SpatialPoint :=
  ContinuousLinearEquiv.ofUnit
    ((IsStrictlyPositive.isUnit_cfcSqrt matrix hpositive.isStrictlyPositive).map
      (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ))).unit

theorem faceMetricWhitening_apply (matrix : CovariantTensor) (hpositive : matrix.PosDef)
    (vector : SpatialPoint) :
    faceMetricWhitening matrix hpositive vector = positiveMatrixFrame matrix vector := rfl

theorem faceMetricWhitening_square (matrix : CovariantTensor) (hpositive : matrix.PosDef) :
    (faceMetricWhitening matrix hpositive : SpatialPoint →L[ℝ] SpatialPoint).comp
      (faceMetricWhitening matrix hpositive : SpatialPoint →L[ℝ] SpatialPoint) = Elliptic.matrixCLM matrix := by
  change (positiveMatrixFrame matrix).comp (positiveMatrixFrame matrix) = _
  rw [← ContinuousLinearMap.mul_def]
  change (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)) (CFC.sqrt matrix) *
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)) (CFC.sqrt matrix) =
      (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)) matrix
  rw [← map_mul, CFC.sqrt_mul_sqrt_self matrix hpositive.posSemidef.nonneg]

theorem faceMetricWhitening_selfadjoint (matrix : CovariantTensor) (hpositive : matrix.PosDef) :
    (faceMetricWhitening matrix hpositive : SpatialPoint →L[ℝ] SpatialPoint).adjoint =
      (faceMetricWhitening matrix hpositive : SpatialPoint →L[ℝ] SpatialPoint) := by
  change (positiveMatrixFrame matrix).adjoint = positiveMatrixFrame matrix
  have hstar : star (CFC.sqrt matrix) = CFC.sqrt matrix := (CFC.sqrt_nonneg matrix).star_eq
  change star ((Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)) (CFC.sqrt matrix)) =
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)) (CFC.sqrt matrix)
  rw [← map_star, hstar]

theorem faceMetricWhitening_normal
    (normal : SpatialIndex) (matrix : CovariantTensor) (hpositive : matrix.PosDef)
    (hmixed : ∀ row column : SpatialIndex, ¬(row = normal ↔ column = normal) → matrix row column = 0)
    (vector : SpatialPoint) :
    faceMetricWhitening matrix hpositive vector normal = CFC.sqrt matrix normal normal * vector normal := by
  change (∑ column : SpatialIndex, CFC.sqrt matrix normal column * vector column) = _
  rw [Finset.sum_eq_single normal]
  · intro column _ hcolumn
    rw [face_sqrt_mixed_zero normal matrix hmixed normal column (by simp [hcolumn])]
    exact zero_mul _
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

theorem faceMetricWhitening_normal_positive (normal : SpatialIndex)
    (matrix : CovariantTensor) (hpositive : matrix.PosDef) : 0 < CFC.sqrt matrix normal normal := by
  have hsqrt : (CFC.sqrt matrix).PosDef :=
    (IsStrictlyPositive.sqrt matrix hpositive.isStrictlyPositive).posDef
  exact hsqrt.diag_pos

theorem faceMetricWhitening_preserves_upper
    (normal : SpatialIndex) (matrix : CovariantTensor) (hpositive : matrix.PosDef)
    (hmixed : ∀ row column : SpatialIndex, ¬(row = normal ↔ column = normal) → matrix row column = 0)
    (vector : SpatialPoint) :
    (faceMetricWhitening matrix hpositive vector ∈ upperHalfSpace normal ↔ vector ∈ upperHalfSpace normal) ∧
      (0 ≤ faceMetricWhitening matrix hpositive vector normal ↔ 0 ≤ vector normal) ∧
      (faceMetricWhitening matrix hpositive vector normal = 0 ↔ vector normal = 0) := by
  have hpositiveNormal := faceMetricWhitening_normal_positive normal matrix hpositive
  change (0 < faceMetricWhitening matrix hpositive vector normal ↔ 0 < vector normal) ∧ _
  simp only [faceMetricWhitening_normal normal matrix hpositive hmixed vector]
  refine ⟨mul_pos_iff_of_pos_left hpositiveNormal, mul_nonneg_iff_of_pos_left hpositiveNormal, ?_⟩
  exact mul_eq_zero.trans (or_iff_right hpositiveNormal.ne')

theorem faceMetricWhitening_reflection
    (normal : SpatialIndex) (matrix : CovariantTensor) (hpositive : matrix.PosDef)
    (hmixed : ∀ row column : SpatialIndex, ¬(row = normal ↔ column = normal) → matrix row column = 0)
    (vector : SpatialPoint) :
    faceMetricWhitening matrix hpositive (reflection normal vector) =
      reflection normal (faceMetricWhitening matrix hpositive vector) := by
  have hcommute := (face_reflection_commute normal matrix hmixed).cfcₙ_nnreal NNReal.sqrt
  have hreflection : Elliptic.matrixCLM (Matrix.diagonal (reflectionSign normal)) =
      (reflection normal : SpatialPoint →L[ℝ] SpatialPoint) := by
    ext point row
    simp only [Elliptic.matrixCLM_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact (reflection_apply normal point row).symm
  have hlinear := congrArg (fun value : CovariantTensor => Elliptic.matrixCLM value) hcommute.eq
  simp only [map_mul, hreflection] at hlinear
  have hvalue := congrArg (fun operator : SpatialPoint →L[ℝ] SpatialPoint => operator vector) hlinear
  change positiveMatrixFrame matrix (reflection normal vector) =
    reflection normal (positiveMatrixFrame matrix vector)
  simpa only [CFC.sqrt, positiveMatrixFrame] using! hvalue

theorem faceMetricWhitening_normalizes (matrix : CovariantTensor) (hpositive : matrix.PosDef) :
    let linear := faceMetricWhitening matrix hpositive
    (linear.symm : SpatialPoint →L[ℝ] SpatialPoint).comp
      ((Elliptic.matrixCLM matrix).comp (linear.symm : SpatialPoint →L[ℝ] SpatialPoint)) = 1 := by
  dsimp only
  rw [← faceMetricWhitening_square matrix hpositive]
  let L := faceMetricWhitening matrix hpositive
  apply ContinuousLinearMap.ext
  intro v
  change L.symm (L (L (L.symm v))) = v
  rw [L.apply_symm_apply,L.symm_apply_apply]

end

end JSPPenrose.CoupledWarp
