module

public import JSPPenrose.BoundaryShear
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
The metric transformed by the actual derivative of the boundary shear.
Away from the interface this derivative includes the normal coordinate
times the derivative of the shear coefficient.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

namespace JSPPenrose.BoundaryShear

variable {dimension : ℕ}

def shearDerivative (normal : Fin dimension)
    (coefficient : CoordinateSpace dimension → CoordinateSpace dimension)
    (point : CoordinateSpace dimension) :
    CoordinateSpace dimension →L[ℝ] CoordinateSpace dimension :=
  ContinuousLinearMap.id ℝ (CoordinateSpace dimension) +
    point normal • fderiv ℝ coefficient point +
      (EuclideanSpace.proj normal).smulRight (coefficient point)

theorem shearMap_hasFDerivAt (normal : Fin dimension)
    {coefficient : CoordinateSpace dimension → CoordinateSpace dimension}
    {point : CoordinateSpace dimension} (hcoefficient : DifferentiableAt ℝ coefficient point) :
    HasFDerivAt (shearMap normal coefficient) (shearDerivative normal coefficient point) point := by
  have hderivative := (hasFDerivAt_id point).add
    ((EuclideanSpace.proj normal).hasFDerivAt.smul hcoefficient.hasFDerivAt)
  change HasFDerivAt (shearMap normal coefficient)
    (ContinuousLinearMap.id ℝ (CoordinateSpace dimension) +
      (point normal • fderiv ℝ coefficient point +
        (EuclideanSpace.proj normal).smulRight (coefficient point))) point at hderivative
  simpa only [shearDerivative, add_assoc] using hderivative

def derivativeMatrix (derivative : CoordinateSpace dimension →L[ℝ] CoordinateSpace dimension) :
    CoordinateMatrix dimension :=
  LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin dimension) ℝ) derivative.toLinearMap

theorem derivativeMatrix_apply
    (derivative : CoordinateSpace dimension →L[ℝ] CoordinateSpace dimension)
    (row column : Fin dimension) :
    derivativeMatrix derivative row column = derivative (EuclideanSpace.single column 1) row := by
  change LinearMap.toMatrix (EuclideanSpace.basisFun (Fin dimension) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin dimension) ℝ).toBasis derivative.toLinearMap row column = _
  simp only [LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  change derivative ((EuclideanSpace.basisFun (Fin dimension) ℝ) column) row = _
  rw [EuclideanSpace.basisFun_apply]

theorem derivativeMatrix_mulVec
    (derivative : CoordinateSpace dimension →L[ℝ] CoordinateSpace dimension)
    (vector : Fin dimension → ℝ) :
    derivativeMatrix derivative *ᵥ vector =
      fun index => derivative (WithLp.toLp 2 vector) index := by
  have hcoordinates : (WithLp.toLp 2 vector : CoordinateSpace dimension) =
      ∑ column, vector column • EuclideanSpace.single column 1 := by
    ext index
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    change vector index = ∑ column,
      vector column * (Pi.single column (1 : ℝ) : Fin dimension → ℝ) index
    simp [Pi.single_apply]
  funext index
  rw [hcoordinates, map_sum]
  simp only [Matrix.mulVec, dotProduct, derivativeMatrix_apply, map_smul,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro column _
  ring

theorem derivativeMatrix_injective
    (derivative : CoordinateSpace dimension →L[ℝ] CoordinateSpace dimension)
    (hinjective : Function.Injective derivative) :
    Function.Injective (derivativeMatrix derivative).mulVec := by
  intro first second hequal
  have hderivative : derivative (WithLp.toLp 2 first) = derivative (WithLp.toLp 2 second) := by
    ext index
    exact congrFun (by simpa only [derivativeMatrix_mulVec] using hequal) index
  have hvectors := hinjective hderivative
  funext index
  exact congrArg (fun vector : CoordinateSpace dimension => vector index) hvectors

theorem derivativeMatrix_shearDerivative_interface (normal : Fin dimension)
    (coefficient : CoordinateSpace dimension → CoordinateSpace dimension)
    {point : CoordinateSpace dimension} (hpoint : point normal = 0) :
    derivativeMatrix (shearDerivative normal coefficient point) =
      shearJacobian normal (fun index => coefficient point index) := by
  ext row column
  rw [derivativeMatrix_apply]
  by_cases hcolumn : column = normal
  · subst column
    simp [shearDerivative, hpoint, shearJacobian, shearRankOne,
      Matrix.vecMulVec_apply, Matrix.one_apply, PiLp.single_apply, mul_comm]
  · have hreverse : normal ≠ column := Ne.symm hcolumn
    simp [shearDerivative, hpoint, shearJacobian, shearRankOne,
      Matrix.vecMulVec_apply, Matrix.one_apply, PiLp.single_apply,
      hcolumn, hreverse, mul_comm]

def pulledBackMetric (normal : Fin dimension)
    (coefficient : CoordinateSpace dimension → CoordinateSpace dimension)
    (metric : CoordinateSpace dimension → CoordinateMatrix dimension)
    (point : CoordinateSpace dimension) : CoordinateMatrix dimension :=
  (derivativeMatrix (shearDerivative normal coefficient point))ᵀ *
    metric (shearMap normal coefficient point) *
      derivativeMatrix (shearDerivative normal coefficient point)

theorem pulledBackMetric_apply (normal : Fin dimension)
    (coefficient : CoordinateSpace dimension → CoordinateSpace dimension)
    (metric : CoordinateSpace dimension → CoordinateMatrix dimension)
    (point : CoordinateSpace dimension) (row column : Fin dimension) :
    pulledBackMetric normal coefficient metric point row column =
      (∑ first, ∑ second,
        shearDerivative normal coefficient point (EuclideanSpace.single row 1) first *
          metric (shearMap normal coefficient point) first second *
            shearDerivative normal coefficient point (EuclideanSpace.single column 1) second) := by
  unfold pulledBackMetric
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, derivativeMatrix_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem pulledBackMetric_bilinear (normal : Fin dimension)
    (coefficient : CoordinateSpace dimension → CoordinateSpace dimension)
    (metric : CoordinateSpace dimension → CoordinateMatrix dimension)
    (point : CoordinateSpace dimension) (first second : CoordinateSpace dimension) :
    (Matrix.toBilin' (pulledBackMetric normal coefficient metric point))
        (fun index => first index) (fun index => second index) =
      (Matrix.toBilin' (metric (shearMap normal coefficient point)))
        (fun index => shearDerivative normal coefficient point first index)
        (fun index => shearDerivative normal coefficient point second index) := by
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply']
  unfold pulledBackMetric
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, derivativeMatrix_mulVec, derivativeMatrix_mulVec]

theorem pulledBackMetric_isSymm (normal : Fin dimension)
    (coefficient : CoordinateSpace dimension → CoordinateSpace dimension)
    (metric : CoordinateSpace dimension → CoordinateMatrix dimension)
    (point : CoordinateSpace dimension)
    (hsymmetric : (metric (shearMap normal coefficient point)).IsSymm) :
    (pulledBackMetric normal coefficient metric point).IsSymm := by
  unfold Matrix.IsSymm pulledBackMetric
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hsymmetric.eq]
  exact (Matrix.mul_assoc
    (derivativeMatrix (shearDerivative normal coefficient point))ᵀ
    (metric (shearMap normal coefficient point))
    (derivativeMatrix (shearDerivative normal coefficient point))).symm

theorem pulledBackMetric_posDef (normal : Fin dimension)
    (coefficient : CoordinateSpace dimension → CoordinateSpace dimension)
    (metric : CoordinateSpace dimension → CoordinateMatrix dimension)
    (point : CoordinateSpace dimension)
    (hpositive : (metric (shearMap normal coefficient point)).PosDef)
    (hinjective : Function.Injective (shearDerivative normal coefficient point)) :
    (pulledBackMetric normal coefficient metric point).PosDef := by
  have h := hpositive.conjTranspose_mul_mul_same
    (derivativeMatrix_injective _ hinjective)
  simpa only [pulledBackMetric, Matrix.conjTranspose_eq_transpose_of_trivial] using h

theorem pulledBackMetric_inverse_interface (normal : Fin dimension)
    (coefficient : CoordinateSpace dimension → CoordinateSpace dimension)
    (metric : CoordinateSpace dimension → CoordinateMatrix dimension)
    {point : CoordinateSpace dimension} (hpoint : point normal = 0)
    (hnormal : coefficient point normal = 0) :
    (pulledBackMetric normal coefficient metric point)⁻¹ =
      transformedInverse normal (fun index => coefficient point index) (metric point)⁻¹ := by
  unfold pulledBackMetric
  rw [derivativeMatrix_shearDerivative_interface normal coefficient hpoint,
    shearMap_fix_interface normal coefficient point hpoint]
  exact pulledBackMetric_inverse normal _ hnormal (metric point)

theorem actual_pulledBackMetric_inverse_mixed_zero (normal : Fin dimension)
    (metric : CoordinateSpace dimension → CoordinateMatrix dimension)
    {point : CoordinateSpace dimension} (hpoint : point normal = 0)
    (hpositive : (metric point).PosDef) :
    let coefficient := boundaryCoefficient normal (fun other => (metric other)⁻¹)
    (∀ row, row ≠ normal → (pulledBackMetric normal coefficient metric point)⁻¹ row normal = 0) ∧
    (∀ column, column ≠ normal → (pulledBackMetric normal coefficient metric point)⁻¹ normal column = 0) := by
  dsimp only
  rw [pulledBackMetric_inverse_interface normal _ metric hpoint (boundaryCoefficient_normal _ _ _)]
  have hequal : (fun index => boundaryCoefficient normal (fun other => (metric other)⁻¹) point index) =
      orthogonalizingCoefficient normal (metric point)⁻¹ := by
    funext index
    simp only [boundaryCoefficient, PiLp.toLp_apply, normalProjection_fix normal hpoint]
  rw [hequal]
  exact transformedInverse_mixed_zero_of_posDef normal _ hpositive.inv

end JSPPenrose.BoundaryShear
