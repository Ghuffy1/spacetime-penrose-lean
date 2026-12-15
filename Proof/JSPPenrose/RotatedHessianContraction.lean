module

public import JSPPenrose.EuclideanContactAlignment
public import JSPPenrose.AxialSchurContact
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
The Euclidean Hessian contraction is invariant under the actual constant
orthogonal change of coordinates. Its covariant correction is explicit.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EuclideanContactAlignment

noncomputable section

open Matrix
open scoped BigOperators ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise

private def matrixOfForm (form : SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) : CovariantTensor :=
  fun row column => form (spatialDirection row) (spatialDirection column)

private theorem vector_expansion (vector : SpatialPoint) :
    vector = ∑ index : SpatialIndex, vector index • spatialDirection index := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, spatialDirection] using
    ((EuclideanSpace.basisFun SpatialIndex ℝ).sum_repr vector).symm

theorem hessian_rotatedScalar (rotation : Rotation) (scalar : SpatialPoint → ℝ)
    {point : SpatialPoint} (hscalar : ContDiffAt ℝ 2 scalar (rotation.symm point)) :
    fderiv ℝ (fderiv ℝ (rotatedScalar rotation scalar)) point =
      (fderiv ℝ (fderiv ℝ scalar) (rotation.symm point)).bilinearComp
        (rotation.symm.toContinuousLinearEquiv : SpatialPoint →L[ℝ] SpatialPoint)
        (rotation.symm.toContinuousLinearEquiv : SpatialPoint →L[ℝ] SpatialPoint) := by
  ext first second
  exact secondFDeriv_comp_linear
    (rotation.symm.toContinuousLinearEquiv : SpatialPoint →L[ℝ] SpatialPoint)
    scalar point first second hscalar

private theorem matrixOfForm_rotated (rotation : Rotation)
    (form : SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) :
    matrixOfForm (form.bilinearComp
      (rotation.symm.toContinuousLinearEquiv : SpatialPoint →L[ℝ] SpatialPoint)
      (rotation.symm.toContinuousLinearEquiv : SpatialPoint →L[ℝ] SpatialPoint)) =
        (rotationMatrix rotation.symm)ᵀ * matrixOfForm form * rotationMatrix rotation.symm := by
  ext row column
  change form (rotation.symm (spatialDirection row)) (rotation.symm (spatialDirection column)) = _
  rw [vector_expansion (rotation.symm (spatialDirection row)),
    vector_expansion (rotation.symm (spatialDirection column))]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, matrixOfForm, Finset.sum_mul, Finset.mul_sum,
    rotationMatrix, BoundaryShear.derivativeMatrix_apply, spatialDirection]
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  have same (v : SpatialPoint) : (rotation.symm.toContinuousLinearEquiv : SpatialPoint →L[ℝ] SpatialPoint) v = rotation.symm v := rfl
  simp only [same]
  ring

private theorem contraction_eq_trace (matrix : CovariantTensor)
    (form : SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) :
    AxialSchur.coordinateContraction matrix form = Matrix.trace (matrix * (matrixOfForm form)ᵀ) := by
  simp only [AxialSchur.coordinateContraction, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, matrixOfForm, EuclideanSpace.basisFun_apply, spatialDirection]

theorem coordinateContraction_rotated (rotation : Rotation) (matrix : CovariantTensor)
    (form : SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) :
    AxialSchur.coordinateContraction
      (rotationMatrix rotation * matrix * rotationMatrix rotation.symm)
      (form.bilinearComp
        (rotation.symm.toContinuousLinearEquiv : SpatialPoint →L[ℝ] SpatialPoint)
        (rotation.symm.toContinuousLinearEquiv : SpatialPoint →L[ℝ] SpatialPoint)) =
      AxialSchur.coordinateContraction matrix form := by
  rw [contraction_eq_trace, matrixOfForm_rotated, contraction_eq_trace]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    rotationMatrix_transpose]
  calc
    _ = Matrix.trace ((rotationMatrix rotation * matrix) *
        (rotationMatrix rotation.symm * rotationMatrix rotation) *
          (matrixOfForm form)ᵀ * rotationMatrix rotation.symm) := by
      simp only [Matrix.mul_assoc, LinearIsometryEquiv.symm_symm]
    _ = Matrix.trace (rotationMatrix rotation * (matrix * (matrixOfForm form)ᵀ) *
        rotationMatrix rotation.symm) := by
      simp only [rotationMatrix_symm_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = Matrix.trace ((rotationMatrix rotation.symm * rotationMatrix rotation) *
        (matrix * (matrixOfForm form)ᵀ)) :=
      Matrix.trace_mul_cycle _ _ _
    _ = _ := by rw [rotationMatrix_symm_mul, Matrix.one_mul]

theorem hessianContraction_rotatedScalar (rotation : Rotation) (matrix : CovariantTensor)
    (scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hscalar : ContDiffAt ℝ 2 scalar (rotation.symm point)) :
    AxialSchur.coordinateContraction (rotationMatrix rotation * matrix * rotationMatrix rotation.symm)
      (fderiv ℝ (fderiv ℝ (rotatedScalar rotation scalar)) point) =
        AxialSchur.coordinateContraction matrix
          (fderiv ℝ (fderiv ℝ scalar) (rotation.symm point)) := by
  rw [hessian_rotatedScalar rotation scalar hscalar, coordinateContraction_rotated]

def connectionRemainder (matrix : CovariantTensor) (base : TensorField)
    (scalar : SpatialPoint → ℝ) (point : SpatialPoint) : ℝ :=
  ∑ row : SpatialIndex, ∑ column : SpatialIndex, matrix row column *
    (∑ upper : SpatialIndex, coordinateChristoffel base point upper row column *
      partialDerivative upper scalar point)

def connectionCoefficientSize (matrix : CovariantTensor) (base : TensorField)
    (point : SpatialPoint) : ℝ :=
  ∑ row : SpatialIndex, ∑ column : SpatialIndex, |matrix row column| *
    (∑ upper : SpatialIndex, |coordinateChristoffel base point upper row column|)

theorem euclideanContraction_eq_covariant_add_remainder (matrix : CovariantTensor)
    (base : TensorField) (scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hscalar : ContDiffAt ℝ 2 scalar point) :
    AxialSchur.coordinateContraction matrix (fderiv ℝ (fderiv ℝ scalar) point) =
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        matrix row column * coordinateHessian base scalar point row column) +
      connectionRemainder matrix base scalar point := by
  unfold AxialSchur.coordinateContraction connectionRemainder
  have second (i j : SpatialIndex) : fderiv ℝ (fderiv ℝ scalar) point
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = partialDerivative i (partialDerivative j scalar) point :=
    (Elliptic.secondPartial_eq_fderiv_fderiv hscalar i j).symm
  simp only [EuclideanSpace.basisFun_apply, second, coordinateHessian,
    mul_sub, Finset.sum_sub_distrib]
  ring

theorem connectionCoefficientSize_nonnegative (matrix : CovariantTensor)
    (base : TensorField) (point : SpatialPoint) :
    0 ≤ connectionCoefficientSize matrix base point := by
  unfold connectionCoefficientSize
  positivity

theorem connectionRemainder_bound (matrix : CovariantTensor)
    (base : TensorField) (scalar : SpatialPoint → ℝ) (point : SpatialPoint) :
    |connectionRemainder matrix base scalar point| ≤
      connectionCoefficientSize matrix base point * ‖gradient scalar point‖ := by
  have hpartial (upper : SpatialIndex) :
      |partialDerivative upper scalar point| ≤ ‖gradient scalar point‖ := by
    rw [← gradient_coordinate_apply]
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient scalar point) upper
  have hrow (row column : SpatialIndex) :
      |∑ upper : SpatialIndex, coordinateChristoffel base point upper row column *
          partialDerivative upper scalar point| ≤
        (∑ upper : SpatialIndex, |coordinateChristoffel base point upper row column|) *
          ‖gradient scalar point‖ := by
    calc
      _ ≤ ∑ upper : SpatialIndex, |coordinateChristoffel base point upper row column *
          partialDerivative upper scalar point| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ upper : SpatialIndex, |coordinateChristoffel base point upper row column| *
          ‖gradient scalar point‖ := by
        apply Finset.sum_le_sum
        intro upper _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hpartial upper) (abs_nonneg _)
      _ = _ := (Finset.sum_mul ..).symm
  unfold connectionRemainder connectionCoefficientSize
  calc
    _ ≤ ∑ row : SpatialIndex, |∑ column : SpatialIndex, matrix row column *
        (∑ upper : SpatialIndex, coordinateChristoffel base point upper row column *
          partialDerivative upper scalar point)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ row : SpatialIndex, ∑ column : SpatialIndex, |matrix row column *
        (∑ upper : SpatialIndex, coordinateChristoffel base point upper row column *
          partialDerivative upper scalar point)| :=
      Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ row : SpatialIndex, ∑ column : SpatialIndex,
        (|matrix row column| * ∑ upper : SpatialIndex,
          |coordinateChristoffel base point upper row column|) * ‖gradient scalar point‖ := by
      apply Finset.sum_le_sum
      intro row _
      apply Finset.sum_le_sum
      intro column _
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hrow row column) (abs_nonneg _)
    _ = _ := by simp only [Finset.sum_mul]

theorem coupled_hessianContraction_rotated (rotation : Rotation) (base : TensorField)
    (lapse : ℝ → ℝ) (height scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base (rotation.symm point)).PosDef)
    (hscalar : ContDiffAt ℝ 2 scalar (rotation.symm point)) :
    AxialSchur.coordinateContraction
      (CoupledWarp.coordinateCoupledPrincipal (rotatedMetric rotation base) lapse
        (rotatedScalar rotation height) (rotatedScalar rotation scalar) point)
      (fderiv ℝ (fderiv ℝ (rotatedScalar rotation scalar)) point) =
        (∑ row : SpatialIndex, ∑ column : SpatialIndex,
          CoupledWarp.coordinateCoupledPrincipal base lapse height scalar (rotation.symm point) row column *
            coordinateHessian base scalar (rotation.symm point) row column) +
          connectionRemainder
            (CoupledWarp.coordinateCoupledPrincipal base lapse height scalar (rotation.symm point))
            base scalar (rotation.symm point) := by
  rw [coupledPrincipal_rotated rotation base lapse height scalar hpositive
    (hscalar.differentiableAt (by norm_num))]
  rw [hessianContraction_rotatedScalar rotation _ scalar hscalar]
  exact euclideanContraction_eq_covariant_add_remainder _ base scalar hscalar

theorem coupled_contact_operator_of_covariant_equation
    (rotation : Rotation) (base : TensorField) (lapse : ℝ → ℝ)
    (height scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base (rotation.symm point)).PosDef)
    (hscalar : ContDiffAt ℝ 2 scalar (rotation.symm point)) (source bound : ℝ)
    (hequation : (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      CoupledWarp.coordinateCoupledPrincipal base lapse height scalar (rotation.symm point) row column *
        coordinateHessian base scalar (rotation.symm point) row column) = source)
    (hsource : |source| ≤ bound) :
    let matrix := CoupledWarp.coordinateCoupledPrincipal (rotatedMetric rotation base) lapse
      (rotatedScalar rotation height) (rotatedScalar rotation scalar) point
    let form := fderiv ℝ (fderiv ℝ (rotatedScalar rotation scalar)) point
    AxialSchur.coordinateContraction matrix form = source +
      connectionRemainder (CoupledWarp.coordinateCoupledPrincipal base lapse height scalar
        (rotation.symm point)) base scalar (rotation.symm point) ∧
    |AxialSchur.coordinateContraction matrix form| ≤ bound +
      connectionCoefficientSize (CoupledWarp.coordinateCoupledPrincipal base lapse height scalar
        (rotation.symm point)) base (rotation.symm point) * ‖gradient scalar (rotation.symm point)‖ := by
  dsimp only
  have hidentity := coupled_hessianContraction_rotated rotation base lapse height scalar hpositive hscalar
  rw [hequation] at hidentity
  refine ⟨hidentity, ?_⟩
  rw [hidentity]
  exact (abs_add_le _ _).trans (add_le_add hsource (connectionRemainder_bound _ _ _ _))

end

end JSPPenrose.EuclideanContactAlignment
