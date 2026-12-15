module

public import JSPPenrose.OrthogonalHessianPullback
public import JSPPenrose.AxisProjectionError

/-! The actual axial principal operator under a volume-preserving orthogonal change of variables. -/

@[expose] public section

noncomputable section

namespace JSPPenrose

open CompactFlatHessian EllipticPdes.Sobolev
open scoped BigOperators

theorem spatial_coordinate_expansion (vector : SpatialPoint) :
    (∑ index : SpatialIndex, vector index • spatialDirection index) = vector := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    spatialDirection] using (EuclideanSpace.basisFun SpatialIndex ℝ).sum_repr vector

theorem bilinear_coordinate_expansion
    (form : SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) (first second : SpatialPoint) :
    form first second = ∑ row : SpatialIndex, ∑ column : SpatialIndex,
      first row * second column * form (spatialDirection row) (spatialDirection column) := by
  have hfirst : form first second =
      ∑ row : SpatialIndex, first row * form (spatialDirection row) second := by
    calc
      _ = form.flip second (∑ row : SpatialIndex, first row • spatialDirection row) := by
        simp only [spatial_coordinate_expansion, ContinuousLinearMap.flip_apply]
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.flip_apply]
  have hsecond (row : SpatialIndex) : form (spatialDirection row) second =
      ∑ column : SpatialIndex, second column *
        form (spatialDirection row) (spatialDirection column) := by
    calc
      _ = form (spatialDirection row)
          (∑ column : SpatialIndex, second column • spatialDirection column) := by
        rw [spatial_coordinate_expansion]
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  rw [hfirst]
  simp_rw [hsecond, Finset.mul_sum, mul_assoc]

theorem second_derivative_basis_entry
    (function : SpatialPoint → ℝ) (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (point : SpatialPoint) (row column : SpatialIndex) :
    iteratedFDeriv ℝ 2 function point ![spatialDirection row, spatialDirection column] =
      partialD row (partialD column function) point := by
  have h := iteratedFDeriv_two_partial (x := point) (hfunction.contDiffAt.of_le (by simp)) ![row, column]
  have hdirections : (fun index : Fin 2 => spatialDirection (![row, column] index)) =
      ![spatialDirection row, spatialDirection column] := by
    ext index
    fin_cases index <;> rfl
  rw [hdirections] at h
  exact h

theorem second_derivative_coordinate_expansion
    (function : SpatialPoint → ℝ) (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (point first second : SpatialPoint) :
    iteratedFDeriv ℝ 2 function point ![first, second] =
      ∑ row : SpatialIndex, ∑ column : SpatialIndex,
        first row * second column * partialD row (partialD column function) point := by
  simpa only [bilinearFormOfTwoMultilinear_apply, second_derivative_basis_entry function hfunction] using
    bilinear_coordinate_expansion
      (bilinearFormOfTwoMultilinear (iteratedFDeriv ℝ 2 function point)) first second

theorem axial_principal_value_eq_laplacian
    (coefficient : SpatialPoint → ℝ) (axis : SpatialPoint)
    (function : SpatialPoint → ℝ) (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (point : SpatialPoint) :
    principalValue (fun other => axialPrincipalMatrix (coefficient other) axis) function point =
      -euclideanLaplacian function point + (1 - coefficient point) *
        iteratedFDeriv ℝ 2 function point ![axis, axis] := by
  have hidentity : (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      (1 : CovariantTensor) row column * partialD row (partialD column function) point) =
        euclideanLaplacian function point := by
    simp [euclideanLaplacian, ← partialD_eq_partialDerivative, Matrix.one_apply]
  rw [second_derivative_coordinate_expansion function hfunction point axis axis]
  simp only [principalValue, axialPrincipalMatrix, Matrix.sub_apply, Matrix.smul_apply,
    axialProjection, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
  rw [hidentity]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

theorem coordinate_axis_principal_value
    (coefficient : SpatialPoint → ℝ) (axis : SpatialIndex)
    (function : SpatialPoint → ℝ) (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (point : SpatialPoint) :
    principalValue (fun other => axialPrincipalMatrix (coefficient other) (spatialDirection axis))
      function point =
      -((∑ row : SpatialIndex, partialD row (partialD row function) point) +
        (coefficient point - 1) * partialD axis (partialD axis function) point) := by
  rw [axial_principal_value_eq_laplacian _ _ _ hfunction,
    second_derivative_basis_entry function hfunction]
  simp only [euclideanLaplacian, ← partialD_eq_partialDerivative]
  ring

theorem axial_principal_value_isometry_pullback
    (equivalence : SpatialPoint ≃ₗᵢ[ℝ] SpatialPoint)
    (coefficient : SpatialPoint → ℝ) (axis : SpatialPoint)
    (function : SpatialPoint → ℝ) (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (point : SpatialPoint) :
    principalValue
      (fun other => axialPrincipalMatrix (coefficient (equivalence other)) axis)
      (function ∘ equivalence) point =
    principalValue
      (fun other => axialPrincipalMatrix (coefficient other) (equivalence axis))
      function (equivalence point) := by
  rw [axial_principal_value_eq_laplacian _ _ _ (hfunction.comp equivalence.contDiff),
    axial_principal_value_eq_laplacian _ _ _ hfunction,
    euclidean_laplacian_isometry_pullback equivalence function hfunction,
    iterated_second_derivative_isometry_pullback equivalence function hfunction]

theorem axial_principal_value_aligned_pullback
    (coefficient : SpatialPoint → ℝ) (axis : SpatialPoint) (haxis : ‖axis‖ = 1)
    (function : SpatialPoint → ℝ) (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (point : SpatialPoint) :
    principalValue
      (fun other => axialPrincipalMatrix (coefficient (axisAligningIsometry axis other))
        (spatialDirection 0))
      (function ∘ axisAligningIsometry axis) point =
    principalValue (fun other => axialPrincipalMatrix (coefficient other) axis)
      function (axisAligningIsometry axis point) := by
  simpa only [axisAligningIsometry_apply axis haxis] using
    axial_principal_value_isometry_pullback (axisAligningIsometry axis)
      coefficient (spatialDirection 0) function hfunction point

end JSPPenrose
