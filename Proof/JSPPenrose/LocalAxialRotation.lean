module

public import JSPPenrose.AxialPrincipalRotation

@[expose] public section
noncomputable section
namespace JSPPenrose.LocalAxis
open JSPPenrose.CompactFlatHessian EllipticPdes.Sobolev
open scoped BigOperators

theorem iterated_second_derivative_isometry_pullback
    (equivalence : SpatialPoint ≃ₗᵢ[ℝ] SpatialPoint)
    (function : SpatialPoint → ℝ) (point first second : SpatialPoint) (hfunction : ContDiffAt ℝ 2 function (equivalence point)) :
    iteratedFDeriv ℝ 2 (function ∘ equivalence) point ![first, second] =
      iteratedFDeriv ℝ 2 function (equivalence point) ![equivalence first, equivalence second] := by
  have h := equivalence.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right function uniqueDiffOn_univ (x := point) (Set.mem_univ _) 2
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at h
  have hevaluated := congrArg (fun form : SpatialPoint [×2]→L[ℝ] ℝ => form ![first, second]) h
  have hvectors : (fun index : Fin 2 => equivalence (![first, second] index)) =
      ![equivalence first, equivalence second] := by
    ext index
    fin_cases index <;> rfl
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    hvectors] using hevaluated

theorem second_partial_isometry_pullback
    (equivalence : SpatialPoint ≃ₗᵢ[ℝ] SpatialPoint)
    (function : SpatialPoint → ℝ) (point : SpatialPoint) (hfunction : ContDiffAt ℝ 2 function (equivalence point)) (row column : SpatialIndex) :
    partialD row (partialD column (function ∘ equivalence)) point =
      iteratedFDeriv ℝ 2 function (equivalence point)
        ![equivalence (spatialDirection row), equivalence (spatialDirection column)] := by
  have hpullback : ContDiffAt ℝ 2 (function ∘ equivalence) point :=
    hfunction.comp point equivalence.contDiff.contDiffAt
  have hcoordinate := iteratedFDeriv_two_partial hpullback ![row, column]
  have hdirections : (fun index : Fin 2 => spatialDirection (![row, column] index)) =
      ![spatialDirection row, spatialDirection column] := by
    ext index
    fin_cases index <;> rfl
  rw [hdirections] at hcoordinate
  change iteratedFDeriv ℝ 2 (function ∘ equivalence) point
      ![spatialDirection row, spatialDirection column] =
    partialD row (partialD column (function ∘ equivalence)) point at hcoordinate
  exact hcoordinate.symm.trans
    (iterated_second_derivative_isometry_pullback equivalence function point _ _ hfunction)

theorem euclidean_laplacian_isometry_pullback
    (equivalence : SpatialPoint ≃ₗᵢ[ℝ] SpatialPoint)
    (function : SpatialPoint → ℝ) (point : SpatialPoint) (hfunction : ContDiffAt ℝ 2 function (equivalence point)) :
    euclideanLaplacian (function ∘ equivalence) point =
      euclideanLaplacian function (equivalence point) := by
  have hcoordinates (row column : SpatialIndex) :
      iteratedFDeriv ℝ 2 function (equivalence point)
        ![spatialDirection row, spatialDirection column] =
      partialD row (partialD column function) (equivalence point) := by
    have h := iteratedFDeriv_two_partial (x := equivalence point)
      hfunction ![row, column]
    have hdirections : (fun index : Fin 2 => spatialDirection (![row, column] index)) =
        ![spatialDirection row, spatialDirection column] := by
      ext index
      fin_cases index <;> rfl
    rw [hdirections] at h
    exact h
  simp only [euclideanLaplacian, ← partialD_eq_partialDerivative]
  simp_rw [second_partial_isometry_pullback equivalence function point hfunction]
  rw [multilinear_diagonal_sum_isometry, show
    (∑ index : SpatialIndex, iteratedFDeriv ℝ 2 function (equivalence point)
      ![spatialDirection index, spatialDirection index]) =
    ∑ index : SpatialIndex, partialD index (partialD index function) (equivalence point) by
      simp_rw [hcoordinates]]

theorem second_derivative_basis_entry
    (function : SpatialPoint → ℝ) (point : SpatialPoint) (hfunction : ContDiffAt ℝ 2 function point) (row column : SpatialIndex) :
    iteratedFDeriv ℝ 2 function point ![spatialDirection row, spatialDirection column] =
      partialD row (partialD column function) point := by
  have h := iteratedFDeriv_two_partial (x := point) hfunction ![row, column]
  have hdirections : (fun index : Fin 2 => spatialDirection (![row, column] index)) =
      ![spatialDirection row, spatialDirection column] := by
    ext index
    fin_cases index <;> rfl
  rw [hdirections] at h
  exact h

theorem second_derivative_coordinate_expansion
    (function : SpatialPoint → ℝ) (point first second : SpatialPoint) (hfunction : ContDiffAt ℝ 2 function point) :
    iteratedFDeriv ℝ 2 function point ![first, second] =
      ∑ row : SpatialIndex, ∑ column : SpatialIndex,
        first row * second column * partialD row (partialD column function) point := by
  simpa only [bilinearFormOfTwoMultilinear_apply, second_derivative_basis_entry function point hfunction] using
    bilinear_coordinate_expansion
      (bilinearFormOfTwoMultilinear (iteratedFDeriv ℝ 2 function point)) first second

theorem axial_principal_value_eq_laplacian
    (coefficient : SpatialPoint → ℝ) (axis : SpatialPoint)
    (function : SpatialPoint → ℝ) (point : SpatialPoint) (hfunction : ContDiffAt ℝ 2 function point) :
    principalValue (fun other => axialPrincipalMatrix (coefficient other) axis) function point =
      -euclideanLaplacian function point + (1 - coefficient point) *
        iteratedFDeriv ℝ 2 function point ![axis, axis] := by
  have hidentity : (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      (1 : CovariantTensor) row column * partialD row (partialD column function) point) =
        euclideanLaplacian function point := by
    simp [euclideanLaplacian, ← partialD_eq_partialDerivative, Matrix.one_apply]
  rw [second_derivative_coordinate_expansion function point axis axis hfunction]
  simp only [principalValue, axialPrincipalMatrix, Matrix.sub_apply, Matrix.smul_apply,
    axialProjection, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
  rw [hidentity]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

theorem coordinate_axis_principal_value
    (coefficient : SpatialPoint → ℝ) (axis : SpatialIndex)
    (function : SpatialPoint → ℝ) (point : SpatialPoint) (hfunction : ContDiffAt ℝ 2 function point) :
    principalValue (fun other => axialPrincipalMatrix (coefficient other) (spatialDirection axis))
      function point =
      -((∑ row : SpatialIndex, partialD row (partialD row function) point) +
        (coefficient point - 1) * partialD axis (partialD axis function) point) := by
  rw [axial_principal_value_eq_laplacian _ _ _ _ hfunction,
    second_derivative_basis_entry function point hfunction]
  simp only [euclideanLaplacian, ← partialD_eq_partialDerivative]
  ring

theorem axial_principal_value_isometry_pullback
    (equivalence : SpatialPoint ≃ₗᵢ[ℝ] SpatialPoint)
    (coefficient : SpatialPoint → ℝ) (axis : SpatialPoint)
    (function : SpatialPoint → ℝ) (point : SpatialPoint) (hfunction : ContDiffAt ℝ 2 function (equivalence point)) :
    principalValue
      (fun other => axialPrincipalMatrix (coefficient (equivalence other)) axis)
      (function ∘ equivalence) point =
    principalValue
      (fun other => axialPrincipalMatrix (coefficient other) (equivalence axis))
      function (equivalence point) := by
  rw [axial_principal_value_eq_laplacian _ _ _ point (hfunction.comp point equivalence.contDiff.contDiffAt),
    axial_principal_value_eq_laplacian _ _ _ _ hfunction,
    euclidean_laplacian_isometry_pullback equivalence function point hfunction,
    iterated_second_derivative_isometry_pullback equivalence function point axis axis hfunction]

theorem axial_principal_value_aligned_pullback
    (coefficient : SpatialPoint → ℝ) (axis : SpatialPoint) (haxis : ‖axis‖ = 1)
    (function : SpatialPoint → ℝ) (point : SpatialPoint) (hfunction : ContDiffAt ℝ 2 function (axisAligningIsometry axis point)) :
    principalValue
      (fun other => axialPrincipalMatrix (coefficient (axisAligningIsometry axis other))
        (spatialDirection 0))
      (function ∘ axisAligningIsometry axis) point =
    principalValue (fun other => axialPrincipalMatrix (coefficient other) axis)
      function (axisAligningIsometry axis point) := by
  simpa only [axisAligningIsometry_apply axis haxis] using
    axial_principal_value_isometry_pullback (axisAligningIsometry axis)
      coefficient (spatialDirection 0) function point hfunction


end JSPPenrose.LocalAxis
