module

public import JSPPenrose.OrthogonalBilinearTrace
public import JSPPenrose.FrobeniusHessian

/-! Second derivatives and their trace under the actual orthogonal change of variables. -/

@[expose] public section

noncomputable section

namespace JSPPenrose

open CompactFlatHessian
open EllipticPdes.Sobolev
open scoped BigOperators

theorem iterated_second_derivative_isometry_pullback
    (equivalence : SpatialPoint ≃ₗᵢ[ℝ] SpatialPoint)
    (function : SpatialPoint → ℝ) (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (point first second : SpatialPoint) :
    iteratedFDeriv ℝ 2 (function ∘ equivalence) point ![first, second] =
      iteratedFDeriv ℝ 2 function (equivalence point) ![equivalence first, equivalence second] := by
  have h := equivalence.toContinuousLinearEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right
    hfunction point (i := 2) (by simp)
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
    (function : SpatialPoint → ℝ) (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (point : SpatialPoint) (row column : SpatialIndex) :
    partialD row (partialD column (function ∘ equivalence)) point =
      iteratedFDeriv ℝ 2 function (equivalence point)
        ![equivalence (spatialDirection row), equivalence (spatialDirection column)] := by
  have hpullback : ContDiffAt ℝ 2 (function ∘ equivalence) point :=
    (hfunction.comp equivalence.contDiff).contDiffAt.of_le (by simp)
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
    (iterated_second_derivative_isometry_pullback equivalence function hfunction point _ _)

theorem euclidean_laplacian_isometry_pullback
    (equivalence : SpatialPoint ≃ₗᵢ[ℝ] SpatialPoint)
    (function : SpatialPoint → ℝ) (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (point : SpatialPoint) :
    euclideanLaplacian (function ∘ equivalence) point =
      euclideanLaplacian function (equivalence point) := by
  have hcoordinates (row column : SpatialIndex) :
      iteratedFDeriv ℝ 2 function (equivalence point)
        ![spatialDirection row, spatialDirection column] =
      partialD row (partialD column function) (equivalence point) := by
    have h := iteratedFDeriv_two_partial (x := equivalence point)
      (hfunction.contDiffAt.of_le (by simp)) ![row, column]
    have hdirections : (fun index : Fin 2 => spatialDirection (![row, column] index)) =
        ![spatialDirection row, spatialDirection column] := by
      ext index
      fin_cases index <;> rfl
    rw [hdirections] at h
    exact h
  simp only [euclideanLaplacian, ← partialD_eq_partialDerivative]
  simp_rw [second_partial_isometry_pullback equivalence function hfunction point]
  rw [multilinear_diagonal_sum_isometry, show
    (∑ index : SpatialIndex, iteratedFDeriv ℝ 2 function (equivalence point)
      ![spatialDirection index, spatialDirection index]) =
    ∑ index : SpatialIndex, partialD index (partialD index function) (equivalence point) by
      simp_rw [hcoordinates]]

end JSPPenrose
