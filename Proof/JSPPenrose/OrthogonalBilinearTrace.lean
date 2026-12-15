module

public import JSPPenrose.AxisAligningIsometry
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! The diagonal trace of a bilinear form is unchanged by an orthogonal basis change. -/

@[expose] public section

noncomputable section

namespace JSPPenrose

open scoped BigOperators RealInnerProductSpace

def bilinearFormOfTwoMultilinear (form : SpatialPoint [×2]→L[ℝ] ℝ) :
    SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ :=
  (continuousMultilinearCurryFin1 ℝ SpatialPoint ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    form.curryLeft

theorem bilinearFormOfTwoMultilinear_apply
    (form : SpatialPoint [×2]→L[ℝ] ℝ) (first second : SpatialPoint) :
    bilinearFormOfTwoMultilinear form first second = form ![first, second] := by
  change form (Fin.cons first (Fin.snoc 0 second)) = form ![first, second]
  apply congrArg form
  ext index
  fin_cases index <;> rfl

theorem bilinear_diagonal_sum_isometry
    (form : SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
    (equivalence : SpatialPoint ≃ₗᵢ[ℝ] SpatialPoint) :
    (∑ index : SpatialIndex, form (equivalence (spatialDirection index))
      (equivalence (spatialDirection index))) =
      ∑ index : SpatialIndex, form (spatialDirection index) (spatialDirection index) := by
  let operator := InnerProductSpace.continuousLinearMapOfBilin form
  have hmapped := LinearMap.trace_eq_sum_inner operator.toLinearMap
    ((EuclideanSpace.basisFun SpatialIndex ℝ).map equivalence)
  have hstandard := LinearMap.trace_eq_sum_inner operator.toLinearMap
    (EuclideanSpace.basisFun SpatialIndex ℝ)
  have hmappedSum : (∑ index : SpatialIndex,
      form (equivalence (spatialDirection index)) (equivalence (spatialDirection index))) =
      operator.toLinearMap.trace ℝ SpatialPoint := by
    rw [hmapped]
    apply Finset.sum_congr rfl
    intro index _
    simp only [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply,
      ContinuousLinearMap.coe_coe, spatialDirection]
    change form (equivalence (EuclideanSpace.single index 1))
        (equivalence (EuclideanSpace.single index 1)) =
      ⟪equivalence (EuclideanSpace.single index 1),
        InnerProductSpace.continuousLinearMapOfBilin form (equivalence (EuclideanSpace.single index 1))⟫
    rw [real_inner_comm, InnerProductSpace.continuousLinearMapOfBilin_apply]
  have hstandardSum : operator.toLinearMap.trace ℝ SpatialPoint =
      ∑ index : SpatialIndex, form (spatialDirection index) (spatialDirection index) := by
    rw [hstandard]
    apply Finset.sum_congr rfl
    intro index _
    simp only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe, spatialDirection]
    change ⟪EuclideanSpace.single index 1,
        InnerProductSpace.continuousLinearMapOfBilin form (EuclideanSpace.single index 1)⟫ =
      form (EuclideanSpace.single index 1) (EuclideanSpace.single index 1)
    rw [real_inner_comm, InnerProductSpace.continuousLinearMapOfBilin_apply]
  exact hmappedSum.trans hstandardSum

theorem multilinear_diagonal_sum_isometry
    (form : SpatialPoint [×2]→L[ℝ] ℝ) (equivalence : SpatialPoint ≃ₗᵢ[ℝ] SpatialPoint) :
    (∑ index : SpatialIndex,
      form ![equivalence (spatialDirection index), equivalence (spatialDirection index)]) =
      ∑ index : SpatialIndex, form ![spatialDirection index, spatialDirection index] := by
  simpa only [bilinearFormOfTwoMultilinear_apply] using
    bilinear_diagonal_sum_isometry (bilinearFormOfTwoMultilinear form) equivalence

end JSPPenrose
