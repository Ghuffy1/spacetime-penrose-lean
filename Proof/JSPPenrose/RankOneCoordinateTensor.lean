module

public import JSPPenrose.CoordinateContractions
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! Metric-dual coordinates of a rank-one modification of the metric. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.MetricContraction

noncomputable section

open Matrix Module
open scoped BigOperators RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem metricDual_eq_inverse_gram (basis : Basis ι ℝ V) (dual : ι → V)
    (hdual : ∀ index direction, inner ℝ (dual index) (basis direction) =
      if index = direction then 1 else 0) (index : ι) :
    dual index = ∑ direction, (Matrix.gram ℝ basis)⁻¹ direction index • basis direction := by
  have hrepr (direction : ι) : basis.repr (dual index) direction =
      (Matrix.gram ℝ basis)⁻¹ direction index := by
    rw [congrFun (basis_repr_eq_inverse_gram basis (dual index)) direction]
    simp only [Matrix.mulVec, dotProduct, hdual, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  conv_lhs => rw [← basis.sum_repr (dual index)]
  simp only [hrepr]

theorem inner_metricDual_eq_inverse_gram (basis : Basis ι ℝ V) (dual : ι → V)
    (hdual : ∀ index direction, inner ℝ (dual index) (basis direction) =
      if index = direction then 1 else 0) (row column : ι) :
    inner ℝ (dual row) (dual column) = (Matrix.gram ℝ basis)⁻¹ row column := by
  rw [metricDual_eq_inverse_gram basis dual hdual column]
  simp only [inner_sum, real_inner_smul_right, hdual, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem covector_metricDual_eq_inverse_gram (basis : Basis ι ℝ V) (dual : ι → V)
    (hdual : ∀ index direction, inner ℝ (dual index) (basis direction) =
      if index = direction then 1 else 0) (covector : V →L[ℝ] ℝ) (index : ι) :
    covector (dual index) =
      ∑ direction, (Matrix.gram ℝ basis)⁻¹ index direction * covector (basis direction) := by
  rw [metricDual_eq_inverse_gram basis dual hdual index]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro direction _
  rw [(Matrix.isHermitian_gram ℝ basis).inv.isSymm.apply index direction]

theorem rankOne_metricDual_evaluation (basis : Basis ι ℝ V) (dual : ι → V)
    (hdual : ∀ index direction, inner ℝ (dual index) (basis direction) =
      if index = direction then 1 else 0)
    (metric : V →L[ℝ] V →L[ℝ] ℝ)
    (hmetric : ∀ first second, metric first second = inner ℝ first second)
    (covector : V →L[ℝ] ℝ) (coefficient : ℝ) (row column : ι) :
    (metric - coefficient • covector.smulRight covector) (dual row) (dual column) =
      (Matrix.gram ℝ basis)⁻¹ row column - coefficient *
        (∑ direction, (Matrix.gram ℝ basis)⁻¹ row direction * covector (basis direction)) *
        (∑ direction, (Matrix.gram ℝ basis)⁻¹ column direction * covector (basis direction)) := by
  change metric (dual row) (dual column) -
    coefficient * (covector (dual row) * covector (dual column)) = _
  rw [hmetric, inner_metricDual_eq_inverse_gram basis dual hdual,
    covector_metricDual_eq_inverse_gram basis dual hdual,
    covector_metricDual_eq_inverse_gram basis dual hdual]
  ring

theorem rankOne_mixed_zero (matrix : Matrix ι ι ℝ) (normal : ι)
    (covector : ι → ℝ) (coefficient factor : ℝ)
    (hmixed : ∀ index, index ≠ normal →
      matrix index normal = 0 ∧ matrix normal index = 0)
    (htrace : ∀ index, index ≠ normal → covector index = 0)
    (row column : ι) (hparity : ¬(row = normal ↔ column = normal)) :
    factor * (matrix row column - coefficient *
      (∑ direction, matrix row direction * covector direction) *
      (∑ direction, matrix column direction * covector direction)) = 0 := by
  have hraised (index : ι) (hindex : index ≠ normal) :
      (∑ direction, matrix index direction * covector direction) = 0 := by
    apply Finset.sum_eq_zero
    intro direction _
    by_cases hnormal : direction = normal
    · subst direction
      rw [(hmixed index hindex).1, zero_mul]
    · rw [htrace direction hnormal, mul_zero]
  by_cases hrow : row = normal
  · subst row
    have hcolumn : column ≠ normal := fun h => hparity ⟨fun _ => h, fun _ => rfl⟩
    rw [(hmixed column hcolumn).2, hraised column hcolumn]
    ring
  · have hcolumn : column = normal := by
      by_contra hcolumn
      exact hparity ⟨fun h => (hrow h).elim, fun h => (hcolumn h).elim⟩
    subst column
    rw [(hmixed row hrow).1, hraised row hrow]
    ring

theorem rankOne_metricDual_mixed_zero (basis : Basis ι ℝ V) (dual : ι → V)
    (hdual : ∀ index direction, inner ℝ (dual index) (basis direction) =
      if index = direction then 1 else 0)
    (metric : V →L[ℝ] V →L[ℝ] ℝ)
    (hmetric : ∀ first second, metric first second = inner ℝ first second)
    (covector : V →L[ℝ] ℝ) (coefficient factor : ℝ) (normal : ι)
    (hmixed : ∀ index, index ≠ normal →
      (Matrix.gram ℝ basis)⁻¹ index normal = 0 ∧
      (Matrix.gram ℝ basis)⁻¹ normal index = 0)
    (htrace : ∀ index, index ≠ normal → covector (basis index) = 0)
    (row column : ι) (hparity : ¬(row = normal ↔ column = normal)) :
    factor * (metric - coefficient • covector.smulRight covector)
      (dual row) (dual column) = 0 := by
  rw [rankOne_metricDual_evaluation basis dual hdual metric hmetric covector coefficient]
  exact rankOne_mixed_zero _ normal _ coefficient factor hmixed htrace row column hparity

end

end JSPPenrose.MetricContraction
