module

public import JSPPenrose.CollarBlockMetric
public import JSPPenrose.InverseMetric

/-!
The actual coordinate connection of a collar block metric. The prescribed
leaf derivative makes its shape tensor minus a times the leaf metric.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

def leafPartial (index : SpatialIndex) (leaf : LeafMetricField) : LeafMetricField :=
  fun point first second => partialDerivative index (fun other => leaf other first second) point

def leafChristoffel (leaf : LeafMetricField) (point : SpatialPoint) (upper first second : Fin 2) : ℝ :=
  (∑ lower, (leaf point)⁻¹ upper lower *
    (partialDerivative first.succ (fun other => leaf other lower second) point +
      partialDerivative second.succ (fun other => leaf other first lower) point -
      partialDerivative lower.succ (fun other => leaf other first second) point)) / 2

def blockDerivative (lapse : ℝ) (lapseDerivative : SpatialIndex → ℝ)
    (leafDerivative : SpatialIndex → LeafMatrix) (index : SpatialIndex) : CovariantTensor :=
  blockTensor (2 * lapse * lapseDerivative index) 0 (leafDerivative index)

def blockChristoffelJet (lapse : ℝ) (leaf : LeafMatrix)
    (lapseDerivative : SpatialIndex → ℝ) (leafDerivative : SpatialIndex → LeafMatrix)
    (upper first second : SpatialIndex) : ℝ :=
  (∑ lower, blockTensor (lapse⁻¹ ^ 2) 0 leaf⁻¹ upper lower *
    (blockDerivative lapse lapseDerivative leafDerivative first lower second +
      blockDerivative lapse lapseDerivative leafDerivative second first lower -
      blockDerivative lapse lapseDerivative leafDerivative lower first second)) / 2

theorem partialDerivative_blockMetric {lapse : SpatialPoint → ℝ} {leaf : LeafMetricField}
    {point : SpatialPoint} (hlapse : DifferentiableAt ℝ lapse point)
    (hleaf : DifferentiableAt ℝ leaf point) (index first second : SpatialIndex) :
    partialDerivative index (fun other => blockMetric lapse leaf other first second) point =
      blockDerivative (lapse point) (fun direction => partialDerivative direction lapse point)
        (fun direction => leafPartial direction leaf point) index first second := by
  refine Fin.cases ?_ (fun first => ?_) first
  · refine Fin.cases ?_ (fun second => ?_) second
    · change partialDerivative index (fun other => lapse other ^ 2) point =
        2 * lapse point * partialDerivative index lapse point
      simp only [pow_two]
      rw [partialDerivative_mul hlapse hlapse]
      ring
    · exact partialDerivative_const index 0 point
  · refine Fin.cases ?_ (fun second => ?_) second
    · exact partialDerivative_const index 0 point
    · rfl

theorem coordinateChristoffel_blockMetric {lapse : SpatialPoint → ℝ} {leaf : LeafMetricField}
    {point : SpatialPoint} (hlapseSmooth : DifferentiableAt ℝ lapse point)
    (hleafSmooth : DifferentiableAt ℝ leaf point) (hlapse : lapse point ≠ 0)
    (hleaf : (leaf point).det ≠ 0) (upper first second : SpatialIndex) :
    coordinateChristoffel (blockMetric lapse leaf) point upper first second =
      blockChristoffelJet (lapse point) (leaf point) (fun direction => partialDerivative direction lapse point)
        (fun direction => leafPartial direction leaf point) upper first second := by
  unfold coordinateChristoffel blockChristoffelJet
  rw [blockMetric_inverse lapse leaf point hlapse hleaf]
  simp_rw [partialDerivative_blockMetric hlapseSmooth hleafSmooth, blockInverse]

theorem blockChristoffelJet_normal_normal (lapse : ℝ) (leaf : LeafMatrix)
    (lapseDerivative : SpatialIndex → ℝ) (leafDerivative : SpatialIndex → LeafMatrix)
    (hlapse : lapse ≠ 0) :
    blockChristoffelJet lapse leaf lapseDerivative leafDerivative 0 0 0 = lapseDerivative 0 / lapse := by
  simp [blockChristoffelJet, blockDerivative, Fin.sum_univ_succ]
  field_simp [hlapse] <;> ring

theorem blockChristoffelJet_normal_mixed (lapse : ℝ) (leaf : LeafMatrix)
    (lapseDerivative : SpatialIndex → ℝ) (leafDerivative : SpatialIndex → LeafMatrix)
    (hlapse : lapse ≠ 0) (index : Fin 2) :
    blockChristoffelJet lapse leaf lapseDerivative leafDerivative 0 0 index.succ =
      lapseDerivative index.succ / lapse := by
  simp [blockChristoffelJet, blockDerivative, Fin.sum_univ_succ]
  field_simp [hlapse] <;> ring

theorem blockChristoffelJet_normal_tangent (lapse coefficient : ℝ) (leaf : LeafMatrix)
    (lapseDerivative : SpatialIndex → ℝ) (leafDerivative : SpatialIndex → LeafMatrix)
    (hlapse : lapse ≠ 0)
    (hderivative : leafDerivative 0 = (-2 * lapse * coefficient) • leaf)
    (first second : Fin 2) :
    blockChristoffelJet lapse leaf lapseDerivative leafDerivative 0 first.succ second.succ =
      coefficient / lapse * leaf first second := by
  simp [blockChristoffelJet, blockDerivative, Fin.sum_univ_succ, hderivative,
    Matrix.smul_apply, smul_eq_mul]
  field_simp [hlapse] <;> ring

theorem blockChristoffelJet_tangent_normal (lapse : ℝ) (leaf : LeafMatrix)
    (lapseDerivative : SpatialIndex → ℝ) (leafDerivative : SpatialIndex → LeafMatrix)
    (upper : Fin 2) :
    blockChristoffelJet lapse leaf lapseDerivative leafDerivative upper.succ 0 0 =
      -lapse * ∑ lower, leaf⁻¹ upper lower * lapseDerivative lower.succ := by
  simp [blockChristoffelJet, blockDerivative, Fin.sum_univ_succ]
  ring

theorem blockChristoffelJet_tangent_mixed (lapse coefficient : ℝ) (leaf : LeafMatrix)
    (lapseDerivative : SpatialIndex → ℝ) (leafDerivative : SpatialIndex → LeafMatrix)
    (hleaf : leaf.det ≠ 0)
    (hsymmetric : ∀ first second, leaf first second = leaf second first)
    (hderivative : leafDerivative 0 = (-2 * lapse * coefficient) • leaf)
    (upper index : Fin 2) :
    blockChristoffelJet lapse leaf lapseDerivative leafDerivative upper.succ 0 index.succ =
      -lapse * coefficient * (if upper = index then 1 else 0) := by
  have hmatrix := congrArg (fun matrix : LeafMatrix => matrix upper index)
    (Matrix.nonsing_inv_mul leaf (isUnit_iff_ne_zero.mpr hleaf))
  have hinverse : (∑ lower : Fin 2, leaf⁻¹ upper lower * leaf lower index) =
      if upper = index then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply] using hmatrix
  unfold blockChristoffelJet
  rw [Fin.sum_univ_succ]
  simp only [blockDerivative, blockTensor_succ_zero, blockTensor_zero_succ,
    blockTensor_zero_zero, blockTensor_succ_succ,
    Pi.zero_apply, zero_mul, zero_add, add_zero, sub_zero]
  simp only [hderivative, Matrix.smul_apply, smul_eq_mul]
  calc
    (∑ lower : Fin 2, leaf⁻¹ upper lower * (-2 * lapse * coefficient * leaf lower index)) / 2 =
        (-lapse * coefficient) * (∑ lower : Fin 2, leaf⁻¹ upper lower * leaf lower index) := by
      rw [Finset.mul_sum]
      conv_lhs =>
        rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro lower _
      ring
    _ = _ := by rw [hinverse]

theorem blockChristoffelJet_tangent_tangent (lapse : ℝ) (leaf : LeafMatrix)
    (lapseDerivative : SpatialIndex → ℝ) (leafDerivative : SpatialIndex → LeafMatrix)
    (upper first second : Fin 2) :
    blockChristoffelJet lapse leaf lapseDerivative leafDerivative upper.succ first.succ second.succ =
      (∑ lower, leaf⁻¹ upper lower *
        (leafDerivative first.succ lower second + leafDerivative second.succ first lower -
          leafDerivative lower.succ first second)) / 2 := by
  simp [blockChristoffelJet, blockDerivative, Fin.sum_univ_succ]

theorem coordinateChristoffel_blockMetric_normal_tangent
    {lapse coefficient : SpatialPoint → ℝ} {leaf : LeafMetricField} {point : SpatialPoint}
    (hlapseSmooth : DifferentiableAt ℝ lapse point) (hleafSmooth : DifferentiableAt ℝ leaf point)
    (hlapse : lapse point ≠ 0) (hleaf : (leaf point).det ≠ 0)
    (hderivative : leafPartial 0 leaf point = (-2 * lapse point * coefficient point) • leaf point)
    (first second : Fin 2) :
    coordinateChristoffel (blockMetric lapse leaf) point 0 first.succ second.succ =
      coefficient point / lapse point * leaf point first second := by
  rw [coordinateChristoffel_blockMetric hlapseSmooth hleafSmooth hlapse hleaf]
  exact blockChristoffelJet_normal_tangent _ _ _ _ _ hlapse hderivative first second

theorem coordinateChristoffel_blockMetric_tangent_mixed
    {lapse coefficient : SpatialPoint → ℝ} {leaf : LeafMetricField} {point : SpatialPoint}
    (hlapseSmooth : DifferentiableAt ℝ lapse point) (hleafSmooth : DifferentiableAt ℝ leaf point)
    (hlapse : lapse point ≠ 0) (hleaf : (leaf point).det ≠ 0)
    (hsymmetric : ∀ first second, leaf point first second = leaf point second first)
    (hderivative : leafPartial 0 leaf point = (-2 * lapse point * coefficient point) • leaf point)
    (upper index : Fin 2) :
    coordinateChristoffel (blockMetric lapse leaf) point upper.succ 0 index.succ =
      -lapse point * coefficient point * (if upper = index then 1 else 0) := by
  rw [coordinateChristoffel_blockMetric hlapseSmooth hleafSmooth hlapse hleaf]
  exact blockChristoffelJet_tangent_mixed _ _ _ _ _ hleaf hsymmetric hderivative upper index

end

end JSPPenrose.CollarCoordinates
