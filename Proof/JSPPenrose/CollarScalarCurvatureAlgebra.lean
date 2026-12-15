module

public import JSPPenrose.CoordinateCurvatureJets

/-!
The scalar-curvature contraction for a lapse collar with umbilic leaves.
All first and second jets are explicit finite-dimensional expressions.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Elementwise

private theorem blockTensor_literal_00
    (normal : ℝ) (mixed : Fin 2 → ℝ) (tangent : LeafMatrix) :
    blockTensor normal mixed tangent (0 : SpatialIndex) 0 = normal := rfl

private theorem blockTensor_literal_01
    (normal : ℝ) (mixed : Fin 2 → ℝ) (tangent : LeafMatrix) :
    blockTensor normal mixed tangent (0 : SpatialIndex) 1 = mixed 0 := rfl

private theorem blockTensor_literal_02
    (normal : ℝ) (mixed : Fin 2 → ℝ) (tangent : LeafMatrix) :
    blockTensor normal mixed tangent (0 : SpatialIndex) 2 = mixed 1 := rfl

private theorem blockTensor_literal_10
    (normal : ℝ) (mixed : Fin 2 → ℝ) (tangent : LeafMatrix) :
    blockTensor normal mixed tangent (1 : SpatialIndex) 0 = mixed 0 := rfl

private theorem blockTensor_literal_20
    (normal : ℝ) (mixed : Fin 2 → ℝ) (tangent : LeafMatrix) :
    blockTensor normal mixed tangent (2 : SpatialIndex) 0 = mixed 1 := rfl

private theorem blockTensor_literal_11
    (normal : ℝ) (mixed : Fin 2 → ℝ) (tangent : LeafMatrix) :
    blockTensor normal mixed tangent (1 : SpatialIndex) 1 = tangent 0 0 := rfl

private theorem blockTensor_literal_12
    (normal : ℝ) (mixed : Fin 2 → ℝ) (tangent : LeafMatrix) :
    blockTensor normal mixed tangent (1 : SpatialIndex) 2 = tangent 0 1 := rfl

private theorem blockTensor_literal_21
    (normal : ℝ) (mixed : Fin 2 → ℝ) (tangent : LeafMatrix) :
    blockTensor normal mixed tangent (2 : SpatialIndex) 1 = tangent 1 0 := rfl

private theorem blockTensor_literal_22
    (normal : ℝ) (mixed : Fin 2 → ℝ) (tangent : LeafMatrix) :
    blockTensor normal mixed tangent (2 : SpatialIndex) 2 = tangent 1 1 := rfl

def blockSecondDerivative (lapse : ℝ) (lapseDerivative : SpatialIndex → ℝ)
    (lapseHessian : CovariantTensor) (leafSecond : SpatialIndex → SpatialIndex → LeafMatrix)
    (first second : SpatialIndex) : CovariantTensor :=
  blockTensor (2 * lapseDerivative first * lapseDerivative second + 2 * lapse * lapseHessian first second)
    0 (leafSecond first second)

def leafChristoffelDerivativeJet (leaf : LeafMatrix) (leafFirst : SpatialIndex → LeafMatrix)
    (leafSecond : SpatialIndex → SpatialIndex → LeafMatrix) (direction upper first second : Fin 2) : ℝ :=
  (∑ lower : Fin 2,
    ((-(∑ row, ∑ column, leaf⁻¹ upper row * leafFirst direction.succ row column * leaf⁻¹ column lower)) *
      (leafFirst first.succ lower second + leafFirst second.succ first lower - leafFirst lower.succ first second) +
    leaf⁻¹ upper lower *
      (leafSecond direction.succ first.succ lower second + leafSecond direction.succ second.succ first lower -
        leafSecond direction.succ lower.succ first second))) / 2

def leafScalarCurvatureJet (leaf : LeafMatrix) (leafFirst : SpatialIndex → LeafMatrix)
    (leafSecond : SpatialIndex → SpatialIndex → LeafMatrix) : ℝ :=
  ∑ first, ∑ second, leaf⁻¹ first second *
    ((∑ upper : Fin 2, (leafChristoffelDerivativeJet leaf leafFirst leafSecond upper upper first second -
      leafChristoffelDerivativeJet leaf leafFirst leafSecond second upper first upper)) +
    ∑ upper, ∑ middle,
      (((∑ lower, leaf⁻¹ upper lower *
          (leafFirst upper.succ lower middle + leafFirst middle.succ upper lower - leafFirst lower.succ upper middle)) / 2) *
        ((∑ lower, leaf⁻¹ middle lower *
          (leafFirst first.succ lower second + leafFirst second.succ first lower - leafFirst lower.succ first second)) / 2) -
      ((∑ lower, leaf⁻¹ upper lower *
          (leafFirst second.succ lower middle + leafFirst middle.succ second lower - leafFirst lower.succ second middle)) / 2) *
        ((∑ lower, leaf⁻¹ middle lower *
          (leafFirst first.succ lower upper + leafFirst upper.succ first lower - leafFirst lower.succ first upper)) / 2)))

def leafLapseLaplacianJet (lapseDerivative : SpatialIndex → ℝ) (lapseHessian : CovariantTensor)
    (leaf : LeafMatrix) (leafFirst : SpatialIndex → LeafMatrix) : ℝ :=
  ∑ first, ∑ second, leaf⁻¹ first second *
    (lapseHessian first.succ second.succ -
      ∑ upper, ((∑ lower, leaf⁻¹ upper lower *
        (leafFirst first.succ lower second + leafFirst second.succ first lower - leafFirst lower.succ first second)) / 2) *
        lapseDerivative upper.succ)

private def leafRicciCurvatureJet (leaf : LeafMatrix)
    (leafFirst : SpatialIndex → LeafMatrix)
    (leafSecond : SpatialIndex → SpatialIndex → LeafMatrix) (first second : Fin 2) : ℝ :=
  (∑ upper : Fin 2, (leafChristoffelDerivativeJet leaf leafFirst leafSecond upper upper first second -
    leafChristoffelDerivativeJet leaf leafFirst leafSecond second upper first upper)) +
  ∑ upper, ∑ middle,
    (((∑ lower, leaf⁻¹ upper lower *
        (leafFirst upper.succ lower middle + leafFirst middle.succ upper lower - leafFirst lower.succ upper middle)) / 2) *
      ((∑ lower, leaf⁻¹ middle lower *
        (leafFirst first.succ lower second + leafFirst second.succ first lower - leafFirst lower.succ first second)) / 2) -
    ((∑ lower, leaf⁻¹ upper lower *
        (leafFirst second.succ lower middle + leafFirst middle.succ second lower - leafFirst lower.succ second middle)) / 2) *
      ((∑ lower, leaf⁻¹ middle lower *
        (leafFirst first.succ lower upper + leafFirst upper.succ first lower - leafFirst lower.succ first upper)) / 2))

private def leafCovariantLapseHessianJet
    (lapseDerivative : SpatialIndex → ℝ) (lapseHessian : CovariantTensor)
    (leaf : LeafMatrix) (leafFirst : SpatialIndex → LeafMatrix) (first second : Fin 2) : ℝ :=
  lapseHessian first.succ second.succ -
    ∑ upper, ((∑ lower, leaf⁻¹ upper lower *
      (leafFirst first.succ lower second + leafFirst second.succ first lower - leafFirst lower.succ first second)) / 2) *
      lapseDerivative upper.succ

private theorem collarRicciJet_normal
    (lapse coefficient : ℝ) (leaf : LeafMatrix) (lapseDerivative coefficientDerivative : SpatialIndex → ℝ)
    (lapseHessian : CovariantTensor) (leafFirst : SpatialIndex → LeafMatrix)
    (leafSecond : SpatialIndex → SpatialIndex → LeafMatrix)
    (hlapse : lapse ≠ 0) (hleaf : leaf.det ≠ 0)
    (hsymmetric : ∀ first second, leaf first second = leaf second first)
    (hfirstSymmetric : ∀ direction first second, leafFirst direction first second = leafFirst direction second first)
    (hsecondSymmetric : ∀ first second row column, leafSecond first second row column = leafSecond first second column row)
    (hsecondCommute : ∀ first second, leafSecond first second = leafSecond second first)
    (hlapseCommute : ∀ first second, lapseHessian first second = lapseHessian second first)
    (hevolution : leafFirst 0 = (-2 * lapse * coefficient) • leaf)
    (hevolutionDerivative : ∀ direction, leafSecond direction 0 =
      (-2 * (lapseDerivative direction * coefficient + lapse * coefficientDerivative direction)) • leaf +
        (-2 * lapse * coefficient) • leafFirst direction) :
    metricRicciJet (blockTensor (lapse ^ 2) 0 leaf)
      (blockDerivative lapse lapseDerivative leafFirst)
      (blockSecondDerivative lapse lapseDerivative lapseHessian leafSecond) 0 0 =
      -lapse * leafLapseLaplacianJet lapseDerivative lapseHessian leaf leafFirst +
        2 * lapse * coefficientDerivative 0 - 2 * lapse ^ 2 * coefficient ^ 2 := by
  have hmetricInverse : (blockTensor (lapse ^ 2) 0 leaf)⁻¹ = blockTensor (lapse⁻¹ ^ 2) 0 leaf⁻¹ :=
    blockMetric_inverse (fun _ => lapse) (fun _ => leaf) 0 hlapse hleaf
  have hmetric10 := hsymmetric 1 0
  have hfirst10 (direction : SpatialIndex) := hfirstSymmetric direction 1 0
  have hsecond10 (first second : SpatialIndex) := hsecondSymmetric first second 1 0
  have hsecond01 (index : SpatialIndex) := hsecondCommute 0 index
  have hlapse10 := hlapseCommute 1 0
  have hlapse20 := hlapseCommute 2 0
  have hlapse21 := hlapseCommute 2 1
  have hdenominator : leaf 0 0 * leaf 1 1 - leaf 0 1 * leaf 0 1 ≠ 0 := by
    simpa only [Matrix.det_fin_two, hmetric10] using hleaf
  simp only [metricRicciJet, metricChristoffelDerivativeJet, metricChristoffelJet,
    hmetricInverse, blockDerivative, blockSecondDerivative, Fin.sum_univ_three,
    blockTensor_zero_zero, blockTensor_zero_succ, blockTensor_succ_zero,
    blockTensor_literal_00, blockTensor_literal_01, blockTensor_literal_02, blockTensor_literal_10, blockTensor_literal_20, blockTensor_literal_11, blockTensor_literal_12, blockTensor_literal_21, blockTensor_literal_22, Pi.zero_apply, zero_mul, mul_zero, zero_add, add_zero,
    Finset.sum_const_zero]
  simp only [leafRicciCurvatureJet, leafChristoffelDerivativeJet,
    leafCovariantLapseHessianJet, leafLapseLaplacianJet, Fin.sum_univ_two]
  simp only [hsecond01, hevolutionDerivative, hevolution, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two, Matrix.det_fin_two,
    Matrix.smul_apply, smul_eq_mul]
  try simp only [blockTensor_literal_00, blockTensor_literal_01, blockTensor_literal_02, blockTensor_literal_10, blockTensor_literal_20, blockTensor_literal_11, blockTensor_literal_12, blockTensor_literal_21, blockTensor_literal_22, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.zero_apply, zero_mul, mul_zero, zero_add, add_zero]
  norm_num
  simp only [hmetric10, hfirst10, hsecond10, hlapse10, hlapse20, hlapse21]
  field_simp (disch := first
    | assumption
    | positivity
    | (convert hdenominator using 1 <;> ring)
    | (convert pow_ne_zero 2 hdenominator using 1 <;> ring))
  ring1

private theorem collarRicciJet_tangent_00
    (lapse coefficient : ℝ) (leaf : LeafMatrix) (lapseDerivative coefficientDerivative : SpatialIndex → ℝ)
    (lapseHessian : CovariantTensor) (leafFirst : SpatialIndex → LeafMatrix)
    (leafSecond : SpatialIndex → SpatialIndex → LeafMatrix)
    (hlapse : lapse ≠ 0) (hleaf : leaf.det ≠ 0)
    (hsymmetric : ∀ first second, leaf first second = leaf second first)
    (hfirstSymmetric : ∀ direction first second, leafFirst direction first second = leafFirst direction second first)
    (hsecondSymmetric : ∀ first second row column, leafSecond first second row column = leafSecond first second column row)
    (hsecondCommute : ∀ first second, leafSecond first second = leafSecond second first)
    (hlapseCommute : ∀ first second, lapseHessian first second = lapseHessian second first)
    (hevolution : leafFirst 0 = (-2 * lapse * coefficient) • leaf)
    (hevolutionDerivative : ∀ direction, leafSecond direction 0 =
      (-2 * (lapseDerivative direction * coefficient + lapse * coefficientDerivative direction)) • leaf +
        (-2 * lapse * coefficient) • leafFirst direction) :
    metricRicciJet (blockTensor (lapse ^ 2) 0 leaf)
      (blockDerivative lapse lapseDerivative leafFirst)
      (blockSecondDerivative lapse lapseDerivative lapseHessian leafSecond) 1 1 =
      leafRicciCurvatureJet leaf leafFirst leafSecond 0 0 -
        leafCovariantLapseHessianJet lapseDerivative lapseHessian leaf leafFirst 0 0 / lapse +
        (coefficientDerivative 0 / lapse - 2 * coefficient ^ 2) * leaf 0 0 := by
  have hmetricInverse : (blockTensor (lapse ^ 2) 0 leaf)⁻¹ = blockTensor (lapse⁻¹ ^ 2) 0 leaf⁻¹ :=
    blockMetric_inverse (fun _ => lapse) (fun _ => leaf) 0 hlapse hleaf
  have hmetric10 := hsymmetric 1 0
  have hfirst10 (direction : SpatialIndex) := hfirstSymmetric direction 1 0
  have hsecond10 (first second : SpatialIndex) := hsecondSymmetric first second 1 0
  have hsecond01 (index : SpatialIndex) := hsecondCommute 0 index
  have hlapse10 := hlapseCommute 1 0
  have hlapse20 := hlapseCommute 2 0
  have hlapse21 := hlapseCommute 2 1
  have hdenominator : leaf 0 0 * leaf 1 1 - leaf 0 1 * leaf 0 1 ≠ 0 := by
    simpa only [Matrix.det_fin_two, hmetric10] using hleaf
  simp only [metricRicciJet, metricChristoffelDerivativeJet, metricChristoffelJet,
    hmetricInverse, blockDerivative, blockSecondDerivative, Fin.sum_univ_three,
    blockTensor_zero_zero, blockTensor_zero_succ, blockTensor_succ_zero,
    blockTensor_literal_00, blockTensor_literal_01, blockTensor_literal_02, blockTensor_literal_10, blockTensor_literal_20, blockTensor_literal_11, blockTensor_literal_12, blockTensor_literal_21, blockTensor_literal_22, Pi.zero_apply, zero_mul, mul_zero, zero_add, add_zero,
    Finset.sum_const_zero]
  simp only [leafRicciCurvatureJet, leafChristoffelDerivativeJet,
    leafCovariantLapseHessianJet, leafLapseLaplacianJet, Fin.sum_univ_two]
  simp only [hsecond01, hevolutionDerivative, hevolution, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two, Matrix.det_fin_two,
    Matrix.smul_apply, smul_eq_mul]
  try simp only [blockTensor_literal_00, blockTensor_literal_01, blockTensor_literal_02, blockTensor_literal_10, blockTensor_literal_20, blockTensor_literal_11, blockTensor_literal_12, blockTensor_literal_21, blockTensor_literal_22, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.zero_apply, zero_mul, mul_zero, zero_add, add_zero]
  norm_num
  simp only [hmetric10, hfirst10, hsecond10, hlapse10, hlapse20, hlapse21]
  field_simp (disch := first
    | assumption
    | positivity
    | (convert hdenominator using 1 <;> ring)
    | (convert pow_ne_zero 2 hdenominator using 1 <;> ring))
  ring1

private theorem collarRicciJet_tangent_01
    (lapse coefficient : ℝ) (leaf : LeafMatrix) (lapseDerivative coefficientDerivative : SpatialIndex → ℝ)
    (lapseHessian : CovariantTensor) (leafFirst : SpatialIndex → LeafMatrix)
    (leafSecond : SpatialIndex → SpatialIndex → LeafMatrix)
    (hlapse : lapse ≠ 0) (hleaf : leaf.det ≠ 0)
    (hsymmetric : ∀ first second, leaf first second = leaf second first)
    (hfirstSymmetric : ∀ direction first second, leafFirst direction first second = leafFirst direction second first)
    (hsecondSymmetric : ∀ first second row column, leafSecond first second row column = leafSecond first second column row)
    (hsecondCommute : ∀ first second, leafSecond first second = leafSecond second first)
    (hlapseCommute : ∀ first second, lapseHessian first second = lapseHessian second first)
    (hevolution : leafFirst 0 = (-2 * lapse * coefficient) • leaf)
    (hevolutionDerivative : ∀ direction, leafSecond direction 0 =
      (-2 * (lapseDerivative direction * coefficient + lapse * coefficientDerivative direction)) • leaf +
        (-2 * lapse * coefficient) • leafFirst direction) :
    metricRicciJet (blockTensor (lapse ^ 2) 0 leaf)
      (blockDerivative lapse lapseDerivative leafFirst)
      (blockSecondDerivative lapse lapseDerivative lapseHessian leafSecond) 1 2 =
      leafRicciCurvatureJet leaf leafFirst leafSecond 0 1 -
        leafCovariantLapseHessianJet lapseDerivative lapseHessian leaf leafFirst 0 1 / lapse +
        (coefficientDerivative 0 / lapse - 2 * coefficient ^ 2) * leaf 0 1 := by
  have hmetricInverse : (blockTensor (lapse ^ 2) 0 leaf)⁻¹ = blockTensor (lapse⁻¹ ^ 2) 0 leaf⁻¹ :=
    blockMetric_inverse (fun _ => lapse) (fun _ => leaf) 0 hlapse hleaf
  have hmetric10 := hsymmetric 1 0
  have hfirst10 (direction : SpatialIndex) := hfirstSymmetric direction 1 0
  have hsecond10 (first second : SpatialIndex) := hsecondSymmetric first second 1 0
  have hsecond01 (index : SpatialIndex) := hsecondCommute 0 index
  have hlapse10 := hlapseCommute 1 0
  have hlapse20 := hlapseCommute 2 0
  have hlapse21 := hlapseCommute 2 1
  have hdenominator : leaf 0 0 * leaf 1 1 - leaf 0 1 * leaf 0 1 ≠ 0 := by
    simpa only [Matrix.det_fin_two, hmetric10] using hleaf
  simp only [metricRicciJet, metricChristoffelDerivativeJet, metricChristoffelJet,
    hmetricInverse, blockDerivative, blockSecondDerivative, Fin.sum_univ_three,
    blockTensor_zero_zero, blockTensor_zero_succ, blockTensor_succ_zero,
    blockTensor_literal_00, blockTensor_literal_01, blockTensor_literal_02, blockTensor_literal_10, blockTensor_literal_20, blockTensor_literal_11, blockTensor_literal_12, blockTensor_literal_21, blockTensor_literal_22, Pi.zero_apply, zero_mul, mul_zero, zero_add, add_zero,
    Finset.sum_const_zero]
  simp only [leafRicciCurvatureJet, leafChristoffelDerivativeJet,
    leafCovariantLapseHessianJet, leafLapseLaplacianJet, Fin.sum_univ_two]
  simp only [hsecond01, hevolutionDerivative, hevolution, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two, Matrix.det_fin_two,
    Matrix.smul_apply, smul_eq_mul]
  try simp only [blockTensor_literal_00, blockTensor_literal_01, blockTensor_literal_02, blockTensor_literal_10, blockTensor_literal_20, blockTensor_literal_11, blockTensor_literal_12, blockTensor_literal_21, blockTensor_literal_22, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.zero_apply, zero_mul, mul_zero, zero_add, add_zero]
  norm_num
  simp only [hmetric10, hfirst10, hsecond10, hlapse10, hlapse20, hlapse21]
  field_simp (disch := first
    | assumption
    | positivity
    | (convert hdenominator using 1 <;> ring)
    | (convert pow_ne_zero 2 hdenominator using 1 <;> ring))
  ring1

private theorem collarRicciJet_tangent_10
    (lapse coefficient : ℝ) (leaf : LeafMatrix) (lapseDerivative coefficientDerivative : SpatialIndex → ℝ)
    (lapseHessian : CovariantTensor) (leafFirst : SpatialIndex → LeafMatrix)
    (leafSecond : SpatialIndex → SpatialIndex → LeafMatrix)
    (hlapse : lapse ≠ 0) (hleaf : leaf.det ≠ 0)
    (hsymmetric : ∀ first second, leaf first second = leaf second first)
    (hfirstSymmetric : ∀ direction first second, leafFirst direction first second = leafFirst direction second first)
    (hsecondSymmetric : ∀ first second row column, leafSecond first second row column = leafSecond first second column row)
    (hsecondCommute : ∀ first second, leafSecond first second = leafSecond second first)
    (hlapseCommute : ∀ first second, lapseHessian first second = lapseHessian second first)
    (hevolution : leafFirst 0 = (-2 * lapse * coefficient) • leaf)
    (hevolutionDerivative : ∀ direction, leafSecond direction 0 =
      (-2 * (lapseDerivative direction * coefficient + lapse * coefficientDerivative direction)) • leaf +
        (-2 * lapse * coefficient) • leafFirst direction) :
    metricRicciJet (blockTensor (lapse ^ 2) 0 leaf)
      (blockDerivative lapse lapseDerivative leafFirst)
      (blockSecondDerivative lapse lapseDerivative lapseHessian leafSecond) 2 1 =
      leafRicciCurvatureJet leaf leafFirst leafSecond 1 0 -
        leafCovariantLapseHessianJet lapseDerivative lapseHessian leaf leafFirst 1 0 / lapse +
        (coefficientDerivative 0 / lapse - 2 * coefficient ^ 2) * leaf 1 0 := by
  have hmetricInverse : (blockTensor (lapse ^ 2) 0 leaf)⁻¹ = blockTensor (lapse⁻¹ ^ 2) 0 leaf⁻¹ :=
    blockMetric_inverse (fun _ => lapse) (fun _ => leaf) 0 hlapse hleaf
  have hmetric10 := hsymmetric 1 0
  have hfirst10 (direction : SpatialIndex) := hfirstSymmetric direction 1 0
  have hsecond10 (first second : SpatialIndex) := hsecondSymmetric first second 1 0
  have hsecond01 (index : SpatialIndex) := hsecondCommute 0 index
  have hlapse10 := hlapseCommute 1 0
  have hlapse20 := hlapseCommute 2 0
  have hlapse21 := hlapseCommute 2 1
  have hdenominator : leaf 0 0 * leaf 1 1 - leaf 0 1 * leaf 0 1 ≠ 0 := by
    simpa only [Matrix.det_fin_two, hmetric10] using hleaf
  simp only [metricRicciJet, metricChristoffelDerivativeJet, metricChristoffelJet,
    hmetricInverse, blockDerivative, blockSecondDerivative, Fin.sum_univ_three,
    blockTensor_zero_zero, blockTensor_zero_succ, blockTensor_succ_zero,
    blockTensor_literal_00, blockTensor_literal_01, blockTensor_literal_02, blockTensor_literal_10, blockTensor_literal_20, blockTensor_literal_11, blockTensor_literal_12, blockTensor_literal_21, blockTensor_literal_22, Pi.zero_apply, zero_mul, mul_zero, zero_add, add_zero,
    Finset.sum_const_zero]
  simp only [leafRicciCurvatureJet, leafChristoffelDerivativeJet,
    leafCovariantLapseHessianJet, leafLapseLaplacianJet, Fin.sum_univ_two]
  simp only [hsecond01, hevolutionDerivative, hevolution, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two, Matrix.det_fin_two,
    Matrix.smul_apply, smul_eq_mul]
  try simp only [blockTensor_literal_00, blockTensor_literal_01, blockTensor_literal_02, blockTensor_literal_10, blockTensor_literal_20, blockTensor_literal_11, blockTensor_literal_12, blockTensor_literal_21, blockTensor_literal_22, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.zero_apply, zero_mul, mul_zero, zero_add, add_zero]
  norm_num
  simp only [hmetric10, hfirst10, hsecond10, hlapse10, hlapse20, hlapse21]
  field_simp (disch := first
    | assumption
    | positivity
    | (convert hdenominator using 1 <;> ring)
    | (convert pow_ne_zero 2 hdenominator using 1 <;> ring))
  ring1

private theorem collarRicciJet_tangent_11
    (lapse coefficient : ℝ) (leaf : LeafMatrix) (lapseDerivative coefficientDerivative : SpatialIndex → ℝ)
    (lapseHessian : CovariantTensor) (leafFirst : SpatialIndex → LeafMatrix)
    (leafSecond : SpatialIndex → SpatialIndex → LeafMatrix)
    (hlapse : lapse ≠ 0) (hleaf : leaf.det ≠ 0)
    (hsymmetric : ∀ first second, leaf first second = leaf second first)
    (hfirstSymmetric : ∀ direction first second, leafFirst direction first second = leafFirst direction second first)
    (hsecondSymmetric : ∀ first second row column, leafSecond first second row column = leafSecond first second column row)
    (hsecondCommute : ∀ first second, leafSecond first second = leafSecond second first)
    (hlapseCommute : ∀ first second, lapseHessian first second = lapseHessian second first)
    (hevolution : leafFirst 0 = (-2 * lapse * coefficient) • leaf)
    (hevolutionDerivative : ∀ direction, leafSecond direction 0 =
      (-2 * (lapseDerivative direction * coefficient + lapse * coefficientDerivative direction)) • leaf +
        (-2 * lapse * coefficient) • leafFirst direction) :
    metricRicciJet (blockTensor (lapse ^ 2) 0 leaf)
      (blockDerivative lapse lapseDerivative leafFirst)
      (blockSecondDerivative lapse lapseDerivative lapseHessian leafSecond) 2 2 =
      leafRicciCurvatureJet leaf leafFirst leafSecond 1 1 -
        leafCovariantLapseHessianJet lapseDerivative lapseHessian leaf leafFirst 1 1 / lapse +
        (coefficientDerivative 0 / lapse - 2 * coefficient ^ 2) * leaf 1 1 := by
  have hmetricInverse : (blockTensor (lapse ^ 2) 0 leaf)⁻¹ = blockTensor (lapse⁻¹ ^ 2) 0 leaf⁻¹ :=
    blockMetric_inverse (fun _ => lapse) (fun _ => leaf) 0 hlapse hleaf
  have hmetric10 := hsymmetric 1 0
  have hfirst10 (direction : SpatialIndex) := hfirstSymmetric direction 1 0
  have hsecond10 (first second : SpatialIndex) := hsecondSymmetric first second 1 0
  have hsecond01 (index : SpatialIndex) := hsecondCommute 0 index
  have hlapse10 := hlapseCommute 1 0
  have hlapse20 := hlapseCommute 2 0
  have hlapse21 := hlapseCommute 2 1
  have hdenominator : leaf 0 0 * leaf 1 1 - leaf 0 1 * leaf 0 1 ≠ 0 := by
    simpa only [Matrix.det_fin_two, hmetric10] using hleaf
  simp only [metricRicciJet, metricChristoffelDerivativeJet, metricChristoffelJet,
    hmetricInverse, blockDerivative, blockSecondDerivative, Fin.sum_univ_three,
    blockTensor_zero_zero, blockTensor_zero_succ, blockTensor_succ_zero,
    blockTensor_literal_00, blockTensor_literal_01, blockTensor_literal_02, blockTensor_literal_10, blockTensor_literal_20, blockTensor_literal_11, blockTensor_literal_12, blockTensor_literal_21, blockTensor_literal_22, Pi.zero_apply, zero_mul, mul_zero, zero_add, add_zero,
    Finset.sum_const_zero]
  simp only [leafRicciCurvatureJet, leafChristoffelDerivativeJet,
    leafCovariantLapseHessianJet, leafLapseLaplacianJet, Fin.sum_univ_two]
  simp only [hsecond01, hevolutionDerivative, hevolution, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two, Matrix.det_fin_two,
    Matrix.smul_apply, smul_eq_mul]
  try simp only [blockTensor_literal_00, blockTensor_literal_01, blockTensor_literal_02, blockTensor_literal_10, blockTensor_literal_20, blockTensor_literal_11, blockTensor_literal_12, blockTensor_literal_21, blockTensor_literal_22, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.zero_apply, zero_mul, mul_zero, zero_add, add_zero]
  norm_num
  simp only [hmetric10, hfirst10, hsecond10, hlapse10, hlapse20, hlapse21]
  field_simp (disch := first
    | assumption
    | positivity
    | (convert hdenominator using 1 <;> ring)
    | (convert pow_ne_zero 2 hdenominator using 1 <;> ring))
  ring1

theorem collarScalarCurvatureJet_eq
    (lapse coefficient : ℝ) (leaf : LeafMatrix) (lapseDerivative coefficientDerivative : SpatialIndex → ℝ)
    (lapseHessian : CovariantTensor) (leafFirst : SpatialIndex → LeafMatrix)
    (leafSecond : SpatialIndex → SpatialIndex → LeafMatrix)
    (hlapse : lapse ≠ 0) (hleaf : leaf.det ≠ 0)
    (hsymmetric : ∀ first second, leaf first second = leaf second first)
    (hfirstSymmetric : ∀ direction first second, leafFirst direction first second = leafFirst direction second first)
    (hsecondSymmetric : ∀ first second row column, leafSecond first second row column = leafSecond first second column row)
    (hsecondCommute : ∀ first second, leafSecond first second = leafSecond second first)
    (hlapseCommute : ∀ first second, lapseHessian first second = lapseHessian second first)
    (hevolution : leafFirst 0 = (-2 * lapse * coefficient) • leaf)
    (hevolutionDerivative : ∀ direction, leafSecond direction 0 =
      (-2 * (lapseDerivative direction * coefficient + lapse * coefficientDerivative direction)) • leaf +
        (-2 * lapse * coefficient) • leafFirst direction) :
    metricScalarCurvatureJet (blockTensor (lapse ^ 2) 0 leaf)
      (blockDerivative lapse lapseDerivative leafFirst)
      (blockSecondDerivative lapse lapseDerivative lapseHessian leafSecond) =
      leafScalarCurvatureJet leaf leafFirst leafSecond -
        2 * leafLapseLaplacianJet lapseDerivative lapseHessian leaf leafFirst / lapse -
        6 * coefficient ^ 2 + 4 * coefficientDerivative 0 / lapse := by
  have hmetricInverse : (blockTensor (lapse ^ 2) 0 leaf)⁻¹ = blockTensor (lapse⁻¹ ^ 2) 0 leaf⁻¹ :=
    blockMetric_inverse (fun _ => lapse) (fun _ => leaf) 0 hlapse hleaf
  have hmetric10 := hsymmetric 1 0
  have hfirst10 (direction : SpatialIndex) := hfirstSymmetric direction 1 0
  have hsecond10 (first second : SpatialIndex) := hsecondSymmetric first second 1 0
  have hsecond01 (index : SpatialIndex) := hsecondCommute 0 index
  have hlapse10 := hlapseCommute 1 0
  have hlapse20 := hlapseCommute 2 0
  have hlapse21 := hlapseCommute 2 1
  have hdenominator : leaf 0 0 * leaf 1 1 - leaf 0 1 * leaf 0 1 ≠ 0 := by
    simpa only [Matrix.det_fin_two, hmetric10] using hleaf
  have hnormal := collarRicciJet_normal lapse coefficient leaf lapseDerivative coefficientDerivative lapseHessian
    leafFirst leafSecond hlapse hleaf hsymmetric hfirstSymmetric hsecondSymmetric
    hsecondCommute hlapseCommute hevolution hevolutionDerivative
  have htangent_00 := collarRicciJet_tangent_00 lapse coefficient leaf lapseDerivative coefficientDerivative lapseHessian
    leafFirst leafSecond hlapse hleaf hsymmetric hfirstSymmetric hsecondSymmetric
    hsecondCommute hlapseCommute hevolution hevolutionDerivative
  have htangent_01 := collarRicciJet_tangent_01 lapse coefficient leaf lapseDerivative coefficientDerivative lapseHessian
    leafFirst leafSecond hlapse hleaf hsymmetric hfirstSymmetric hsecondSymmetric
    hsecondCommute hlapseCommute hevolution hevolutionDerivative
  have htangent_10 := collarRicciJet_tangent_10 lapse coefficient leaf lapseDerivative coefficientDerivative lapseHessian
    leafFirst leafSecond hlapse hleaf hsymmetric hfirstSymmetric hsecondSymmetric
    hsecondCommute hlapseCommute hevolution hevolutionDerivative
  have htangent_11 := collarRicciJet_tangent_11 lapse coefficient leaf lapseDerivative coefficientDerivative lapseHessian
    leafFirst leafSecond hlapse hleaf hsymmetric hfirstSymmetric hsecondSymmetric
    hsecondCommute hlapseCommute hevolution hevolutionDerivative
  simp only [metricScalarCurvatureJet, hmetricInverse, Fin.sum_univ_three,
    blockTensor_zero_zero, blockTensor_zero_succ, blockTensor_succ_zero,
    blockTensor_literal_00, blockTensor_literal_01, blockTensor_literal_02, blockTensor_literal_10, blockTensor_literal_20, blockTensor_literal_11, blockTensor_literal_12, blockTensor_literal_21, blockTensor_literal_22, Pi.zero_apply, zero_mul, mul_zero, zero_add, add_zero]
  rw [hnormal, htangent_00, htangent_01, htangent_10, htangent_11]
  simp only [leafScalarCurvatureJet, leafRicciCurvatureJet,
    leafLapseLaplacianJet, leafCovariantLapseHessianJet, Fin.sum_univ_two]
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two,
    Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul]
  try simp only [blockTensor_literal_00, blockTensor_literal_01, blockTensor_literal_02, blockTensor_literal_10, blockTensor_literal_20, blockTensor_literal_11, blockTensor_literal_12, blockTensor_literal_21, blockTensor_literal_22, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.zero_apply, zero_mul, mul_zero, zero_add, add_zero]
  norm_num
  simp only [hmetric10]
  field_simp (disch := first
    | assumption
    | positivity
    | (convert hdenominator using 1 <;> ring)
    | (convert pow_ne_zero 2 hdenominator using 1 <;> ring))
  ring1

end

end JSPPenrose.CollarCoordinates
