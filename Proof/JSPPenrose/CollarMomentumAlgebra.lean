module

public import JSPPenrose.CollarBlockConnection

/-!
Finite first-jet contraction for the collar momentum. The time derivative
of the leaf metric is the prescribed conformal evolution.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Elementwise

def collarTensorJet (lapse coefficient normalCorrection : ℝ) (mixed : Fin 2 → ℝ)
    (leaf : LeafMatrix) : CovariantTensor :=
  blockTensor (lapse ^ 2 * coefficient + lapse * normalCorrection)
    (fun index => lapse * mixed index) (coefficient • leaf)

def collarTensorDerivativeJet (lapse coefficient normalCorrection : ℝ) (mixed : Fin 2 → ℝ)
    (leaf : LeafMatrix) (lapseDerivative coefficientDerivative normalCorrectionDerivative : SpatialIndex → ℝ)
    (mixedDerivative : SpatialIndex → Fin 2 → ℝ) (leafDerivative : SpatialIndex → LeafMatrix)
    (direction : SpatialIndex) : CovariantTensor :=
  blockTensor
    (2 * lapse * lapseDerivative direction * coefficient + lapse ^ 2 * coefficientDerivative direction +
      lapseDerivative direction * normalCorrection + lapse * normalCorrectionDerivative direction)
    (fun index => lapseDerivative direction * mixed index + lapse * mixedDerivative direction index)
    (coefficientDerivative direction • leaf + coefficient • leafDerivative direction)

def collarTraceDerivativeJet (lapse normalCorrection : ℝ)
    (lapseDerivative coefficientDerivative normalCorrectionDerivative : SpatialIndex → ℝ)
    (direction : SpatialIndex) : ℝ :=
  3 * coefficientDerivative direction + normalCorrectionDerivative direction / lapse -
    normalCorrection * lapseDerivative direction / lapse ^ 2

def collarMomentumJet (lapse coefficient normalCorrection : ℝ) (mixed : Fin 2 → ℝ)
    (leaf : LeafMatrix) (lapseDerivative coefficientDerivative normalCorrectionDerivative : SpatialIndex → ℝ)
    (mixedDerivative : SpatialIndex → Fin 2 → ℝ) (leafDerivative : SpatialIndex → LeafMatrix)
    (index : SpatialIndex) : ℝ :=
  (∑ first, ∑ second, blockTensor (lapse⁻¹ ^ 2) 0 leaf⁻¹ first second *
    (collarTensorDerivativeJet lapse coefficient normalCorrection mixed leaf lapseDerivative
        coefficientDerivative normalCorrectionDerivative mixedDerivative leafDerivative first second index -
      (∑ upper, blockChristoffelJet lapse leaf lapseDerivative leafDerivative upper first second *
        collarTensorJet lapse coefficient normalCorrection mixed leaf upper index) -
      (∑ upper, blockChristoffelJet lapse leaf lapseDerivative leafDerivative upper first index *
        collarTensorJet lapse coefficient normalCorrection mixed leaf second upper))) -
    collarTraceDerivativeJet lapse normalCorrection lapseDerivative coefficientDerivative
      normalCorrectionDerivative index

def leafCovectorDivergenceJet (leaf : LeafMatrix) (leafDerivative : SpatialIndex → LeafMatrix)
    (mixed : Fin 2 → ℝ) (mixedDerivative : SpatialIndex → Fin 2 → ℝ) : ℝ :=
  ∑ first, ∑ second, leaf⁻¹ first second *
    (mixedDerivative first.succ second -
      ∑ upper, ((∑ lower, leaf⁻¹ upper lower *
        (leafDerivative first.succ lower second + leafDerivative second.succ first lower -
          leafDerivative lower.succ first second)) / 2) * mixed upper)

theorem collarMomentumJet_normal (lapse coefficient normalCorrection : ℝ) (mixed : Fin 2 → ℝ)
    (leaf : LeafMatrix) (lapseDerivative coefficientDerivative normalCorrectionDerivative : SpatialIndex → ℝ)
    (mixedDerivative : SpatialIndex → Fin 2 → ℝ) (leafDerivative : SpatialIndex → LeafMatrix)
    (hlapse : lapse ≠ 0) (hleaf : leaf.det ≠ 0)
    (hsymmetric : ∀ first second, leaf first second = leaf second first)
    (hderivative : ∀ direction first second,
      leafDerivative direction first second = leafDerivative direction second first)
    (hevolution : leafDerivative 0 = (-2 * lapse * coefficient) • leaf) :
    collarMomentumJet lapse coefficient normalCorrection mixed leaf lapseDerivative coefficientDerivative
        normalCorrectionDerivative mixedDerivative leafDerivative 0 =
      lapse * leafCovectorDivergenceJet leaf leafDerivative mixed mixedDerivative +
        2 * (∑ first, ∑ second, leaf⁻¹ first second * lapseDerivative first.succ * mixed second) -
        2 * (coefficientDerivative 0 + normalCorrection * coefficient) := by
  have hmetric10 := hsymmetric 1 0
  have hderivative10 (direction : SpatialIndex) := hderivative direction 1 0
  have hdenominator : leaf 0 0 * leaf 1 1 - leaf 0 1 * leaf 0 1 ≠ 0 := by
    simpa only [Matrix.det_fin_two, hmetric10] using hleaf
  have hdenominatorReverse : leaf 1 1 * leaf 0 0 - leaf 0 1 ^ 2 ≠ 0 := by
    intro hzero
    apply hdenominator
    calc
      _ = leaf 1 1 * leaf 0 0 - leaf 0 1 ^ 2 := by ring
      _ = 0 := hzero
  have hdenominatorNeg : -leaf 0 1 ^ 2 + leaf 1 1 * leaf 0 0 ≠ 0 := by
    intro hzero
    apply hdenominatorReverse
    calc
      _ = -leaf 0 1 ^ 2 + leaf 1 1 * leaf 0 0 := by ring
      _ = 0 := hzero
  simp only [collarMomentumJet, collarTensorDerivativeJet, collarTensorJet, collarTraceDerivativeJet,
    blockChristoffelJet, blockDerivative, leafCovectorDivergenceJet, Fin.sum_univ_succ,
    blockTensor_zero_zero, blockTensor_zero_succ, blockTensor_succ_zero, blockTensor_succ_succ,
    Pi.zero_apply, zero_mul, mul_zero, zero_add, add_zero, Finset.sum_const_zero,
    hevolution, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two, Matrix.det_fin_two,
    Matrix.smul_apply, smul_eq_mul, hmetric10, hderivative10]
  field_simp [hlapse, hdenominator, hdenominatorReverse, hdenominatorNeg] <;>
      ring_nf <;>
      field_simp [hlapse, hdenominator, hdenominatorReverse, hdenominatorNeg] <;> ring

theorem collarMomentumJet_tangent (lapse coefficient normalCorrection : ℝ) (mixed : Fin 2 → ℝ)
    (leaf : LeafMatrix) (lapseDerivative coefficientDerivative normalCorrectionDerivative : SpatialIndex → ℝ)
    (mixedDerivative : SpatialIndex → Fin 2 → ℝ) (leafDerivative : SpatialIndex → LeafMatrix)
    (hlapse : lapse ≠ 0) (hleaf : leaf.det ≠ 0)
    (hsymmetric : ∀ first second, leaf first second = leaf second first)
    (hderivative : ∀ direction first second,
      leafDerivative direction first second = leafDerivative direction second first)
    (hevolution : leafDerivative 0 = (-2 * lapse * coefficient) • leaf) (index : Fin 2) :
    collarMomentumJet lapse coefficient normalCorrection mixed leaf lapseDerivative coefficientDerivative
        normalCorrectionDerivative mixedDerivative leafDerivative index.succ =
      mixedDerivative 0 index / lapse - 2 * coefficient * mixed index -
        2 * coefficientDerivative index.succ - normalCorrectionDerivative index.succ / lapse := by
  have hmetric10 := hsymmetric 1 0
  have hderivative10 (direction : SpatialIndex) := hderivative direction 1 0
  have hdenominator : leaf 0 0 * leaf 1 1 - leaf 0 1 * leaf 0 1 ≠ 0 := by
    simpa only [Matrix.det_fin_two, hmetric10] using hleaf
  have hdenominatorReverse : leaf 1 1 * leaf 0 0 - leaf 0 1 ^ 2 ≠ 0 := by
    intro hzero
    apply hdenominator
    calc
      _ = leaf 1 1 * leaf 0 0 - leaf 0 1 ^ 2 := by ring
      _ = 0 := hzero
  have hdenominatorNeg : -leaf 0 1 ^ 2 + leaf 1 1 * leaf 0 0 ≠ 0 := by
    intro hzero
    apply hdenominatorReverse
    calc
      _ = -leaf 0 1 ^ 2 + leaf 1 1 * leaf 0 0 := by ring
      _ = 0 := hzero
  have hdenominatorCanonical : leaf 0 0 * leaf 1 1 - leaf 0 1 ^ 2 ≠ 0 := by
    convert hdenominator using 1 <;> ring
  have hdenominatorSquared :
      -(leaf 0 0 * leaf 1 1 * leaf 0 1 ^ 2 * 2) +
        leaf 0 0 ^ 2 * leaf 1 1 ^ 2 + leaf 0 1 ^ 4 ≠ 0 := by
    convert pow_ne_zero 2 hdenominatorCanonical using 1 <;> ring
  fin_cases index
  all_goals
    simp only [collarMomentumJet, collarTensorDerivativeJet, collarTensorJet, collarTraceDerivativeJet,
      blockChristoffelJet, blockDerivative, Fin.sum_univ_succ,
      blockTensor_zero_zero, blockTensor_zero_succ, blockTensor_succ_zero, blockTensor_succ_succ,
      Pi.zero_apply, zero_mul, mul_zero, zero_add, add_zero, Finset.sum_const_zero,
      hevolution, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simp [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two, Matrix.det_fin_two,
      Matrix.smul_apply, smul_eq_mul, hmetric10, hderivative10]
    field_simp [hlapse, hdenominator, hdenominatorReverse, hdenominatorNeg,
        hdenominatorCanonical, hdenominatorSquared] <;>
      ring_nf <;>
      field_simp [hlapse, hdenominator, hdenominatorReverse, hdenominatorNeg,
        hdenominatorCanonical, hdenominatorSquared] <;> ring

end

end JSPPenrose.CollarCoordinates
