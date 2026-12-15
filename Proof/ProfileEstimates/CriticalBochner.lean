module

public import ProfileEstimates.CanonicalQuadraticCoercivity

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Matrix CoupledWarp ClosedFloorEstimates
open scoped BigOperators

/-- At a critical height the profile quadratic has this invariant expression.
The identity uses the two contractions of the original finite-jet tensor. -/
theorem quadratic_at_critical_height (inverseMetric tensor : CovariantTensor)
    (scale : ℝ) (hscale : 0 < scale) (jet : Input)
    (hcritical : heightCovector inverseMetric scale hscale jet = 0) :
    let sum := sumTensor inverseMetric tensor scale hscale jet
    quadratic inverseMetric tensor scale hscale jet =
      (tensorNormSq inverseMetric sum - tensorTrace inverseMetric sum ^ 2) / 2 +
        traceValue inverseMetric tensor scale hscale jet * tensorTrace inverseMetric sum := by
  dsimp only
  let S := sumTensor inverseMetric tensor scale hscale jet
  let grad := gradient inverseMetric jet
  let weight := fluxWeight inverseMetric scale hscale jet
  let w := slopeVector inverseMetric scale hscale jet
  let factor := (profileSlope scale (height inverseMetric scale hscale jet) + 4) /
    response inverseMetric scale hscale jet
  have hpair : tensorPairing S w w = weight ^ 2 * tensorPairing S grad grad := by
    unfold w slopeVector tensorPairing
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, weight, grad]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have htrace : traceValue inverseMetric tensor scale hscale jet +
      factor * tensorPairing S w w = tensorTrace inverseMetric S := by
    rw [hpair]
    change tensorTrace inverseMetric S - factor * weight ^ 2 * tensorPairing S grad grad +
      factor * (weight ^ 2 * tensorPairing S grad grad) = _
    ring
  have hdiff : differenceTensor inverseMetric tensor scale hscale jet = S := by
    simp [differenceTensor, hcritical, S]
  unfold quadratic
  dsimp only
  rw [hcritical, hdiff]
  simp only [Matrix.mulVec_zero, dotProduct_zero, tensorPairing, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
  change (tensorNormSq inverseMetric S - tensorTrace inverseMetric S ^ 2) / 2 +
    traceValue inverseMetric tensor scale hscale jet *
    (traceValue inverseMetric tensor scale hscale jet + factor * tensorPairing S w w) = _
  rw [htrace]

/-- The algebraic tensor terms in the critical-height weighted Bochner flux
after the derivative-of-trace and Ricci terms have been separated. -/
def criticalBochnerTensor (tensor : CovariantTensor) (direction : CartesianPoint)
    (weightedTrace : ℝ) : ℝ :=
  let ordinaryTrace := tensorTrace 1 tensor
  tensorNormSq 1 tensor - ordinaryTrace ^ 2 -
    (tensor *ᵥ direction) ⬝ᵥ (tensor *ᵥ direction) +
    ordinaryTrace * tensorPairing tensor direction direction + weightedTrace * ordinaryTrace

/-- At a prepared product face, the first trace equation forces the normal
entry to vanish. Only the mixed Hessian entries contribute to the critical
quadratic and the tensor part of its Bochner flux. -/
theorem product_face_critical_quadratics (scale : ℝ) (hscale : 0 < scale) (jet : Input)
    (haxis : ∀ index ≠ (0 : SpatialIndex), jet.2.2.1 index = 0)
    (hsym : ∀ row column, jet.2.2.2 row column = jet.2.2.2 column row)
    (htangent : ∀ i j : SpatialIndex, i ≠ 0 → j ≠ 0 → jet.2.2.2 i j = 0)
    (htrace : traceValue 1 0 scale hscale jet = 0)
    (hcritical : heightCovector 1 scale hscale jet = 0) :
    let S := sumTensor 1 0 scale hscale jet
    let energy := quadratic 1 0 scale hscale jet
    let reciprocal := (denominator 1 scale hscale jet)⁻¹
    energy = (S 0 1) ^ 2 + (S 0 2) ^ 2 ∧
      criticalBochnerTensor S (slopeVector 1 scale hscale jet) (traceValue 1 0 scale hscale jet) =
        (1 + reciprocal) * energy := by
  let S := sumTensor 1 0 scale hscale jet
  let w := slopeVector 1 scale hscale jet
  let d := (denominator 1 scale hscale jet)⁻¹
  let p := profileSlope scale (height 1 scale hscale jet)
  let mixed := (S 0 1) ^ 2 + (S 0 2) ^ 2
  have ht (i j : SpatialIndex) (hi : i ≠ 0) (hj : j ≠ 0) : S i j = 0 := by
    simp [S, sumTensor, htangent i j hi hj]
  have hT : transverseTrace S = 0 := by simp [transverseTrace, ht 1 1 (by decide) (by decide),
    ht 2 2 (by decide) (by decide)]
  have hTF : transverseTraceFreeSquare S = 0 := by
    simp [transverseTraceFreeSquare, ht 1 1 (by decide) (by decide), ht 2 2 (by decide) (by decide),
      ht 1 2 (by decide) (by decide)]
  have hS : ∀ i j, S i j = S j i := sumTensor_symmetric 1 0 scale hscale jet (by intros; rfl) hsym
  have hsl : (w 0) ^ 2 = 1 - d := orthonormal_axial_slope_square scale hscale jet haxis
  have hpos : 0 < axialWeight p d := axialWeight_pos (profileSlope_bounds hscale.le _).1
    (inv_pos.mpr (denominator_pos 1 scale hscale jet)) (by linarith only [hsl, sq_nonneg (w 0)])
  have htr := orthonormal_axial_trace 0 scale hscale jet haxis
  change traceValue 1 0 scale hscale jet = transverseTrace S + axialWeight p d * S 0 0 at htr
  rw [htrace, hT, zero_add] at htr
  have h00 : S 0 0 = 0 := (mul_eq_zero.mp htr.symm).resolve_left hpos.ne'
  have hm : tensorTrace 1 S = 0 := by rw [tensorTrace_one_axial, hT, h00, add_zero]
  have hn : tensorNormSq 1 S = 2 * mixed := by
    rw [tensorNormSq_one_axial S hS, hTF, hT, h00]
    change _ = 2 * ((S 0 1) ^ 2 + (S 0 2) ^ 2)
    ring
  have he : quadratic 1 0 scale hscale jet = mixed := by
    rw [quadratic_at_critical_height 1 0 scale hscale jet hcritical, htrace]
    change (tensorNormSq 1 S - tensorTrace 1 S ^ 2) / 2 + 0 * tensorTrace 1 S = mixed
    rw [hn, hm]
    ring
  have hw := orthonormal_axial_slopeVector scale hscale jet haxis
  change w = ![w 0, 0, 0] at hw
  have ha (i : SpatialIndex) : (S *ᵥ w) i = S i 0 * w 0 := by
    conv_lhs => rw [hw]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have haa : (S *ᵥ w) ⬝ᵥ (S *ᵥ w) = (1 - d) * mixed := by
    simp only [dotProduct, Fin.sum_univ_three, ha, h00, hS 1 0, hS 2 0]
    rw [← hsl]
    unfold mixed
    ring
  refine ⟨he, ?_⟩
  change criticalBochnerTensor S w (traceValue 1 0 scale hscale jet) = (1 + d) * _
  unfold criticalBochnerTensor
  rw [htrace, hm, hn, haa, he]
  ring

end JSPPenrose.FixedProfileJet
