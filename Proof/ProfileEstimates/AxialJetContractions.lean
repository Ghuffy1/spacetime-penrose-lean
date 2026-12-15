module

public import ProfileEstimates.FiniteProfileJet
public import ProfileEstimates.ProfileCompletedSquares

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Matrix CoupledWarp ClosedFloorEstimates
open scoped BigOperators

def transverseTrace (tensor : CovariantTensor) : ℝ :=
  tensor 1 1 + tensor 2 2

def transverseTraceFreeSquare (tensor : CovariantTensor) : ℝ :=
  (tensor 1 1 - tensor 2 2) ^ 2 / 2 + 2 * (tensor 1 2) ^ 2

theorem tensorTrace_one (tensor : CovariantTensor) :
    tensorTrace 1 tensor = ∑ index, tensor index index := by
  unfold tensorTrace
  apply Finset.sum_congr rfl
  intro row _
  rw [Finset.sum_eq_single row]
  · simp
  · intro column _ hcolumn
    simp [Ne.symm hcolumn]
  · simp

theorem tensorNormSq_one (tensor : CovariantTensor) :
    tensorNormSq 1 tensor = ∑ row, ∑ column, (tensor row column) ^ 2 := by
  unfold tensorNormSq
  refine Finset.sum_congr rfl fun row _ => Finset.sum_congr rfl fun column _ => ?_
  rw [Finset.sum_eq_single row]
  · rw [Finset.sum_eq_single column]
    · simp [pow_two]
    · intro fourth _ hfourth
      simp [Ne.symm hfourth]
    · simp
  · intro third _ hthird
    simp [Matrix.one_apply, Ne.symm hthird]
  · simp

theorem tensorTrace_one_axial (tensor : CovariantTensor) :
    tensorTrace 1 tensor = transverseTrace tensor + tensor 0 0 := by
  rw [tensorTrace_one, Fin.sum_univ_three, transverseTrace]
  ring

theorem tensorNormSq_one_axial (tensor : CovariantTensor)
    (hsymmetric : ∀ row column, tensor row column = tensor column row) :
    tensorNormSq 1 tensor =
      transverseTraceFreeSquare tensor + (transverseTrace tensor) ^ 2 / 2 +
        2 * ((tensor 0 1) ^ 2 + (tensor 0 2) ^ 2) + (tensor 0 0) ^ 2 := by
  simp only [tensorNormSq_one, Fin.sum_univ_three]
  rw [hsymmetric 1 0, hsymmetric 2 0, hsymmetric 2 1]
  unfold transverseTrace transverseTraceFreeSquare
  ring

theorem orthonormal_axial_slopeNormSq (jet : Input)
    (haxis : ∀ index ≠ (0 : SpatialIndex), jet.2.2.1 index = 0) :
    slopeNormSq 1 jet = (jet.2.2.1 0) ^ 2 := by
  have hone := haxis 1 (by decide)
  have htwo := haxis 2 (by decide)
  simp only [slopeNormSq, Matrix.one_mulVec, dotProduct, Fin.sum_univ_three, hone, htwo,
    zero_mul, add_zero]
  rw [← pow_two, max_eq_right (sq_nonneg _)]

theorem orthonormal_axial_slopeVector (scale : ℝ) (hscale : 0 < scale) (jet : Input)
    (haxis : ∀ index ≠ (0 : SpatialIndex), jet.2.2.1 index = 0) :
    slopeVector 1 scale hscale jet = ![slopeVector 1 scale hscale jet 0, 0, 0] := by
  have hone := haxis 1 (by decide)
  have htwo := haxis 2 (by decide)
  funext index
  fin_cases index <;> simp [slopeVector, gradient, hone, htwo]

theorem orthonormal_axial_slope_square (scale : ℝ) (hscale : 0 < scale) (jet : Input)
    (haxis : ∀ index ≠ (0 : SpatialIndex), jet.2.2.1 index = 0) :
    (slopeVector 1 scale hscale jet 0) ^ 2 = 1 - (denominator 1 scale hscale jet)⁻¹ := by
  let den := denominator 1 scale hscale jet
  let lapse := profileLapse scale (height 1 scale hscale jet)
  let first := jet.2.2.1 0
  have hden : 0 < den := denominator_pos 1 scale hscale jet
  have hformula : den = 1 + lapse ^ 2 * first ^ 2 := by
    unfold den denominator
    rw [orthonormal_axial_slopeNormSq jet haxis]
  have hslope : slopeVector 1 scale hscale jet 0 = lapse / Real.sqrt den * first := by
    simp only [slopeVector, gradient, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      fluxWeight, den, lapse, first]
  rw [hslope]
  change (lapse / Real.sqrt den * first) ^ 2 = 1 - den⁻¹
  calc
    _ = (lapse ^ 2 * first ^ 2) / den := by
      rw [mul_pow, div_pow, Real.sq_sqrt hden.le, div_mul_eq_mul_div]
    _ = (den - 1) / den := by rw [hformula]; ring
    _ = _ := by rw [sub_div, div_self hden.ne', one_div]

theorem orthonormal_axial_projection (scale : ℝ) (hscale : 0 < scale) (jet : Input)
    (haxis : ∀ index ≠ (0 : SpatialIndex), jet.2.2.1 index = 0) :
    let parameter := profileSlope scale (height 1 scale hscale jet)
    let reciprocal := (denominator 1 scale hscale jet)⁻¹
    (parameter + 4) / response 1 scale hscale jet * (slopeVector 1 scale hscale jet 0) ^ 2 =
      1 - axialWeight parameter reciprocal := by
  dsimp only
  let parameter := profileSlope scale (height 1 scale hscale jet)
  let reciprocal := (denominator 1 scale hscale jet)⁻¹
  have hresponse : response 1 scale hscale jet = 4 + parameter * (1 - reciprocal) := by
    unfold response normSquareResponse
    rw [logarithmicSlope_profileLapse]
    rfl
  have hresponsePos : 0 < 4 + parameter * (1 - reciprocal) :=
    hresponse ▸ response_pos 1 scale hscale jet
  change (parameter + 4) / response 1 scale hscale jet * (slopeVector 1 scale hscale jet 0) ^ 2 = _
  rw [orthonormal_axial_slope_square scale hscale jet haxis, hresponse, axialWeight]
  change (parameter + 4) / (4 + parameter * (1 - reciprocal)) * (1 - reciprocal) =
    1 - 4 * reciprocal / (4 + parameter * (1 - reciprocal))
  field_simp [hresponsePos.ne']
  ring

theorem orthonormal_axial_trace (tensor : CovariantTensor) (scale : ℝ) (hscale : 0 < scale)
    (jet : Input) (haxis : ∀ index ≠ (0 : SpatialIndex), jet.2.2.1 index = 0) :
    let sum := sumTensor 1 tensor scale hscale jet
    let parameter := profileSlope scale (height 1 scale hscale jet)
    let reciprocal := (denominator 1 scale hscale jet)⁻¹
    traceValue 1 tensor scale hscale jet =
      transverseTrace sum + axialWeight parameter reciprocal * sum 0 0 := by
  dsimp only
  let sum := sumTensor 1 tensor scale hscale jet
  let parameter := profileSlope scale (height 1 scale hscale jet)
  let reciprocal := (denominator 1 scale hscale jet)⁻¹
  let first := jet.2.2.1 0
  let scaleFactor := fluxWeight 1 scale hscale jet
  let axialSlope := slopeVector 1 scale hscale jet 0
  have hone := haxis 1 (by decide)
  have htwo := haxis 2 (by decide)
  have hpair : tensorPairing sum (gradient 1 jet) (gradient 1 jet) = sum 0 0 * first ^ 2 := by
    simp only [tensorPairing, gradient, Matrix.one_mulVec, Fin.sum_univ_three, hone, htwo,
      mul_zero, zero_mul, add_zero, first]
    ring
  have hscaleFactor : axialSlope = scaleFactor * first := by
    simp only [axialSlope, slopeVector, gradient, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      scaleFactor, first]
  have hprojection : (parameter + 4) / response 1 scale hscale jet *
      (scaleFactor ^ 2 * first ^ 2) = 1 - axialWeight parameter reciprocal := by
    have h := orthonormal_axial_projection scale hscale jet haxis
    change (parameter + 4) / response 1 scale hscale jet * axialSlope ^ 2 =
      1 - axialWeight parameter reciprocal at h
    rwa [hscaleFactor, mul_pow] at h
  have hcorrection : correction 1 scale hscale jet * (sum 0 0 * first ^ 2) =
      (1 - axialWeight parameter reciprocal) * sum 0 0 := by
    change ((parameter + 4) / response 1 scale hscale jet * scaleFactor ^ 2) *
      (sum 0 0 * first ^ 2) = _
    calc
      _ = ((parameter + 4) / response 1 scale hscale jet) *
          (scaleFactor ^ 2 * first ^ 2) * sum 0 0 := by ring
      _ = _ := by rw [hprojection]
  change tensorTrace 1 sum - correction 1 scale hscale jet *
    tensorPairing sum (gradient 1 jet) (gradient 1 jet) = _
  rw [tensorTrace_one_axial, hpair, hcorrection]
  ring

end JSPPenrose.FixedProfileJet
