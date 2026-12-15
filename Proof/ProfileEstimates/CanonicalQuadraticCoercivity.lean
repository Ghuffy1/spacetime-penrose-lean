module

public import ProfileEstimates.AxialJetContractions

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Matrix CoupledWarp ClosedFloorEstimates
open scoped BigOperators

theorem sumTensor_symmetric (inverseMetric tensor : CovariantTensor) (scale : ℝ)
    (hscale : 0 < scale) (jet : Input)
    (htensor : ∀ row column, tensor row column = tensor column row)
    (hhessian : ∀ row column, jet.2.2.2 row column = jet.2.2.2 column row) :
    ∀ row column, sumTensor inverseMetric tensor scale hscale jet row column =
      sumTensor inverseMetric tensor scale hscale jet column row := by
  intro row column
  simp only [sumTensor, Matrix.add_apply, Matrix.smul_apply, htensor row column, hhessian row column]

/-- The actual finite-jet quadratic equals the completed squares in an
orthonormal frame aligned with the first scalar's slope. -/
theorem orthonormal_axial_quadratic_eq_completed_squares
    (tensor : CovariantTensor) (scale : ℝ) (hscale : 0 < scale) (jet : Input)
    (haxis : ∀ index ≠ (0 : SpatialIndex), jet.2.2.1 index = 0)
    (hsymmetric : ∀ row column, sumTensor 1 tensor scale hscale jet row column =
      sumTensor 1 tensor scale hscale jet column row) :
    let sum := sumTensor 1 tensor scale hscale jet
    let parameter := profileSlope scale (height 1 scale hscale jet)
    let reciprocal := (denominator 1 scale hscale jet)⁻¹
    let slope := slopeVector 1 scale hscale jet 0
    let tangentHeight := heightCovector 1 scale hscale jet
    quadratic 1 tensor scale hscale jet =
      profileEnergySquares parameter reciprocal slope (transverseTraceFreeSquare sum)
        (sum 0 1) (sum 0 2) (sum 0 0) (traceValue 1 tensor scale hscale jet)
        (tangentHeight 0) (tangentHeight 1) (tangentHeight 2) := by
  dsimp only
  let sum := sumTensor 1 tensor scale hscale jet
  let difference := differenceTensor 1 tensor scale hscale jet
  let parameter := profileSlope scale (height 1 scale hscale jet)
  let reciprocal := (denominator 1 scale hscale jet)⁻¹
  let direction := slopeVector 1 scale hscale jet
  let slope := direction 0
  let tangentHeight := heightCovector 1 scale hscale jet
  let trace := traceValue 1 tensor scale hscale jet
  have hparameter : 0 ≤ parameter := (profileSlope_bounds hscale.le _).1
  have hslope : slope ^ 2 = 1 - reciprocal :=
    orthonormal_axial_slope_square scale hscale jet haxis
  have hprojection : (parameter + 4) / response 1 scale hscale jet * slope ^ 2 =
      1 - axialWeight parameter reciprocal :=
    orthonormal_axial_projection scale hscale jet haxis
  have htrace : trace = transverseTrace sum + axialWeight parameter reciprocal * sum 0 0 :=
    orthonormal_axial_trace tensor scale hscale jet haxis
  have hdirection : direction = ![slope, 0, 0] :=
    orthonormal_axial_slopeVector scale hscale jet haxis
  have hcovector : fluxWeight 1 scale hscale jet • jet.2.2.1 = direction := by
    simp [direction, slopeVector, gradient]
  have hdifference (row column : SpatialIndex) :
      difference row column = sum row column + parameter *
        (tangentHeight row * direction column + direction row * tangentHeight column) := by
    simp only [difference, differenceTensor, hcovector, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, sum, parameter, tangentHeight]
  have hsymmDifference (row column : SpatialIndex) :
      difference row column = difference column row := by
    rw [hdifference row column, hdifference column row]
    have hsum : sum row column = sum column row := hsymmetric row column
    rw [hsum]
    ring
  have hnormal : difference 0 0 = sum 0 0 + 2 * parameter * slope * tangentHeight 0 := by
    rw [hdifference]
    change _ + _ * (_ * slope + slope * _) = _
    ring
  have hdirectionFirst : direction 1 = 0 := by
    rw [hdirection]
    rfl
  have hdirectionSecond : direction 2 = 0 := by
    rw [hdirection]
    rfl
  have hfirst : difference 0 1 = sum 0 1 + parameter * slope * tangentHeight 1 := by
    rw [hdifference, hdirectionFirst]
    change _ + _ * (_ * 0 + slope * _) = _
    ring
  have hsecond : difference 0 2 = sum 0 2 + parameter * slope * tangentHeight 2 := by
    rw [hdifference, hdirectionSecond]
    change _ + _ * (_ * 0 + slope * _) = _
    ring
  have htangential (row column : SpatialIndex) (hrow : direction row = 0)
      (hcolumn : direction column = 0) : difference row column = sum row column := by
    rw [hdifference, hrow, hcolumn]
    ring
  have htransverseTrace : transverseTrace difference = transverseTrace sum := by
    simp only [transverseTrace, htangential 1 1 hdirectionFirst hdirectionFirst,
      htangential 2 2 hdirectionSecond hdirectionSecond]
  have htransverseSquare : transverseTraceFreeSquare difference = transverseTraceFreeSquare sum := by
    simp only [transverseTraceFreeSquare, htangential 1 1 hdirectionFirst hdirectionFirst,
      htangential 2 2 hdirectionSecond hdirectionSecond, htangential 1 2 hdirectionFirst hdirectionSecond]
  have hheightPair : direction ⬝ᵥ tangentHeight = slope * tangentHeight 0 := by
    rw [hdirection]
    simp [dotProduct, Fin.sum_univ_three]
  have hheightSquare : tangentHeight ⬝ᵥ tangentHeight =
      tangentHeight 0 ^ 2 + tangentHeight 1 ^ 2 + tangentHeight 2 ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three, pow_two]
  have hweightTrace : tensorPairing sum direction direction = sum 0 0 * slope ^ 2 := by
    rw [hdirection]
    simp [tensorPairing, Fin.sum_univ_three, pow_two, mul_assoc]
  have hheightDifference : tensorPairing difference direction tangentHeight =
      slope * (difference 0 0 * tangentHeight 0 + difference 0 1 * tangentHeight 1 +
        difference 0 2 * tangentHeight 2) := by
    rw [hdirection]
    simp [tensorPairing, Fin.sum_univ_three]
    ring
  have htracePart : trace + ((parameter + 4) / response 1 scale hscale jet) *
      tensorPairing sum direction direction = transverseTrace sum + sum 0 0 := by
    rw [hweightTrace, ← mul_left_comm (sum 0 0), hprojection, htrace]
    ring
  have hexpansion : quadratic 1 tensor scale hscale jet =
      axialProfileEnergy parameter slope (transverseTrace sum) (transverseTraceFreeSquare sum)
        (sum 0 1) (sum 0 2) (sum 0 0) trace (tangentHeight 0) (tangentHeight 1) (tangentHeight 2) := by
    unfold quadratic
    dsimp only
    rw [Matrix.one_mulVec, hcovector]
    change (tensorNormSq 1 difference - tensorTrace 1 difference ^ 2) / 2 +
        2 * (tensorPairing difference direction tangentHeight -
          tensorTrace 1 difference * (direction ⬝ᵥ tangentHeight)) +
        4 * (parameter + 1) * (tangentHeight ⬝ᵥ tangentHeight - (direction ⬝ᵥ tangentHeight) ^ 2) +
        trace * (trace + ((parameter + 4) / response 1 scale hscale jet) *
          tensorPairing sum direction direction +
          2 * (parameter + 1) * (direction ⬝ᵥ tangentHeight)) = _
    rw [tensorNormSq_one_axial difference hsymmDifference, tensorTrace_one_axial difference,
      htransverseSquare, htransverseTrace, hheightPair, hheightSquare, hheightDifference,
      htracePart, hnormal, hfirst, hsecond]
    rfl
  rw [hexpansion]
  have htransverse : transverseTrace sum = trace - axialWeight parameter reciprocal * sum 0 0 := by
    linarith only [htrace]
  rw [htransverse]
  exact axialProfileEnergy_eq_completed_squares parameter reciprocal slope (transverseTraceFreeSquare sum)
    (sum 0 1) (sum 0 2) (sum 0 0) trace (tangentHeight 0) (tangentHeight 1) (tangentHeight 2)
    hparameter hslope

theorem orthonormal_axial_quadratic_controls_height
    (tensor : CovariantTensor) (scale : ℝ) (hscale : 0 < scale) (jet : Input)
    (haxis : ∀ index ≠ (0 : SpatialIndex), jet.2.2.1 index = 0)
    (htensor : ∀ row column, tensor row column = tensor column row)
    (hhessian : ∀ row column, jet.2.2.2 row column = jet.2.2.2 column row) :
    let reciprocal := (denominator 1 scale hscale jet)⁻¹
    let tangentHeight := heightCovector 1 scale hscale jet
    2 * (reciprocal * (tangentHeight 0) ^ 2 + (tangentHeight 1) ^ 2 + (tangentHeight 2) ^ 2) ≤
      quadratic 1 tensor scale hscale jet := by
  dsimp only
  rw [orthonormal_axial_quadratic_eq_completed_squares tensor scale hscale jet haxis
    (sumTensor_symmetric 1 tensor scale hscale jet htensor hhessian)]
  apply profileEnergySquares_controls_height
  · exact (profileSlope_bounds hscale.le _).1
  · exact inv_pos.mpr (denominator_pos 1 scale hscale jet)
  · unfold transverseTraceFreeSquare
    positivity
  · exact orthonormal_axial_slope_square scale hscale jet haxis

end JSPPenrose.FixedProfileJet
