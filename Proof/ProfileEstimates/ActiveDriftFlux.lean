module

public import ProfileEstimates.DriftFreeScalarUpper

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open CoupledWarp ClosedFloorEstimates Matrix

/-- The drift contraction is the same axial form that acts on the gradient.
The tensor enters through its row in the slope direction. -/
theorem orthonormal_axial_drift_pairing (K : CovariantTensor) (scale : ℝ)
    (hscale : 0 < scale) (jet : Input) (s : ℝ)
    (haxis : ∀ i ≠ (0 : SpatialIndex), jet.2.2.1 i = 0) (X : CartesianPoint) :
    let d := (denominator 1 scale hscale jet)⁻¹
    let p := profileSlope scale (height 1 scale hscale jet)
    let a := slopeVector 1 scale hscale jet 0
    X ⬝ᵥ vectorLoad 1 K scale hscale s jet = max (1 - s) 0 * conformalWeight 1 scale hscale jet *
      (axialWeight p d * X 0 * (a * K 0 0) + X 1 * (a * K 0 1) + X 2 * (a * K 0 2)) := by
  let d := (denominator 1 scale hscale jet)⁻¹
  let p := profileSlope scale (height 1 scale hscale jet)
  let a := slopeVector 1 scale hscale jet 0
  let f₀ := jet.2.2.1 0
  have hw := orthonormal_axial_slopeVector scale hscale jet haxis
  change slopeVector 1 scale hscale jet = ![a, 0, 0] at hw
  have ha : a = fluxWeight 1 scale hscale jet * f₀ := by simp [a, slopeVector, gradient, f₀]
  have hc : correction 1 scale hscale jet * f₀ ^ 2 = 1 - axialWeight p d := by
    have h := orthonormal_axial_projection scale hscale jet haxis
    change _ * a ^ 2 = _ at h
    rw [ha, mul_pow] at h
    unfold correction
    rwa [mul_assoc]
  have hpair : tensorPairing K (slopeVector 1 scale hscale jet) (gradient 1 jet) = K 0 0 * a * f₀ := by
    rw [hw]
    simp [tensorPairing, gradient, Fin.sum_univ_three, haxis 1 (by decide), haxis 2 (by decide), f₀]
  have hcol (i : SpatialIndex) : (Kᵀ *ᵥ slopeVector 1 scale hscale jet) i = K 0 i * a := by
    rw [hw]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h0 : K 0 0 * a - correction 1 scale hscale jet * (K 0 0 * a * f₀) * f₀ =
      axialWeight p d * (a * K 0 0) := by
    calc
      _ = (1 - correction 1 scale hscale jet * f₀ ^ 2) * (a * K 0 0) := by ring
      _ = _ := by rw [hc]; ring
  simp only [vectorLoad, tensorDrift, one_mulVec, dotProduct, Fin.sum_univ_three,
    Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hcol, gradient, haxis 1 (by decide),
    haxis 2 (by decide), mul_zero, sub_zero]
  simp only [gradient, one_mulVec] at hpair
  rw [hpair]
  change _ + _ + _ = _ * (axialWeight p d * _ * (a * _) + _ * (a * _) + _ * (a * _))
  change X 0 * (_ * (K 0 0 * a - _ * (K 0 0 * a * f₀) * f₀)) + _ + _ = _
  rw [h0]
  ring

/-- In an active drift the testing loss is controlled by one eighth of the
squared tensor norm, retaining half of the principal gradient energy. -/
theorem orthonormal_test_flux_lower (K : CovariantTensor) (scale : ℝ)
    (hscale : 0 < scale) (jet : Input) (s : ℝ)
    (haxis : ∀ i ≠ (0 : SpatialIndex), jet.2.2.1 i = 0) (X : CartesianPoint) :
    let u := conformalWeight 1 scale hscale jet
    let driftScale := max (1 - s) 0
    let principal := tensorPairing (weightedTensor 1 1 scale hscale jet) X X
    principal / 2 - u * driftScale ^ 2 * tensorNormSq 1 K / 8 ≤
      principal + X ⬝ᵥ vectorLoad 1 K scale hscale s jet := by
  let d := (denominator 1 scale hscale jet)⁻¹
  let p := profileSlope scale (height 1 scale hscale jet)
  let χ := axialWeight p d
  let a := slopeVector 1 scale hscale jet 0
  let driftScale := max (1 - s) 0
  let u := conformalWeight 1 scale hscale jet
  have hsl : a ^ 2 = 1 - d := orthonormal_axial_slope_square scale hscale jet haxis
  have hd : 0 < d := inv_pos.mpr (denominator_pos 1 scale hscale jet)
  have hd1 : d ≤ 1 := by linarith only [hsl, sq_nonneg a]
  have hp : 0 ≤ p := (profileSlope_bounds hscale.le _).1
  have hχ : 0 ≤ χ := (axialWeight_pos hp hd hd1).le
  have hχ1 : χ ≤ 1 := axialWeight_le_one hp hd1
  have hu : 0 ≤ u := by
    dsimp only [u]
    rw [conformalWeight_eq_prescribed_exponential]
    exact mul_nonneg (profileLapse_pos _ _).le (Real.exp_pos _).le
  have hrow : K 0 0 ^ 2 + K 0 1 ^ 2 + K 0 2 ^ 2 ≤ tensorNormSq 1 K := by
    simp only [tensorNormSq_one, Fin.sum_univ_three]
    linarith only [sq_nonneg (K 1 0), sq_nonneg (K 1 1), sq_nonneg (K 1 2),
      sq_nonneg (K 2 0), sq_nonneg (K 2 1), sq_nonneg (K 2 2)]
  have hsmall : χ * (a * K 0 0) ^ 2 + (a * K 0 1) ^ 2 + (a * K 0 2) ^ 2 ≤ tensorNormSq 1 K := by
    have hfirst := mul_le_mul_of_nonneg_right hχ1 (sq_nonneg (a * K 0 0))
    have hsum := mul_le_mul_of_nonneg_right (show a ^ 2 ≤ 1 by linarith only [hd, hsl])
      (show 0 ≤ K 0 0 ^ 2 + K 0 1 ^ 2 + K 0 2 ^ 2 by positivity)
    nlinarith only [hfirst, hsum, hrow]
  have henergy : 0 ≤ 2 * (χ * X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) +
      driftScale * (χ * X 0 * (a * K 0 0) + X 1 * (a * K 0 1) + X 2 * (a * K 0 2)) +
      driftScale ^ 2 * tensorNormSq 1 K / 8 := by
    nlinarith only [mul_nonneg hχ (sq_nonneg (4 * X 0 + driftScale * (a * K 0 0))),
      sq_nonneg (4 * X 1 + driftScale * (a * K 0 1)), sq_nonneg (4 * X 2 + driftScale * (a * K 0 2)),
      mul_le_mul_of_nonneg_left hsmall (sq_nonneg driftScale)]
  dsimp only
  rw [orthonormal_axial_weighted_principal_pairing scale hscale jet haxis,
    orthonormal_axial_drift_pairing K scale hscale jet s haxis]
  change 4 * u * (χ * X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) / 2 - u * driftScale ^ 2 * _ / 8 ≤
    4 * u * (χ * X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) + driftScale * u *
      (χ * X 0 * (a * K 0 0) + X 1 * (a * K 0 1) + X 2 * (a * K 0 2))
  nlinarith only [mul_nonneg hu henergy]

end JSPPenrose.FixedProfileJet
