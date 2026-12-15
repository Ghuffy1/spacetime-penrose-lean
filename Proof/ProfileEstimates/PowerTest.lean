module

public import ProfileEstimates.GraphCurvature

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Matrix CoupledWarp ClosedFloorEstimates Set

def axialPair (χ : ℝ) (X Y : CartesianPoint) : ℝ := χ * X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2

/-- Mixed contraction of the actual weighted principal, allowing the
cutoff and the height differential to differ from the prescribed gradient. -/
theorem weighted_principal_mixed (scale : ℝ) (hs : 0 < scale) (j : Input)
    (ha : ∀ i ≠ (0 : SpatialIndex), j.2.2.1 i = 0) (X Y : CartesianPoint) :
    let χ := axialWeight (profileSlope scale (height 1 scale hs j)) (denominator 1 scale hs j)⁻¹
    tensorPairing (weightedTensor 1 1 scale hs j) X Y = 4 * conformalWeight 1 scale hs j * axialPair χ X Y := by
  intro χ
  let f₀ := j.2.2.1 0
  have hproj := orthonormal_axial_projection scale hs j ha
  have hsl : slopeVector 1 scale hs j 0 = fluxWeight 1 scale hs j * f₀ := by simp [slopeVector, gradient, f₀]
  dsimp only at hproj
  rw [hsl, mul_pow] at hproj
  have hc : 1 - correction 1 scale hs j * (f₀ * f₀) = χ := by
    change 1 - ((_ / _ * _) * (f₀ * f₀)) = _
    rw [← pow_two, mul_assoc]
    linarith only [hproj]
  unfold weightedTensor tensorPairing axialPair
  simp only [Fin.sum_univ_three, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    ha 1 (by decide), ha 2 (by decide), mul_zero, zero_mul, sub_zero, Matrix.one_apply]
  norm_num
  change 4 * _ * (1 - correction 1 scale hs j * (f₀ * f₀)) * _ * _ + _ + _ = _
  rw [hc]
  ring

/-- The cutoff and the two scalar fields determine the value of the test. -/
def profilePowerTest (scale k η z t : ℝ) : ℝ :=
  η ^ 2 * Real.exp (2 * k * z) / (Real.exp (2 * t) * profileLapse scale t)

/-- The differential of the test, with its positive exponential factor removed. -/
def powerTestCovector (k η p : ℝ) (dη dz dt : CartesianPoint) : CartesianPoint :=
  fun i => 2 * η * dη i + η ^ 2 * (2 * k * dz i - (p + 2) * dt i)

/-- Chain rule for the weight in the nonlinear test in every direction. -/
theorem hasDerivAt_profilePowerTest (scale k : ℝ) {η z t : ℝ → ℝ} {u η' z' t' : ℝ}
    (hη : HasDerivAt η η' u) (hz : HasDerivAt z z' u) (ht : HasDerivAt t t' u) :
    HasDerivAt (fun v => profilePowerTest scale k (η v) (z v) (t v))
      (Real.exp (2 * k * z u) / (Real.exp (2 * t u) * profileLapse scale (t u)) *
        (2 * η u * η' + η u ^ 2 * (2 * k * z' - (profileSlope scale (t u) + 2) * t'))) u := by
  have hl := (profileLapse_hasDerivAt scale (t u)).comp u ht
  have hL := ((ht.const_mul 2).exp).mul hl
  have hden : Real.exp (2 * t u) * profileLapse scale (t u) ≠ 0 :=
    (mul_pos (Real.exp_pos _) (profileLapse_pos _ _)).ne'
  have h := ((hη.pow 2).mul ((hz.const_mul (2 * k)).exp)).div hL hden
  convert h using 1
  · rfl
  · simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply, Nat.cast_ofNat,
      Nat.reduceSub, pow_one]
    field_simp [hden, (Real.exp_pos (2 * t u)).ne', (profileLapse_pos scale (t u)).ne']
    ring

/-- Scalar work in the canonical weak equation with the nonlinear test.
Only the common positive exponential factor is divided out here. -/
def powerTestFlux (scale : ℝ) (hs : 0 < scale) (j : Input) (K : CovariantTensor)
    (s k η : ℝ) (dη : CartesianPoint) : ℝ :=
  let A := powerTestCovector k η (profileSlope scale (height 1 scale hs j)) dη j.2.1 (heightCovector 1 scale hs j)
  (tensorPairing (weightedTensor 1 1 scale hs j) A j.2.1 + A ⬝ᵥ vectorLoad 1 K scale hs s j) /
    conformalWeight 1 scale hs j

private theorem one_direction_power (k y g h b : ℝ) (hk : 1 ≤ k) :
    2 * k ^ 2 * y ^ 2 ≤ k * ((2 * k * y + 2 * g - h) * (4 * y + b)) +
      17 * k * g ^ 2 + 5 * h ^ 2 + 3 * k ^ 2 * b ^ 2 := by
  have hk₀ : 0 ≤ k := by linarith only [hk]
  nlinarith only [sq_nonneg (k * (y + b)), sq_nonneg (k * y + 4 * g), sq_nonneg (k * y - 2 * h),
    mul_nonneg hk₀ (sq_nonneg (g + b)), sq_nonneg (h - k * b / 2), sq_nonneg (k * y),
    mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg g), mul_nonneg (mul_nonneg hk₀ (sub_nonneg.mpr hk)) (sq_nonneg b),
    sq_nonneg (k * b)]

/-- Power-test energy on the active interval, using the canonical flux and
quadratic. The tensor charge and the cutoff are explicit. -/
theorem active_power_flux_estimate (scale δ : ℝ) (hs : 0 < scale) (hδ : 0 < δ)
    (K : CovariantTensor) (j : Input) (s k η : ℝ) (dη : CartesianPoint)
    (hpath : s ∈ Icc (0 : ℝ) 1) (hk : 1 ≤ k) (hlarge : 5 * (scale + 2) ^ 2 ≤ k * δ)
    (ha : ∀ i ≠ (0 : SpatialIndex), j.2.2.1 i = 0)
    (hK : ∀ i m, K i m = K m i) (hH : ∀ i m, j.2.2.2 i m = j.2.2.2 m i) :
    let χ := axialWeight (profileSlope scale (height 1 scale hs j)) (denominator 1 scale hs j)⁻¹
    2 * k * η ^ 2 * axialPair χ j.2.1 j.2.1 ≤ powerTestFlux scale hs j K s k η dη +
      17 * axialPair 1 dη dη + δ / 2 * η ^ 2 * quadratic 1 K scale hs j +
      3 * k * η ^ 2 * tensorNormSq 1 K := by
  intro χ
  let p := profileSlope scale (height 1 scale hs j)
  let d := (denominator 1 scale hs j)⁻¹
  let z := j.2.1
  let t := heightCovector 1 scale hs j
  let a := slopeVector 1 scale hs j 0
  let m := max (1 - s) 0
  let B : CartesianPoint := fun i => (m * a) * K 0 i
  let W := powerTestCovector k η p dη z t
  let u := conformalWeight 1 scale hs j
  let Q := quadratic 1 K scale hs j
  have hu : 0 < u := mul_pos (mul_pos (Real.exp_pos _) (profileLapse_pos _ _)) (Real.sqrt_pos.mpr (denominator_pos _ _ _ _))
  have hd : 0 < d := inv_pos.mpr (denominator_pos _ _ _ _)
  have hv : a ^ 2 = 1 - d := orthonormal_axial_slope_square scale hs j ha
  have hd₁ : d ≤ 1 := by linarith only [hv, sq_nonneg a]
  have hp : 0 ≤ p := (profileSlope_bounds hs.le _).1
  have hp' : p ≤ scale := (profileSlope_bounds hs.le _).2
  have hχ : 0 ≤ χ := (axialWeight_pos hp hd hd₁).le
  have hχ₁ : χ ≤ 1 := axialWeight_le_one hp hd₁
  have hχd : χ ≤ d := axialWeight_le_self hp hd.le hd₁
  have hflux : powerTestFlux scale hs j K s k η dη = axialPair χ W (fun i => 4 * z i + B i) := by
    change (tensorPairing (weightedTensor 1 1 scale hs j) W z + W ⬝ᵥ vectorLoad 1 K scale hs s j) / u = _
    rw [weighted_principal_mixed _ _ _ ha, orthonormal_axial_drift_pairing _ _ _ _ _ ha]
    apply (div_eq_iff hu.ne').2
    change 4 * u * axialPair χ W z + m * u * (χ * W 0 * (a * K 0 0) + W 1 * (a * K 0 1) + W 2 * (a * K 0 2)) = _
    dsimp only [axialPair, B]
    ring
  have hm : 0 ≤ m := le_max_right _ _
  have hm' : m ≤ 1 := max_le (by linarith only [hpath.1]) zero_le_one
  have hma : (m * a) ^ 2 ≤ 1 := by
    rw [mul_pow]
    have hm2 : m ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hm hm' 2
    nlinarith only [hv, hd, mul_le_mul_of_nonneg_right hm2 (sq_nonneg a)]
  have hB : axialPair χ B B ≤ tensorNormSq 1 K := by
    have hrow : (K 0 0)^2 + (K 0 1)^2 + (K 0 2)^2 ≤ tensorNormSq 1 K := by
      rw [tensorNormSq_one]
      simp only [Fin.sum_univ_three]
      linarith only [sq_nonneg (K 1 0),sq_nonneg (K 1 1),sq_nonneg (K 1 2),sq_nonneg (K 2 0),sq_nonneg (K 2 1),sq_nonneg (K 2 2)]
    dsimp only [axialPair, B]
    nlinarith only [hrow, mul_le_mul_of_nonneg_right hχ₁ (sq_nonneg ((m * a) * K 0 0)),
      mul_le_mul_of_nonneg_right hma (by positivity : 0 ≤ (K 0 0)^2 + (K 0 1)^2 + (K 0 2)^2)]
  have hg : axialPair χ dη dη ≤ axialPair 1 dη dη := by
    dsimp only [axialPair]; nlinarith only [mul_le_mul_of_nonneg_right hχ₁ (sq_nonneg (dη 0))]
  have ht : 2 * axialPair χ t t ≤ Q := by
    have h := orthonormal_axial_quadratic_controls_height K scale hs j ha hK hH
    change 2 * (d * (t 0)^2 + (t 1)^2 + (t 2)^2) ≤ Q at h
    dsimp only [axialPair]; nlinarith only [h, mul_le_mul_of_nonneg_right hχd (sq_nonneg (t 0))]
  have ht₀ : 0 ≤ axialPair χ t t := by
    dsimp only [axialPair]
    nlinarith only [mul_nonneg hχ (sq_nonneg (t 0)), sq_nonneg (t 1), sq_nonneg (t 2)]
  have hcoef : 5 * (p + 2)^2 ≤ k * δ := by
    have hh := pow_le_pow_left₀ (by linarith only [hp] : 0 ≤ p + 2) (by linarith only [hp'] : p + 2 ≤ scale + 2) 2
    linarith only [hh, hlarge]
  have hk₀ : 0 < k := by linarith only [hk]
  have hdiff (i : SpatialIndex) := one_direction_power k (η * z i) (dη i) (η * (p+2) * t i) (η * B i) hk
  have hsum : 2 * k ^ 2 * η ^ 2 * axialPair χ z z ≤
      k * powerTestFlux scale hs j K s k η dη + 17 * k * axialPair χ dη dη +
      5 * η ^ 2 * (p+2)^2 * axialPair χ t t + 3 * k ^ 2 * η ^ 2 * axialPair χ B B := by
    rw [hflux]
    dsimp only [axialPair, W, powerTestCovector]
    linarith only [mul_le_mul_of_nonneg_left (hdiff 0) hχ, hdiff 1, hdiff 2]
  apply (mul_le_mul_iff_right₀ hk₀).mp
  change k * (2 * k * η ^ 2 * axialPair χ z z) ≤ k * (_ + _ + _ + _)
  nlinarith only [hsum, mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 17 * k),
    mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 3 * k ^ 2 * η ^ 2),
    mul_le_mul_of_nonneg_right hcoef (mul_nonneg (sq_nonneg η) ht₀),
    mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ k * δ * η ^ 2 / 2)]

end JSPPenrose.FixedProfileJet

