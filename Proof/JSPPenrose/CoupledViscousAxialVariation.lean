module

public import JSPPenrose.CoupledAxialVariation
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
The viscosity-normalized axial coefficient has a spatial variation bound
uniform in nonnegative viscosity. The height is the actual implicit height.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Set
open scoped ContDiff Topology

def normSquareViscousAxialCoefficient (lapse : ℝ → ℝ)
    (height normSq viscosity : ℝ) : ℝ :=
  (normSquareFluxWeight lapse height normSq * normSquareAxialCoefficient lapse height normSq + viscosity) /
    (normSquareFluxWeight lapse height normSq + viscosity)

private theorem normSquare_axial_bounds (lapse : ℝ → ℝ)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height normSq : ℝ) (hnorm : 0 ≤ normSq) :
    0 < normSquareFluxWeight lapse height normSq ∧
      0 < normSquareAxialCoefficient lapse height normSq ∧
      normSquareAxialCoefficient lapse height normSq ≤ 1 := by
  let denominator := 1 + lapse height ^ 2 * normSq
  let response := normSquareResponse lapse height normSq
  have hdenominator : 1 ≤ denominator := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hnorm)
  have hdenominatorPositive : 0 < denominator := zero_lt_one.trans_le hdenominator
  have hfraction : 0 ≤ 1 - denominator⁻¹ :=
    sub_nonneg.mpr ((inv_le_one₀ hdenominatorPositive).mpr hdenominator)
  have hresponse : 4 ≤ response := by
    have hproduct := mul_nonneg (logarithmicSlope_nonneg lapse hpositive hmonotone height) hfraction
    change 4 ≤ 4 + logarithmicSlope lapse height * (1 - denominator⁻¹)
    linarith only [hproduct]
  have hresponsePositive : 0 < response := lt_of_lt_of_le (by norm_num) hresponse
  change 0 < lapse height / Real.sqrt denominator ∧
    0 < 4 / (denominator * response) ∧ 4 / (denominator * response) ≤ 1
  refine ⟨div_pos (hpositive height) (Real.sqrt_pos.mpr hdenominatorPositive),
    div_pos (by norm_num) (mul_pos hdenominatorPositive hresponsePositive), ?_⟩
  apply (div_le_one (mul_pos hdenominatorPositive hresponsePositive)).mpr
  exact hresponse.trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hdenominator hresponsePositive.le)

theorem normSquareViscousAxialCoefficient_zero_viscosity
    (lapse : ℝ → ℝ) (hpositive : ∀ height, 0 < lapse height)
    (height normSq : ℝ) (hnorm : 0 ≤ normSq) :
    normSquareViscousAxialCoefficient lapse height normSq 0 =
      normSquareAxialCoefficient lapse height normSq := by
  have hdenominator : 0 < 1 + lapse height ^ 2 * normSq := by positivity
  have hweight : normSquareFluxWeight lapse height normSq ≠ 0 :=
    (div_pos (hpositive height) (Real.sqrt_pos.mpr hdenominator)).ne'
  simp only [normSquareViscousAxialCoefficient, add_zero]
  field_simp [hweight]

theorem normSquareViscousAxialCoefficient_zero_norm
    (lapse : ℝ → ℝ) (hpositive : ∀ height, 0 < lapse height)
    (height viscosity : ℝ) (hviscosity : 0 ≤ viscosity) :
    normSquareViscousAxialCoefficient lapse height 0 viscosity = 1 := by
  have hdenominator : 0 < lapse height + viscosity := add_pos_of_pos_of_nonneg (hpositive height) hviscosity
  simp only [normSquareViscousAxialCoefficient, normSquareAxialCoefficient_zero, mul_one,
    normSquareFluxWeight, mul_zero, add_zero, Real.sqrt_one, div_one]
  exact div_self hdenominator.ne'

theorem normSquareViscousAxialCoefficient_bounds
    (lapse : ℝ → ℝ) (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height normSq viscosity : ℝ) (hnorm : 0 ≤ normSq) (hviscosity : 0 ≤ viscosity) :
    normSquareAxialCoefficient lapse height normSq ≤
        normSquareViscousAxialCoefficient lapse height normSq viscosity ∧
      normSquareViscousAxialCoefficient lapse height normSq viscosity ≤ 1 := by
  obtain ⟨hweight, haxial, haxialUpper⟩ := normSquare_axial_bounds lapse hpositive hmonotone height normSq hnorm
  have hdenominator := add_pos_of_pos_of_nonneg hweight hviscosity
  change normSquareAxialCoefficient lapse height normSq ≤
      (normSquareFluxWeight lapse height normSq * normSquareAxialCoefficient lapse height normSq + viscosity) /
        (normSquareFluxWeight lapse height normSq + viscosity) ∧
    (normSquareFluxWeight lapse height normSq * normSquareAxialCoefficient lapse height normSq + viscosity) /
        (normSquareFluxWeight lapse height normSq + viscosity) ≤ 1
  constructor
  · apply (le_div_iff₀ hdenominator).mpr
    have hproduct := mul_le_mul_of_nonneg_right haxialUpper hviscosity
    nlinarith only [hproduct]
  · apply (div_le_one hdenominator).mpr
    have hproduct := mul_le_mul_of_nonneg_left haxialUpper hweight.le
    linarith only [hproduct]

private theorem weighted_derivative_bound (weight axial viscosity logarithmicDerivative axialDerivative : ℝ)
    (hweight : 0 < weight) (haxial : 0 ≤ axial) (haxialUpper : axial ≤ 1)
    (hviscosity : 0 ≤ viscosity) :
    |weight / (weight + viscosity) * axialDerivative +
      (weight / (weight + viscosity)) * (1 - weight / (weight + viscosity)) *
        (axial - 1) * logarithmicDerivative| ≤ |axialDerivative| + |logarithmicDerivative| := by
  let fraction := weight / (weight + viscosity)
  have hdenominator : 0 < weight + viscosity := add_pos_of_pos_of_nonneg hweight hviscosity
  have hfraction : 0 ≤ fraction := div_nonneg hweight.le hdenominator.le
  have hfractionUpper : fraction ≤ 1 := (div_le_one hdenominator).mpr (le_add_of_nonneg_right hviscosity)
  have hcomplement : 0 ≤ 1 - fraction := sub_nonneg.mpr hfractionUpper
  have hproduct : fraction * (1 - fraction) ≤ 1 := by
    have h := mul_le_mul hfractionUpper (sub_le_self 1 hfraction) hcomplement zero_le_one
    simpa only [one_mul] using h
  have hfactor : |fraction * (1 - fraction) * (axial - 1)| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hfraction, abs_of_nonneg hcomplement,
      abs_of_nonpos (sub_nonpos.mpr haxialUpper)]
    have h := mul_le_mul hproduct (sub_le_self 1 haxial)
      (sub_nonneg.mpr haxialUpper) zero_le_one
    simpa only [one_mul, neg_sub] using h
  have hfirst : |fraction * axialDerivative| ≤ |axialDerivative| := by
    rw [abs_mul, abs_of_nonneg hfraction]
    exact mul_le_of_le_one_left (abs_nonneg _) hfractionUpper
  have hsecond : |fraction * (1 - fraction) * (axial - 1) * logarithmicDerivative| ≤
      |logarithmicDerivative| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hfactor
  exact (abs_add_le _ _).trans (add_le_add hfirst hsecond)

private theorem hasDerivAt_weighted_axial
    (weight axial : ℝ → ℝ) (point logarithmicDerivative axialDerivative viscosity : ℝ)
    (hweightPositive : 0 < weight point) (hviscosity : 0 ≤ viscosity)
    (hweight : HasDerivAt weight (weight point * logarithmicDerivative) point)
    (haxial : HasDerivAt axial axialDerivative point) :
    HasDerivAt (fun other => (weight other * axial other + viscosity) / (weight other + viscosity))
      (weight point / (weight point + viscosity) * axialDerivative +
        (weight point / (weight point + viscosity)) * (1 - weight point / (weight point + viscosity)) *
          (axial point - 1) * logarithmicDerivative) point := by
  have hdenominator : 0 < weight point + viscosity := add_pos_of_pos_of_nonneg hweightPositive hviscosity
  have h := ((hweight.mul haxial).add_const viscosity).fun_div (hweight.add_const viscosity) hdenominator.ne'
  apply h.congr_deriv
  simp only [Pi.mul_apply]
  field_simp [hdenominator.ne']
  <;> ring

theorem exists_normSquareViscousAxial_derivative_bound
    (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (slopeBound derivativeBound : ℝ) (hslopeBound : 0 ≤ slopeBound)
    (hderivativeBound : 0 ≤ derivativeBound)
    (hslope : ∀ height, logarithmicSlope lapse height ≤ slopeBound)
    (hderivative : ∀ height, |deriv (logarithmicSlope lapse) height| ≤ derivativeBound) :
    ∃ constant : ℝ, 0 < constant ∧ ∀ viscosity : ℝ, 0 ≤ viscosity →
      ∀ height value normSq : ℝ → ℝ, ∀ point valueDerivative normDerivative : ℝ,
      HasDerivAt value valueDerivative point → HasDerivAt normSq normDerivative point →
      0 < normSq point →
      (∀ᶠ other in 𝓝 point, heightResidual lapse (normSq other) (height other) = value other) →
      DifferentiableAt ℝ (fun other => normSquareViscousAxialCoefficient lapse
        (height other) (normSq other) viscosity) point ∧
      |deriv (fun other => normSquareViscousAxialCoefficient lapse (height other) (normSq other) viscosity) point| ≤
        constant * (|valueDerivative| + |normDerivative| / normSq point) := by
  obtain ⟨axialBound, haxialBound, haxialEstimate⟩ := exists_normSquareAxial_derivative_bound
    lapse hlapse hpositive hmonotone slopeBound derivativeBound hslopeBound hderivativeBound hslope hderivative
  let logarithmicBound := slopeBound + (slopeBound + 4) / 8
  refine ⟨axialBound + logarithmicBound, by dsimp only [logarithmicBound]; positivity, ?_⟩
  intro viscosity hviscosity height value normSq point valueDerivative normDerivative hvalue hnorm hnormPositive hequation
  let weight : ℝ → ℝ := fun other => normSquareFluxWeight lapse (height other) (normSq other)
  let axial : ℝ → ℝ := fun other => normSquareAxialCoefficient lapse (height other) (normSq other)
  let slope := logarithmicSlope lapse (height point)
  let response := normSquareResponse lapse (height point) (normSq point)
  let ratio := (slope + 4) / (2 * response)
  let logarithmicDerivative := slope * axial point * valueDerivative - ratio * weight point ^ 2 * normDerivative
  obtain ⟨hweightPositive, haxialPositive, haxialUpper⟩ :=
    normSquare_axial_bounds lapse hpositive hmonotone (height point) (normSq point) hnormPositive.le
  have hnormNear : ∀ᶠ other in 𝓝 point, 0 ≤ normSq other := by
    filter_upwards [hnorm.continuousAt (lt_mem_nhds hnormPositive)] with other hother
    exact hother.le
  have hweightF := hasFDerivAt_fluxWeight_of_normSquare_equation lapse hlapse hpositive hmonotone
    height value normSq hvalue.differentiableAt hnorm.differentiableAt hnormNear hequation
  have hweight : HasDerivAt weight (weight point * logarithmicDerivative) point := by
    apply hweightF.hasDerivAt.congr_deriv
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, fderiv_apply_one_eq_deriv, hvalue.deriv, hnorm.deriv]
    change (slope * axial point * weight point) * valueDerivative -
      (ratio * weight point ^ 3) * normDerivative = weight point * logarithmicDerivative
    dsimp only [logarithmicDerivative]
    ring
  have haxialActual := hasDerivAt_normSquareAxialCoefficient lapse hlapse hpositive hmonotone
    height value normSq point valueDerivative normDerivative hvalue hnorm hnormPositive hequation
  have haxial : HasDerivAt axial (deriv axial point) point :=
    haxialActual.congr_deriv haxialActual.deriv.symm
  have hactual := hasDerivAt_weighted_axial weight axial point logarithmicDerivative (deriv axial point)
    viscosity hweightPositive hviscosity hweight haxial
  change HasDerivAt (fun other => normSquareViscousAxialCoefficient lapse (height other) (normSq other) viscosity)
    _ point at hactual
  refine ⟨hactual.differentiableAt, ?_⟩
  rw [hactual.deriv]
  have hsum := weighted_derivative_bound (weight point) (axial point) viscosity logarithmicDerivative
    (deriv axial point) hweightPositive haxialPositive.le haxialUpper hviscosity
  have hslopeNonnegative : 0 ≤ slope := logarithmicSlope_nonneg lapse hpositive hmonotone (height point)
  have hslopeUpper : slope ≤ slopeBound := hslope (height point)
  let denominator := 1 + lapse (height point) ^ 2 * normSq point
  have hdenominator : 1 ≤ denominator := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hnormPositive.le)
  have hdenominatorPositive : 0 < denominator := zero_lt_one.trans_le hdenominator
  have hfraction : 0 ≤ 1 - denominator⁻¹ :=
    sub_nonneg.mpr ((inv_le_one₀ hdenominatorPositive).mpr hdenominator)
  have hresponse : 4 ≤ response := by
    have hproduct := mul_nonneg hslopeNonnegative hfraction
    change 4 ≤ 4 + slope * (1 - denominator⁻¹)
    linarith only [hproduct]
  have hresponsePositive : 0 < response := lt_of_lt_of_le (by norm_num) hresponse
  have hratio : 0 ≤ ratio := by
    change 0 ≤ (slope + 4) / (2 * response)
    exact div_nonneg (by linarith only [hslopeNonnegative]) (mul_nonneg (by norm_num) hresponsePositive.le)
  have hratioUpper : ratio ≤ (slopeBound + 4) / 8 := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * response) (by norm_num : (0 : ℝ) < 8)).mpr
    have hproduct := mul_le_mul_of_nonneg_left hresponse
      (show 0 ≤ 2 * (slopeBound + 4) by positivity)
    nlinarith only [hproduct, hslopeUpper]
  have hweightSquare : weight point ^ 2 * normSq point ≤ 1 := by
    have hsquare := Real.sq_sqrt hdenominatorPositive.le
    change (lapse (height point) / Real.sqrt denominator) ^ 2 * normSq point ≤ 1
    rw [div_pow, hsquare, div_mul_eq_mul_div]
    apply (div_le_iff₀ hdenominatorPositive).mpr
    dsimp only [denominator]
    nlinarith
  have hratioWeight : ratio * (weight point ^ 2 * normSq point) ≤ (slopeBound + 4) / 8 :=
    (mul_le_of_le_one_right hratio hweightSquare).trans hratioUpper
  have hslopeAxial : 0 ≤ slope * axial point := mul_nonneg hslopeNonnegative haxialPositive.le
  have hslopeAxialUpper : slope * axial point ≤ slopeBound :=
    (mul_le_of_le_one_right hslopeNonnegative haxialUpper).trans hslopeUpper
  have hfirst : |slope * axial point * valueDerivative| ≤ slopeBound * |valueDerivative| := by
    rw [abs_mul, abs_of_nonneg hslopeAxial]
    exact mul_le_mul_of_nonneg_right hslopeAxialUpper (abs_nonneg _)
  have hsecond : |ratio * weight point ^ 2 * normDerivative| ≤
      ((slopeBound + 4) / 8) * (|normDerivative| / normSq point) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hratio (sq_nonneg _))]
    calc
      _ = (ratio * (weight point ^ 2 * normSq point)) * (|normDerivative| / normSq point) := by
        field_simp [hnormPositive.ne']
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hratioWeight (div_nonneg (abs_nonneg _) hnormPositive.le)
  have hlogarithmic : |logarithmicDerivative| ≤
      logarithmicBound * (|valueDerivative| + |normDerivative| / normSq point) := by
    have htriangle := (abs_sub _ _).trans (add_le_add hfirst hsecond)
    have hextraFirst := mul_nonneg (show 0 ≤ (slopeBound + 4) / 8 by positivity) (abs_nonneg valueDerivative)
    have hextraSecond := mul_nonneg hslopeBound (div_nonneg (abs_nonneg normDerivative) hnormPositive.le)
    dsimp only [logarithmicDerivative, logarithmicBound] at *
    nlinarith only [htriangle, hextraFirst, hextraSecond]
  have haxialEstimatePoint : |deriv axial point| ≤
      axialBound * (|valueDerivative| + |normDerivative| / normSq point) :=
    haxialEstimate height value normSq point valueDerivative normDerivative hvalue hnorm hnormPositive hequation
  exact hsum.trans (by nlinarith only [haxialEstimatePoint, hlogarithmic])

end

end JSPPenrose.CoupledWarp
