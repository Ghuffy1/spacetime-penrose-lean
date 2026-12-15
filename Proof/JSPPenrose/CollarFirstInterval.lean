module

public import JSPPenrose.CollarRamp

/-!
The concrete initial collar coefficient and normal correction. The correction
switches on after the coefficient reaches a positive half interpolation, and
the ramp derivative covers the whole switching interval.
-/

@[expose] public section

namespace JSPPenrose.CollarConstraint

noncomputable section

open Filter Set
open scoped Topology ContDiff

def initialCoefficient (initial terminal length time : ℝ) : ℝ :=
  initial + ramp (time / length) * (terminal - initial)

def initialCorrection (height length time : ℝ) : ℝ :=
  height * Real.smoothTransition (4 * time / length - 2)

theorem initialCoefficient_smooth (initial terminal length : ℝ) :
    ContDiff ℝ ∞ (initialCoefficient initial terminal length) :=
  contDiff_const.add ((ramp_smooth.comp (contDiff_id.div_const length)).mul contDiff_const)

theorem initialCorrection_smooth (height length : ℝ) :
    ContDiff ℝ ∞ (initialCorrection height length) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const length).sub contDiff_const))

theorem initialCoefficient_hasDerivAt (initial terminal length time : ℝ) :
    HasDerivAt (initialCoefficient initial terminal length)
      (rampNormalization⁻¹ * rampWeight (time / length) * length⁻¹ * (terminal - initial)) time := by
  have h := ((ramp_hasDerivAt (time / length)).comp time ((hasDerivAt_id time).div_const length)).mul_const
    (terminal - initial)
  simpa +instances only [initialCoefficient, Function.comp_apply, id_eq, one_div] using!
    HasDerivAt.const_add initial h

theorem initialCoefficient_deriv (initial terminal length time : ℝ) :
    deriv (initialCoefficient initial terminal length) time =
      deriv ramp (time / length) / length * (terminal - initial) := by
  rw [(initialCoefficient_hasDerivAt initial terminal length time).deriv, ramp_deriv]
  ring

theorem initialCoefficient_zero (initial terminal length : ℝ) :
    initialCoefficient initial terminal length 0 = initial := by
  simp only [initialCoefficient, zero_div, ramp_zero, zero_mul, add_zero]

theorem initialCoefficient_range (initial terminal length time : ℝ)
    (hlength : 0 < length) (htime : 0 ≤ time) (hincrease : initial ≤ terminal) :
    initial ≤ initialCoefficient initial terminal length time ∧
      initialCoefficient initial terminal length time ≤ terminal := by
  have hratio : 0 ≤ time / length := div_nonneg htime hlength.le
  have hrampLower := ramp_nonneg hratio
  have hrampUpper := ramp_le_one hratio
  have hnonnegative := mul_nonneg hrampLower (sub_nonneg.mpr hincrease)
  have hbounded := mul_le_mul_of_nonneg_right hrampUpper (sub_nonneg.mpr hincrease)
  unfold initialCoefficient
  constructor <;> linarith only [hnonnegative, hbounded]

theorem initialCoefficient_terminal (initial terminal length time : ℝ)
    (hlength : 0 < length) (htime : length ≤ time) :
    initialCoefficient initial terminal length time = terminal := by
  have hratio : 1 ≤ time / length := (le_div_iff₀ hlength).mpr (by simpa only [one_mul] using htime)
  rw [initialCoefficient, ramp_eq_one hratio]
  ring

theorem initialCoefficient_deriv_nonneg (initial terminal length time : ℝ)
    (hlength : 0 < length) (hincrease : initial ≤ terminal) :
    0 ≤ deriv (initialCoefficient initial terminal length) time := by
  rw [initialCoefficient_deriv]
  have hramp : 0 ≤ deriv ramp (time / length) := by
    rw [ramp_deriv]
    exact mul_nonneg (inv_nonneg.mpr rampNormalization_pos.le) (rampWeight_nonneg _)
  exact mul_nonneg (div_nonneg hramp hlength.le) (sub_nonneg.mpr hincrease)

theorem initialCoefficient_after_half (initial terminal length time : ℝ)
    (hlength : 0 < length) (hhalf : length / 2 ≤ time)
    (hincrease : initial ≤ terminal) (haverage : 1 ≤ (terminal + initial) / 2) :
    1 ≤ initialCoefficient initial terminal length time := by
  have hratio : 1 / 2 ≤ time / length := (le_div_iff₀ hlength).mpr (by linarith only [hhalf])
  have h := mul_le_mul_of_nonneg_right (ramp_half_le hratio) (sub_nonneg.mpr hincrease)
  unfold initialCoefficient
  linarith only [h, haverage]

theorem initialCorrection_zero_before_half (height length time : ℝ)
    (hlength : 0 < length) (htime : time ≤ length / 2) :
    initialCorrection height length time = 0 := by
  have hratio : time / length ≤ 1 / 2 := (div_le_iff₀ hlength).mpr (by linarith only [htime])
  have hargument : 4 * time / length - 2 ≤ 0 := by
    rw [mul_div_assoc]
    linarith only [hratio]
  rw [initialCorrection, Real.smoothTransition.zero_of_nonpos hargument, mul_zero]

theorem initialCorrection_height_after_three_quarters (height length time : ℝ)
    (hlength : 0 < length) (htime : 3 * length / 4 ≤ time) :
    initialCorrection height length time = height := by
  have hratio : 3 / 4 ≤ time / length := (le_div_iff₀ hlength).mpr (by linarith only [htime])
  have hargument : 1 ≤ 4 * time / length - 2 := by
    rw [mul_div_assoc]
    linarith only [hratio]
  rw [initialCorrection, Real.smoothTransition.one_of_one_le hargument, mul_one]

theorem initialCoefficient_initialCorrection_lower_bound
    (initial terminal height length time : ℝ)
    (hheight : 0 ≤ height) (hlength : 0 < length) (hsmall : height * length ≤ 1)
    (hincrease : 1 ≤ terminal - initial) (haverage : 1 ≤ (terminal + initial) / 2) :
    height ≤ deriv (initialCoefficient initial terminal length) time +
      initialCorrection height length time * initialCoefficient initial terminal length time := by
  have horder : initial ≤ terminal := by linarith only [hincrease]
  have hcorrectionNonnegative : 0 ≤ initialCorrection height length time :=
    mul_nonneg hheight (Real.smoothTransition.nonneg _)
  by_cases hearly : time ≤ 3 * length / 4
  · have hratio : time / length ≤ 3 / 4 := (div_le_iff₀ hlength).mpr (by linarith only [hearly])
    have hderivative : 1 / length ≤ deriv ramp (time / length) / length :=
      div_le_div_of_nonneg_right (ramp_deriv_ge_one hratio) hlength.le
    have hheightDerivative : height ≤ deriv ramp (time / length) / length :=
      ((le_div_iff₀ hlength).mpr hsmall).trans hderivative
    have hcoefficientDerivative : height ≤ deriv (initialCoefficient initial terminal length) time := by
      rw [initialCoefficient_deriv]
      have hnonnegative := hheight.trans hheightDerivative
      have h := mul_le_mul_of_nonneg_left hincrease hnonnegative
      exact hheightDerivative.trans (by simpa only [mul_one] using h)
    have hproduct : 0 ≤ initialCorrection height length time *
        initialCoefficient initial terminal length time := by
      by_cases hbefore : time ≤ length / 2
      · rw [initialCorrection_zero_before_half height length time hlength hbefore, zero_mul]
      · exact mul_nonneg hcorrectionNonnegative
          (le_trans (by norm_num) (initialCoefficient_after_half initial terminal length time
            hlength (le_of_not_ge hbefore) horder haverage))
    exact hcoefficientDerivative.trans (le_add_of_nonneg_right hproduct)
  · have hafter : 3 * length / 4 ≤ time := le_of_not_ge hearly
    have hhalf : length / 2 ≤ time := by linarith only [hafter, hlength]
    rw [initialCorrection_height_after_three_quarters height length time hlength hafter]
    have hcoefficient := initialCoefficient_after_half initial terminal length time hlength hhalf horder haverage
    have hproduct := mul_le_mul_of_nonneg_left hcoefficient hheight
    have hderivative := initialCoefficient_deriv_nonneg initial terminal length time hlength horder
    nlinarith only [hproduct, hderivative]

end

end JSPPenrose.CollarConstraint
