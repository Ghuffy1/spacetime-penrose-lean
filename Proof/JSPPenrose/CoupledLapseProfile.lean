module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith

/-!
The bounded smooth lapse used by the coupled equation. Its logarithmic
derivative is the explicit transition profile, equal to the scale on the
negative half-line and zero above the reciprocal scale.
-/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open MeasureTheory Set
open scoped ContDiff Interval

def profileSlope (scale height : ℝ) : ℝ :=
  scale * (1 - Real.smoothTransition (scale * height))

def profilePrimitive (scale height : ℝ) : ℝ :=
  ∫ parameter in (0 : ℝ)..height, profileSlope scale parameter

def profileLapse (scale height : ℝ) : ℝ :=
  Real.exp (profilePrimitive scale height)

theorem profileSlope_contDiff (scale : ℝ) : ContDiff ℝ ∞ (profileSlope scale) := by
  exact contDiff_const.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)))

theorem profileSlope_bounds {scale : ℝ} (hscale : 0 ≤ scale) (height : ℝ) :
    0 ≤ profileSlope scale height ∧ profileSlope scale height ≤ scale := by
  have hlower := Real.smoothTransition.nonneg (scale * height)
  have hupper := Real.smoothTransition.le_one (scale * height)
  unfold profileSlope
  constructor <;> nlinarith

theorem profileSlope_of_nonpos {scale : ℝ} (hscale : 0 ≤ scale)
    {height : ℝ} (hheight : height ≤ 0) : profileSlope scale height = scale := by
  rw [profileSlope, Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hscale hheight)]
  ring

theorem profileSlope_of_one_le {scale height : ℝ} (hheight : 1 ≤ scale * height) :
    profileSlope scale height = 0 := by
  rw [profileSlope, Real.smoothTransition.one_of_one_le hheight]
  ring

theorem profilePrimitive_hasDerivAt (scale height : ℝ) :
    HasDerivAt (profilePrimitive scale) (profileSlope scale height) height := by
  have hcontinuous := (profileSlope_contDiff scale).continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hcontinuous.intervalIntegrable 0 height)
    hcontinuous.aestronglyMeasurable.stronglyMeasurableAtFilter hcontinuous.continuousAt

theorem profilePrimitive_contDiff (scale : ℝ) : ContDiff ℝ ∞ (profilePrimitive scale) := by
  have hderiv : deriv (profilePrimitive scale) = profileSlope scale :=
    funext fun height => (profilePrimitive_hasDerivAt scale height).deriv
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun height => (profilePrimitive_hasDerivAt scale height).differentiableAt, ?_⟩
  rw [hderiv]
  exact profileSlope_contDiff scale

theorem profileLapse_contDiff (scale : ℝ) : ContDiff ℝ ∞ (profileLapse scale) :=
  (profilePrimitive_contDiff scale).exp

theorem profileLapse_pos (scale height : ℝ) : 0 < profileLapse scale height :=
  Real.exp_pos _

theorem profileLapse_hasDerivAt (scale height : ℝ) :
    HasDerivAt (profileLapse scale)
      (profileLapse scale height * profileSlope scale height) height :=
  (profilePrimitive_hasDerivAt scale height).exp

theorem profileLapse_monotone {scale : ℝ} (hscale : 0 ≤ scale) :
    Monotone (profileLapse scale) := by
  apply monotone_of_deriv_nonneg
    (fun height => (profileLapse_hasDerivAt scale height).differentiableAt)
  intro height
  rw [(profileLapse_hasDerivAt scale height).deriv]
  exact mul_nonneg (profileLapse_pos scale height).le (profileSlope_bounds hscale height).1

theorem profileLapse_zero (scale : ℝ) : profileLapse scale 0 = 1 := by
  simp [profileLapse, profilePrimitive]

theorem profileLapse_of_nonpos {scale : ℝ} (hscale : 0 ≤ scale)
    {height : ℝ} (hheight : height ≤ 0) :
    profileLapse scale height = Real.exp (scale * height) := by
  have hequal : profilePrimitive scale height = scale * height := by
    change (∫ parameter in (0 : ℝ)..height, profileSlope scale parameter) = _
    rw [intervalIntegral.integral_congr (μ := volume) (g := fun _ => scale) ?_]
    · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    · intro parameter hparameter
      rw [uIcc_of_ge hheight] at hparameter
      exact profileSlope_of_nonpos hscale hparameter.2
  change Real.exp (profilePrimitive scale height) = _
  rw [hequal]

theorem profileLapse_constant_above {scale : ℝ} (hscale : 0 < scale)
    {height : ℝ} (hheight : scale⁻¹ ≤ height) :
    profileLapse scale height = profileLapse scale scale⁻¹ := by
  have hzero : (∫ parameter in scale⁻¹..height, profileSlope scale parameter) = 0 := by
    rw [intervalIntegral.integral_congr (μ := volume) (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
    intro parameter hparameter
    rw [uIcc_of_le hheight] at hparameter
    apply profileSlope_of_one_le
    have hbound := mul_le_mul_of_nonneg_left hparameter.1 hscale.le
    simpa only [mul_inv_cancel₀ hscale.ne'] using hbound
  have hcontinuous := (profileSlope_contDiff scale).continuous
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcontinuous.intervalIntegrable 0 scale⁻¹) (hcontinuous.intervalIntegrable scale⁻¹ height)
  rw [hzero] at hsplit
  change profilePrimitive scale scale⁻¹ + 0 = profilePrimitive scale height at hsplit
  change Real.exp (profilePrimitive scale height) = Real.exp (profilePrimitive scale scale⁻¹)
  rw [← hsplit, add_zero]

theorem profileLapse_le_exp_one {scale : ℝ} (hscale : 0 < scale) (height : ℝ) :
    profileLapse scale height ≤ Real.exp 1 := by
  have hprimitiveBound : profilePrimitive scale scale⁻¹ ≤ 1 := by
    have hcontinuous := (profileSlope_contDiff scale).continuous
    have hbound := intervalIntegral.integral_mono_on (μ := volume) (inv_nonneg.mpr hscale.le)
      (hcontinuous.intervalIntegrable 0 scale⁻¹)
      ((continuous_const : Continuous (fun _ : ℝ => scale)).intervalIntegrable 0 scale⁻¹)
      (fun parameter _ => (profileSlope_bounds hscale.le parameter).2)
    simpa only [profilePrimitive, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, inv_mul_cancel₀ hscale.ne'] using hbound
  have hmax : profileLapse scale height ≤ profileLapse scale scale⁻¹ := by
    by_cases hheight : height ≤ scale⁻¹
    · exact profileLapse_monotone hscale.le hheight
    · rw [profileLapse_constant_above hscale (le_of_lt (lt_of_not_ge hheight))]
  exact hmax.trans (Real.exp_le_exp.mpr hprimitiveBound)

end

end JSPPenrose.CoupledWarp
