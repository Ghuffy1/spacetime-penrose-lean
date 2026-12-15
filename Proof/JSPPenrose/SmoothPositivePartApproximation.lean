module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
Smooth one-sided approximations of a positive-part truncation. Every
approximation vanishes below its level, its derivative lies between zero
and one, and its uniform error is at most the transition width.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace JSPPenrose.SmoothPositivePartApproximation

def slope (level width value : ℝ) : ℝ :=
  Real.smoothTransition ((value - level) / width)

def approximation (level width value : ℝ) : ℝ :=
  ∫ point in level..value, slope level width point

theorem slope_contDiff (level width : ℝ) : ContDiff ℝ ∞ (slope level width) := by
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const width)

theorem approximation_hasDerivAt (level width value : ℝ) :
    HasDerivAt (approximation level width) (slope level width value) value := by
  let hcontinuous := (slope_contDiff level width).continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hcontinuous.intervalIntegrable level value)
    (hcontinuous.stronglyMeasurableAtFilter volume (𝓝 value)) hcontinuous.continuousAt

theorem approximation_deriv (level width : ℝ) :
    deriv (approximation level width) = slope level width := by
  funext value
  exact (approximation_hasDerivAt level width value).deriv

theorem approximation_contDiff (level width : ℝ) :
    ContDiff ℝ ∞ (approximation level width) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun value => (approximation_hasDerivAt level width value).differentiableAt, ?_⟩
  rw [approximation_deriv]
  exact slope_contDiff level width

theorem slope_nonneg (level width value : ℝ) : 0 ≤ slope level width value :=
  Real.smoothTransition.nonneg _

theorem slope_le_one (level width value : ℝ) : slope level width value ≤ 1 :=
  Real.smoothTransition.le_one _

theorem slope_zero_of_le {level width value : ℝ} (hwidth : 0 < width) (hvalue : value ≤ level) :
    slope level width value = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hvalue) hwidth.le)

theorem slope_one_of_add_le {level width value : ℝ}
    (hwidth : 0 < width) (hvalue : level + width ≤ value) :
    slope level width value = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ hwidth).mpr
  linarith

theorem approximation_zero_of_le {level width value : ℝ}
    (hwidth : 0 < width) (hvalue : value ≤ level) : approximation level width value = 0 := by
  unfold approximation
  calc
    (∫ point in level..value, slope level width point) = ∫ _point in level..value, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro point hpoint
      rw [uIcc_of_ge hvalue] at hpoint
      exact slope_zero_of_le hwidth hpoint.2
    _ = 0 := intervalIntegral.integral_zero

theorem approximation_zero {level width : ℝ} (hlevel : 0 ≤ level) (hwidth : 0 < width) :
    approximation level width 0 = 0 := approximation_zero_of_le hwidth hlevel

theorem approximation_nonneg {level width : ℝ} (hwidth : 0 < width) (value : ℝ) :
    0 ≤ approximation level width value := by
  by_cases hvalue : value ≤ level
  · rw [approximation_zero_of_le hwidth hvalue]
  · exact intervalIntegral.integral_nonneg_of_forall (le_of_not_ge hvalue)
      (slope_nonneg level width)

theorem approximation_le_positivePart {level width : ℝ} (hwidth : 0 < width) (value : ℝ) :
    approximation level width value ≤ max (value - level) 0 := by
  by_cases hvalue : value ≤ level
  · rw [approximation_zero_of_le hwidth hvalue, max_eq_right (sub_nonpos.mpr hvalue)]
  · have horder : level ≤ value := le_of_not_ge hvalue
    have hslope : IntervalIntegrable (slope level width) volume level value :=
      (slope_contDiff level width).continuous.intervalIntegrable level value
    have hone : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume level value :=
      continuous_const.intervalIntegrable level value
    have hbound := intervalIntegral.integral_mono horder hslope hone (slope_le_one level width)
    simpa only [approximation, intervalIntegral.integral_const, smul_eq_mul, mul_one,
      max_eq_left (sub_nonneg.mpr horder)] using hbound

theorem positivePart_sub_width_le_approximation {level width : ℝ}
    (hwidth : 0 < width) (value : ℝ) :
    max (value - level) 0 - width ≤ approximation level width value := by
  by_cases htail : level + width ≤ value
  · have htailIntegral : (∫ point in (level + width)..value, slope level width point) =
        value - level - width := by
      calc
        _ = ∫ _point in (level + width)..value, (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro point hpoint
          rw [uIcc_of_le htail] at hpoint
          exact slope_one_of_add_le hwidth hpoint.1
        _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul, mul_one]; ring
    have hleft : IntervalIntegrable (slope level width) volume level (level + width) :=
      (slope_contDiff level width).continuous.intervalIntegrable level (level + width)
    have hright : IntervalIntegrable (slope level width) volume (level + width) value :=
      (slope_contDiff level width).continuous.intervalIntegrable (level + width) value
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hleft hright
    change approximation level width (level + width) +
      (∫ point in (level + width)..value, slope level width point) =
        approximation level width value at hsplit
    rw [htailIntegral] at hsplit
    rw [max_eq_left (by linarith : 0 ≤ value - level)]
    linarith [approximation_nonneg (level := level) hwidth (level + width)]
  · have hnear : max (value - level) 0 ≤ width :=
      max_le (by linarith) hwidth.le
    exact (sub_nonpos.mpr hnear).trans (approximation_nonneg hwidth value)

theorem approximation_error_le {level width : ℝ} (hwidth : 0 < width) (value : ℝ) :
    |approximation level width value - max (value - level) 0| ≤ width := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (approximation_le_positivePart hwidth value))]
  linarith [positivePart_sub_width_le_approximation (level := level) hwidth value]

theorem approximation_deriv_bounds (level width value : ℝ) :
    0 ≤ deriv (approximation level width) value ∧ deriv (approximation level width) value ≤ 1 := by
  rw [approximation_deriv]
  exact ⟨slope_nonneg level width value, slope_le_one level width value⟩

theorem approximation_tendsto_positivePart (level value : ℝ) :
    Tendsto (fun index : ℕ => approximation level (1 / ((index : ℝ) + 1)) value)
      atTop (𝓝 (max (value - level) 0)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun index => by
      simpa only [Real.norm_eq_abs] using
        approximation_error_le (level := level) (by positivity : 0 < 1 / ((index : ℝ) + 1)) value)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem approximation_deriv_tendsto_indicator (level value : ℝ) :
    Tendsto (fun index : ℕ => deriv (approximation level (1 / ((index : ℝ) + 1))) value)
      atTop (𝓝 (if level < value then (1 : ℝ) else 0)) := by
  by_cases hvalue : level < value
  · rw [if_pos hvalue]
    have hsmall := tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (sub_pos.mpr hvalue))
    apply tendsto_const_nhds.congr'
    filter_upwards [hsmall] with index hindex
    rw [approximation_deriv]
    exact (slope_one_of_add_le (by positivity) (by linarith)).symm
  · rw [if_neg hvalue]
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun index => by
      change 0 = deriv (approximation level (1 / ((index : ℝ) + 1))) value
      rw [approximation_deriv, slope_zero_of_le (by positivity) (le_of_not_gt hvalue)]

end JSPPenrose.SmoothPositivePartApproximation
