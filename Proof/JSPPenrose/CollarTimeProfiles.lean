module

public import JSPPenrose.CollarFirstInterval
public import JSPPenrose.CollarTail

/-!
Globally smooth time profiles joining the increasing initial collar to the
nonnegative terminal collar. Their overlapping constant regions make the
joins exact and preserve the required derivative inequalities.
-/

@[expose] public section

namespace JSPPenrose.CollarConstraint

noncomputable section

open Filter Set
open scoped Topology ContDiff

def fullCoefficient (initial terminal length time : ℝ) : ℝ :=
  initialCoefficient initial terminal length time * terminalCoefficient 1 time

def correctionTaper (time : ℝ) : ℝ :=
  1 - Real.smoothTransition (8 * time - 4)

def fullCorrection (terminal height length parameter time : ℝ) : ℝ :=
  initialCorrection height length time * correctionTaper time + terminalCorrection terminal parameter time

theorem fullCoefficient_smooth (initial terminal length : ℝ) :
    ContDiff ℝ ∞ (fullCoefficient initial terminal length) :=
  (initialCoefficient_smooth initial terminal length).mul (terminalCoefficient_smooth 1)

theorem correctionTaper_smooth : ContDiff ℝ ∞ correctionTaper :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem correctionTaper_nonnegative (time : ℝ) : 0 ≤ correctionTaper time :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem correctionTaper_eq_one {time : ℝ} (htime : time ≤ 1 / 2) :
    correctionTaper time = 1 := by
  simp only [correctionTaper, Real.smoothTransition.zero_of_nonpos
    (show 8 * time - 4 ≤ 0 by linarith), sub_zero]

theorem correctionTaper_eq_zero {time : ℝ} (htime : 5 / 8 ≤ time) :
    correctionTaper time = 0 := by
  simp only [correctionTaper, Real.smoothTransition.one_of_one_le
    (show 1 ≤ 8 * time - 4 by linarith), sub_self]

theorem fullCorrection_smooth (terminal height length parameter : ℝ)
    (hterminal : 0 ≤ terminal) (hparameter : 0 < parameter) :
    ContDiff ℝ ∞ (fullCorrection terminal height length parameter) :=
  ((initialCorrection_smooth height length).mul correctionTaper_smooth).add
    (terminalCorrection_smooth terminal parameter hterminal hparameter)

theorem fullCoefficient_initial_germ (initial terminal length time : ℝ)
    (htime : time < 5 / 8) :
    fullCoefficient initial terminal length =ᶠ[𝓝 time]
      initialCoefficient initial terminal length := by
  filter_upwards [gt_mem_nhds htime] with other hother
  simp only [fullCoefficient, terminalCoefficient_eq_height 1 other hother.le, mul_one]

theorem fullCoefficient_terminal_germ (initial terminal length time : ℝ)
    (hlength : 0 < length) (htime : length < time) :
    fullCoefficient initial terminal length =ᶠ[𝓝 time] terminalCoefficient terminal := by
  filter_upwards [lt_mem_nhds htime] with other hother
  rw [fullCoefficient, initialCoefficient_terminal initial terminal length other hlength hother.le]
  change terminal * (1 * Real.smoothTransition ((7 / 8 - other) * 4)) =
    terminal * Real.smoothTransition ((7 / 8 - other) * 4)
  ring

theorem fullCoefficient_initial (initial terminal length : ℝ) :
    fullCoefficient initial terminal length 0 = initial := by
  simp only [fullCoefficient, initialCoefficient_zero,
    terminalCoefficient_eq_height 1 0 (by norm_num), mul_one]

theorem fullCoefficient_zero_near_end (initial terminal length time : ℝ)
    (htime : 7 / 8 ≤ time) : fullCoefficient initial terminal length time = 0 := by
  rw [fullCoefficient, terminalCoefficient_eq_zero 1 time htime, mul_zero]

theorem fullCorrection_first_interval (terminal height length parameter time : ℝ)
    (htime : time ≤ 1 / 2) :
    fullCorrection terminal height length parameter time = initialCorrection height length time := by
  rw [fullCorrection, correctionTaper_eq_one htime,
    terminalCorrection_zero_near_ends terminal parameter time (Or.inl (by linarith)), mul_one, add_zero]

theorem fullCorrection_zero_near_end (terminal height length parameter time : ℝ)
    (htime : 7 / 8 < time) : fullCorrection terminal height length parameter time = 0 := by
  rw [fullCorrection, correctionTaper_eq_zero (by linarith), mul_zero,
    terminalCorrection_zero_near_ends terminal parameter time (Or.inr htime), add_zero]

theorem fullCoefficient_first_interval_lower_bound
    (initial terminal height length parameter time : ℝ)
    (hheight : 0 ≤ height) (hlength : 0 < length) (hsmall : height * length ≤ 1)
    (hincrease : 1 ≤ terminal - initial) (haverage : 1 ≤ (terminal + initial) / 2)
    (htime : time ≤ 1 / 2) :
    height ≤ deriv (fullCoefficient initial terminal length) time +
      fullCorrection terminal height length parameter time * fullCoefficient initial terminal length time := by
  have hnear := fullCoefficient_initial_germ initial terminal length time (by linarith)
  rw [hnear.deriv_eq, hnear.eq_of_nhds, fullCorrection_first_interval terminal height length parameter time htime]
  exact initialCoefficient_initialCorrection_lower_bound initial terminal height length time
    hheight hlength hsmall hincrease haverage

theorem fullCoefficient_second_interval_identity
    (initial terminal height length parameter time : ℝ)
    (hlength : 0 < length) (hlengthSmall : length < 1 / 2)
    (hterminal : 0 ≤ terminal) (hparameter : 0 < parameter) (htime : 1 / 2 ≤ time) :
    deriv (fullCoefficient initial terminal length) time +
      fullCorrection terminal height length parameter time * fullCoefficient initial terminal length time =
        initialCorrection height length time * correctionTaper time * terminalCoefficient terminal time +
          parameter * deriv (terminalCoefficient terminal) time /
            (terminalCoefficient terminal time + parameter) := by
  have hnear := fullCoefficient_terminal_germ initial terminal length time hlength
    (hlengthSmall.trans_le htime)
  rw [hnear.deriv_eq, hnear.eq_of_nhds, fullCorrection]
  have h := terminalCorrection_identity terminal parameter time hterminal hparameter
  nlinarith only [h]

theorem fullCoefficient_second_interval_normal_upper_bound
    (initial terminal height length parameter time lapse : ℝ)
    (hheight : 0 ≤ height) (hlength : 0 < length) (hlengthSmall : length < 1 / 2)
    (hterminal : 0 ≤ terminal) (hparameter : 0 < parameter) (htime : 1 / 2 ≤ time)
    (hlapse : 0 < lapse) :
    (-2 : ℝ) * (deriv (fullCoefficient initial terminal length) time +
      fullCorrection terminal height length parameter time * fullCoefficient initial terminal length time) / lapse ≤
        (-2 : ℝ) * (parameter * deriv (terminalCoefficient terminal) time /
          (terminalCoefficient terminal time + parameter)) / lapse := by
  rw [fullCoefficient_second_interval_identity initial terminal height length parameter time
    hlength hlengthSmall hterminal hparameter htime]
  have hnonnegative : 0 ≤ initialCorrection height length time * correctionTaper time *
      terminalCoefficient terminal time :=
    mul_nonneg (mul_nonneg (show 0 ≤ initialCorrection height length time from
      mul_nonneg hheight (Real.smoothTransition.nonneg _))
      (correctionTaper_nonnegative time)) (terminalCoefficient_nonnegative terminal time hterminal)
  exact div_le_div_of_nonneg_right (by nlinarith only [hnonnegative]) hlapse.le

end

end JSPPenrose.CollarConstraint
