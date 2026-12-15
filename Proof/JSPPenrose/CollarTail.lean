module

public import JSPPenrose.CollarSmallParameter
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
The concrete terminal collar coefficient is nonnegative, constant before
five eighths, and zero after seven eighths. Its regularized correction is
smooth and produces a uniformly small negative derivative contribution.
-/

@[expose] public section

namespace JSPPenrose.CollarConstraint

noncomputable section

open Filter Set
open scoped Topology ContDiff

def terminalCoefficient (height time : ℝ) : ℝ :=
  height * Real.smoothTransition ((7 / 8 - time) * 4)

theorem terminalCoefficient_smooth (height : ℝ) : ContDiff ℝ ∞ (terminalCoefficient height) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).mul contDiff_const))

theorem terminalCoefficient_nonnegative (height time : ℝ) (hheight : 0 ≤ height) :
    0 ≤ terminalCoefficient height time :=
  mul_nonneg hheight (Real.smoothTransition.nonneg _)

theorem terminalCoefficient_eq_height (height time : ℝ) (htime : time ≤ 5 / 8) :
    terminalCoefficient height time = height := by
  rw [terminalCoefficient, Real.smoothTransition.one_of_one_le
    (show 1 ≤ (7 / 8 - time) * 4 by linarith), mul_one]

theorem terminalCoefficient_eq_zero (height time : ℝ) (htime : 7 / 8 ≤ time) :
    terminalCoefficient height time = 0 := by
  rw [terminalCoefficient, Real.smoothTransition.zero_of_nonpos
    (show (7 / 8 - time) * 4 ≤ 0 by linarith), mul_zero]

theorem terminalCoefficient_zero_germ (height time : ℝ) (htime : 7 / 8 < time) :
    terminalCoefficient height =ᶠ[𝓝 time] fun _ : ℝ => 0 := by
  filter_upwards [lt_mem_nhds htime] with other hother
  exact terminalCoefficient_eq_zero height other hother.le

theorem terminalCoefficient_height_germ (height time : ℝ) (htime : time < 5 / 8) :
    terminalCoefficient height =ᶠ[𝓝 time] fun _ : ℝ => height := by
  filter_upwards [gt_mem_nhds htime] with other hother
  exact terminalCoefficient_eq_height height other hother.le

theorem terminalCoefficient_antitone (height : ℝ) (hheight : 0 ≤ height) :
    Antitone (terminalCoefficient height) := by
  intro first second horder
  apply mul_le_mul_of_nonneg_left _ hheight
  exact Real.smoothTransition.monotone (by linarith only [horder])

theorem terminalCoefficient_deriv_nonpositive (height time : ℝ) (hheight : 0 ≤ height) :
    deriv (terminalCoefficient height) time ≤ 0 :=
  (terminalCoefficient_antitone height hheight).deriv_nonpos

def terminalCorrection (height parameter time : ℝ) : ℝ :=
  -deriv (terminalCoefficient height) time / (terminalCoefficient height time + parameter)

theorem terminalCorrection_smooth (height parameter : ℝ) (hheight : 0 ≤ height)
    (hparameter : 0 < parameter) : ContDiff ℝ ∞ (terminalCorrection height parameter) := by
  have hderivative : ContDiff ℝ ∞ (deriv (terminalCoefficient height)) :=
    (contDiff_infty_iff_deriv.mp (terminalCoefficient_smooth height)).2
  exact hderivative.neg.div ((terminalCoefficient_smooth height).add contDiff_const)
    (fun time => ne_of_gt (add_pos_of_nonneg_of_pos
      (terminalCoefficient_nonnegative height time hheight) hparameter))

theorem terminalCorrection_identity (height parameter time : ℝ) (hheight : 0 ≤ height)
    (hparameter : 0 < parameter) :
    deriv (terminalCoefficient height) time +
      terminalCorrection height parameter time * terminalCoefficient height time =
        parameter * deriv (terminalCoefficient height) time /
          (terminalCoefficient height time + parameter) := by
  have hsum : terminalCoefficient height time + parameter ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (terminalCoefficient_nonnegative height time hheight) hparameter)
  unfold terminalCorrection
  field_simp [hsum]
  ring

theorem terminalCorrection_zero_near_ends (height parameter : ℝ) (time : ℝ)
    (htime : time < 5 / 8 ∨ 7 / 8 < time) : terminalCorrection height parameter time = 0 := by
  have hderivative : deriv (terminalCoefficient height) time = 0 := by
    rcases htime with hleft | hright
    · simpa only [deriv_const] using (terminalCoefficient_height_germ height time hleft).deriv_eq
    · simpa only [deriv_const] using (terminalCoefficient_zero_germ height time hright).deriv_eq
  simp only [terminalCorrection, hderivative, neg_zero, zero_div]

theorem terminalCorrection_nonnegative (height parameter time : ℝ) (hheight : 0 ≤ height)
    (hparameter : 0 < parameter) : 0 ≤ terminalCorrection height parameter time :=
  div_nonneg (neg_nonneg.mpr (terminalCoefficient_deriv_nonpositive height time hheight))
    (add_nonneg (terminalCoefficient_nonnegative height time hheight) hparameter.le)

theorem terminalCoefficient_zero_derivative (height time : ℝ) (hheight : 0 ≤ height)
    (hzero : terminalCoefficient height time = 0) :
    deriv (terminalCoefficient height) time = 0 :=
  deriv_eq_zero_of_nonnegative_near_zero (terminalCoefficient height) time hzero
    (Eventually.of_forall fun other => terminalCoefficient_nonnegative height other hheight)

theorem exists_small_terminal_normal_momentum (height : ℝ) (hheight : 0 ≤ height)
    (lapse : ℝ → ℝ) (hlapse : Continuous lapse)
    (hlapsePositive : ∀ time ∈ Icc (1 / 2 : ℝ) 1, 0 < lapse time)
    (gap : ℝ) (hgap : 0 < gap) :
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ parameter : ℝ,
      0 < parameter → parameter < threshold → ∀ time ∈ Icc (1 / 2 : ℝ) 1,
        |(-2 : ℝ) * (deriv (terminalCoefficient height) time +
            terminalCorrection height parameter time * terminalCoefficient height time) / lapse time| < gap / 8 := by
  obtain ⟨threshold, hthreshold, hbound⟩ :=
    exists_small_parameter_controlling_normal_momentum_on_compact isCompact_Icc
      (terminalCoefficient height) (deriv (terminalCoefficient height)) lapse
      (terminalCoefficient_smooth height).continuous
      ((terminalCoefficient_smooth height).continuous_deriv (by simp)) hlapse
      (fun time _ => terminalCoefficient_nonnegative height time hheight)
      (fun time _ => terminalCoefficient_zero_derivative height time hheight)
      hlapsePositive gap hgap
  refine ⟨threshold, hthreshold, ?_⟩
  intro parameter hparameter hsmall time htime
  rw [terminalCorrection_identity height parameter time hheight hparameter]
  exact hbound parameter hparameter hsmall time htime

end

end JSPPenrose.CollarConstraint
