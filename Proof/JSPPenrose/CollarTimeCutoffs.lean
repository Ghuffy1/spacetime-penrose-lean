module

public import JSPPenrose.CollarTimeProfiles

/-!
The actual drift and coefficient cutoffs for the collar. The drift becomes zero
before the terminal coefficient changes, and the coefficient cutoff stays in
the unit interval on the whole collar.
-/

@[expose] public section

namespace JSPPenrose.CollarConstraint

noncomputable section

open Filter Set
open scoped Topology ContDiff

def driftCutoff (time : ℝ) : ℝ := 1 - Real.smoothTransition (4 * time - 1)

def initialCoefficientCutoff (length time : ℝ) : ℝ := ramp (time / length)

theorem driftCutoff_smooth : ContDiff ℝ ∞ driftCutoff :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem driftCutoff_range (time : ℝ) : driftCutoff time ∈ Icc (0 : ℝ) 1 := by
  have hlower := Real.smoothTransition.nonneg (4 * time - 1)
  have hupper := Real.smoothTransition.le_one (4 * time - 1)
  constructor <;> dsimp only [driftCutoff] <;> linarith

theorem driftCutoff_eq_one {time : ℝ} (htime : time ≤ 1 / 4) : driftCutoff time = 1 := by
  simp only [driftCutoff, Real.smoothTransition.zero_of_nonpos
    (show 4 * time - 1 ≤ 0 by linarith), sub_zero]

theorem driftCutoff_eq_zero {time : ℝ} (htime : 1 / 2 ≤ time) : driftCutoff time = 0 := by
  simp only [driftCutoff, Real.smoothTransition.one_of_one_le
    (show 1 ≤ 4 * time - 1 by linarith), sub_self]

theorem driftCutoff_zero_germ {time : ℝ} (htime : 1 / 2 < time) :
    driftCutoff =ᶠ[𝓝 time] fun _ : ℝ => 0 := by
  filter_upwards [lt_mem_nhds htime] with other hother
  exact driftCutoff_eq_zero hother.le

theorem initialCoefficientCutoff_smooth (length : ℝ) :
    ContDiff ℝ ∞ (initialCoefficientCutoff length) :=
  ramp_smooth.comp (contDiff_id.div_const length)

theorem initialCoefficientCutoff_range (length time : ℝ) (hlength : 0 < length) (htime : 0 ≤ time) :
    initialCoefficientCutoff length time ∈ Icc (0 : ℝ) 1 :=
  ⟨ramp_nonneg (div_nonneg htime hlength.le), ramp_le_one (div_nonneg htime hlength.le)⟩

theorem initialCoefficientCutoff_eq_one (length time : ℝ) (hlength : 0 < length)
    (htime : length ≤ time) : initialCoefficientCutoff length time = 1 :=
  ramp_eq_one ((le_div_iff₀ hlength).mpr (by simpa only [one_mul] using htime))

theorem coefficientTail_compatible (initial terminal length time : ℝ)
    (hlength : 0 < length) (hlengthSmall : length < 1 / 2) :
    fullCoefficient initial terminal length time = initialCoefficient initial terminal length time -
      terminal * (1 - terminalCoefficient 1 time) := by
  by_cases hearly : time ≤ 5 / 8
  · rw [fullCoefficient, terminalCoefficient_eq_height 1 time hearly]
    ring
  · have htime : length ≤ time := by linarith only [hearly, hlengthSmall]
    rw [fullCoefficient, initialCoefficient_terminal initial terminal length time hlength htime]
    ring

theorem drift_vanishes_where_tail_changes (time : ℝ)
    (htail : terminalCoefficient 1 time ≠ 1) : driftCutoff time = 0 := by
  have htime : 5 / 8 < time := by
    by_contra hnot
    exact htail (terminalCoefficient_eq_height 1 time (le_of_not_gt hnot))
  exact driftCutoff_eq_zero (by linarith only [htime])

end

end JSPPenrose.CollarConstraint
