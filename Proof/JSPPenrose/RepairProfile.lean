import JSPPenrose.RepairSpeed

/-! A smooth positive profile, constant in the interior and exactly reciprocal on the static tail. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal


variable {B C t : ℝ}

def repairProfile (B C t : ℝ) :=
  1/((B+1)+1) - ∫ s in (B+1)..t, repairSpeed B C s

theorem repairProfile_deriv (B C t : ℝ) :
    HasDerivAt (repairProfile B C) (-repairSpeed B C t) t := by
  have h := (repairSpeed_smooth B C).continuous
  have hu := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable (B+1) t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  exact hu.const_sub _

theorem repairProfile_smooth (B C : ℝ) : ContDiff ℝ ∞ (repairProfile B C) := by
  rw [contDiff_infty_iff_deriv]
  have he : deriv (repairProfile B C) = fun x => -repairSpeed B C x :=
    funext fun x => (repairProfile_deriv B C x).deriv
  rw [he]
  exact ⟨fun x => (repairProfile_deriv B C x).differentiableAt,(repairSpeed_smooth B C).neg⟩

theorem repairProfile_antitone (B C : ℝ) : Antitone (repairProfile B C) := by
  apply antitone_of_deriv_nonpos ((repairProfile_smooth B C).differentiable (by simp))
  intro x
  rw [(repairProfile_deriv B C x).deriv]
  exact neg_nonpos.mpr (repairSpeed_nonneg _ _ _)

theorem repairProfile_early (B C : ℝ) (ht : t ≤ 3/4) :
    repairProfile B C t = repairProfile B C 0 := by
  have h := (repairSpeed_smooth B C).continuous
  have he : EqOn (repairSpeed B C) (fun _ => 0) (uIcc (0:ℝ) t) :=
    fun _ hu => repairSpeed_early _ _ (le_trans hu.2 (max_le (by norm_num) ht))
  have hh := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (h.intervalIntegrable (B+1) 0)
    (h.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_zero,add_zero] at hh
  rw [repairProfile,repairProfile,hh]

theorem repairProfile_late (C : ℝ) (hB : 0 ≤ B) (ht : B+1 ≤ t) :
    repairProfile B C t = 1/(t+1) := by
  have h (s : ℝ) (hs : s ∈ uIcc (B+1) t) :
      HasDerivAt (fun u : ℝ => -(1/(u+1))) (repairSpeed B C s) s := by
    rw [uIcc_of_le ht] at hs
    have hp : 0 < s+1 := by linarith [hs.1]
    rw [repairSpeed_late C hB hs.1]
    convert (((hasDerivAt_const s (1:ℝ)).div ((hasDerivAt_id' s).add_const 1) hp.ne').neg)
      using 1
    ring
  rw [repairProfile,intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((repairSpeed_smooth B C).continuous.intervalIntegrable _ _)]
  ring

theorem repairProfile_pos (C : ℝ) (hB : 0 ≤ B) (t : ℝ) : 0 < repairProfile B C t := by
  have hh := repairProfile_antitone B C (le_max_left t (B+1))
  rw [repairProfile_late C hB (le_max_right t (B+1))] at hh
  exact lt_of_lt_of_le (one_div_pos.mpr (by linarith [le_max_right t (B+1)])) hh

end JSPPenrose.RestCorrection
