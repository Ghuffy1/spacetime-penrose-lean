import JSPPenrose.RepairRise

/-! A nonnegative speed with forced growth on the transition and an explicit inverse-square tail. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal


variable {B C t : ℝ}

def repairSpeed (B C t : ℝ) := repairRise B C t / (t+1)^2

theorem repairSpeed_early (B C : ℝ) (ht : t ≤ 3/4) : repairSpeed B C t = 0 := by
  rw [repairSpeed,repairRise_early B C ht,zero_div]

theorem repairSpeed_late (C : ℝ) (hB : 0 ≤ B) (ht : B+1 ≤ t) :
    repairSpeed B C t = 1/(t+1)^2 := by
  rw [repairSpeed,repairRise_late C hB ht]

theorem repairSpeed_smooth (B C : ℝ) : ContDiff ℝ ∞ (repairSpeed B C) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  rcases lt_or_ge t (3/4) with ht|ht
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    exact (gt_mem_nhds ht).mono fun _ hz => repairSpeed_early _ _ (le_of_lt hz)
  exact (repairRise_smooth B C).contDiffAt.div
    ((contDiffAt_id.add contDiffAt_const).pow 2) (by
      change (t+1)^2 ≠ 0
      exact pow_ne_zero _ (by linarith))

theorem repairSpeed_nonneg (B C t : ℝ) : 0 ≤ repairSpeed B C t :=
  div_nonneg (repairRise_nonneg _ _ _) (sq_nonneg _)

theorem repairSpeed_pos (B C : ℝ) (ht : 1 ≤ t) : 0 < repairSpeed B C t := by
  rw [repairSpeed,repairRise,repairGate,Real.smoothTransition.one_of_one_le
    (by linarith : 1 ≤ 4*t-3)]
  have : 0 < t := by linarith
  positivity

theorem repairSpeed_deriv (B C : ℝ) (ht : 0 ≤ t) :
    deriv (repairSpeed B C) t + 2/(t+1) * repairSpeed B C t =
      deriv (repairRise B C) t / (t+1)^2 := by
  have h := ((repairRise_smooth B C).differentiable (by simp) t).hasDerivAt.div
    (((hasDerivAt_id' t).add_const 1).pow 2) (by change (t+1)^2 ≠ 0; positivity)
  rw [show deriv (repairSpeed B C) t = _ from h.deriv,repairSpeed]
  norm_num
  field_simp
  ring

theorem repairSpeed_fast (C : ℝ) (ht : 0 ≤ t) (hu : t < B) :
    (C-2) * repairSpeed B C t ≤ deriv (repairSpeed B C) t := by
  have hp := div_le_div_of_nonneg_right (repairRise_fast C hu) (sq_nonneg (t+1))
  rw [mul_div_assoc,← repairSpeed,← repairSpeed_deriv B C ht] at hp
  have he : 2/(t+1) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith only [hp,mul_le_mul_of_nonneg_right he (repairSpeed_nonneg B C t)]

end JSPPenrose.RestCorrection
