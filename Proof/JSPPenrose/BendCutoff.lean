import JSPPenrose.PlanePatch

/-! A decreasing smooth cutoff that varies slowly in logarithmic radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {u r L : ℝ}

theorem transition_bound : ∃ B : ℝ, 0 < B ∧ ∀ u, |deriv Real.smoothTransition u| ≤ B := by
  have ht : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : Continuous (fun u => |deriv Real.smoothTransition u|) :=
    (ht.continuous_deriv (by simp)).abs
  obtain ⟨v,_,hv⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) hd.continuousOn
  let B := max 1 |deriv Real.smoothTransition v|
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨B,hb,fun u => ?_⟩
  rcases lt_or_ge u 0 with h|h
  · have he : Real.smoothTransition =ᶠ[𝓝 u] fun _ => 0 :=
      (gt_mem_nhds h).mono fun _ hz => Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
    rw [he.deriv_eq,deriv_const',abs_zero]
    exact hb.le
  rcases lt_or_ge 1 u with h'|h'
  · have he : Real.smoothTransition =ᶠ[𝓝 u] fun _ => 1 :=
      (lt_mem_nhds h').mono fun _ hz => Real.smoothTransition.one_of_one_le (le_of_lt hz)
    rw [he.deriv_eq,deriv_const',abs_zero]
    exact hb.le
  exact (hv (show u ∈ Icc (0:ℝ) 1 from ⟨h,h'⟩)).trans (le_max_right _ _)

def logCut (L r : ℝ) := 1 - Real.smoothTransition (Real.log (r/6)/L)

theorem logCut_smooth (hr : 0 < r) (L : ℝ) : ContDiffAt ℝ ∞ (logCut L) r := by
  have ha : ContDiffAt ℝ ∞ (fun u : ℝ => Real.log (u/6)/L) r :=
    ((contDiffAt_id.div_const 6).log (by change r/6 ≠ 0; positivity)).div_const L
  exact contDiffAt_const.sub (Real.smoothTransition.contDiffAt.comp r ha)

theorem logCut_deriv (hr : 0 < r) (hl : 0 < L) :
    deriv (logCut L) r = -(deriv Real.smoothTransition (Real.log (r/6)/L)) / (r*L) := by
  have ht : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hg := (((hasDerivAt_id' r).div_const 6).log (by change r/6 ≠ 0; positivity)).div_const L
  have hd := ((ht.differentiable (by simp) _).hasDerivAt.comp r hg).const_sub 1
  rw [show deriv (logCut L) r = _ from hd.deriv]
  field_simp

end JSPPenrose.RestCorrection
