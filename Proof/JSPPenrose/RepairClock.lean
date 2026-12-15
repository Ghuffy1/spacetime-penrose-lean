import JSPPenrose.BendCutoff

/-! A nondecreasing function of radius with slope one on the transition and constant on the far tail. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal


variable {B C t : ℝ}

def repairClock (B t : ℝ) :=
  (t-(B+1)) * (1-Real.smoothTransition (t-B))

theorem repairClock_smooth (B : ℝ) : ContDiff ℝ ∞ (repairClock B) :=
  (contDiff_id.sub contDiff_const).mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

theorem repairClock_before (ht : t ≤ B) : repairClock B t = t-(B+1) := by
  rw [repairClock,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht),sub_zero,mul_one]

theorem repairClock_after (ht : B+1 ≤ t) : repairClock B t = 0 := by
  rw [repairClock,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t-B),sub_self,mul_zero]

theorem repairClock_start (ht : t < B) : deriv (repairClock B) t = 1 := by
  have h : repairClock B =ᶠ[𝓝 t] fun u => u-(B+1) :=
    (gt_mem_nhds ht).mono fun _ hu => repairClock_before (le_of_lt hu)
  exact h.deriv_eq.trans ((hasDerivAt_id' t).sub_const (B+1)).deriv

theorem repairClock_increasing (B t : ℝ) : 0 ≤ deriv (repairClock B) t := by
  rcases lt_or_ge (B+1) t with h|h
  · have hz : repairClock B =ᶠ[𝓝 t] fun _ => 0 :=
      (lt_mem_nhds h).mono fun _ ht => repairClock_after (le_of_lt ht)
    rw [hz.deriv_eq,deriv_const']
  have hd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have he := ((hd.differentiable (by simp) (t-B)).hasDerivAt.comp t ((hasDerivAt_id' t).sub_const B))
  have hu := ((hasDerivAt_id' t).sub_const (B+1)).mul (he.const_sub 1)
  rw [show deriv (repairClock B) t = _ from hu.deriv]
  simp only [Function.comp_apply,mul_one,one_mul]
  exact add_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (neg_nonpos.mpr Real.smoothTransition.monotone.deriv_nonneg))

end JSPPenrose.RestCorrection
