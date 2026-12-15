import JSPPenrose.CompactParameterIntegral

/-! A smooth continuation of the Jacobian factor for one half of the segment homotopy. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal


def stretch (t : ℝ) : ℝ := (1 - t * Real.smoothTransition (4 - 5*t))⁻¹

theorem smooth_stretch : ContDiff ℝ ∞ stretch := by
  unfold stretch
  refine ContDiff.inv (f := fun t : ℝ => 1 - t * Real.smoothTransition (4-5*t)) (by fun_prop) ?_
  intro t
  rcases le_or_gt (4/5 : ℝ) t with ht | ht
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  have ht' := Real.smoothTransition.le_one (4-5*t)
  have ht0 := Real.smoothTransition.nonneg (4-5*t)
  exact ne_of_gt (by nlinarith)

theorem stretch_formula {t : ℝ} (ht : t ≤ 1/2) : stretch t = (1-t)⁻¹ := by
  unfold stretch
  rw [Real.smoothTransition.one_of_one_le (by linarith),mul_one]

theorem stretch_prod {t : ℝ} (ht : t ≤ 1/2) : (1-t) * stretch t = 1 := by
  rw [stretch_formula ht,mul_inv_cancel₀ (by linarith)]

theorem stretch_range {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    1 ≤ stretch t ∧ stretch t ≤ 2 := by
  rw [stretch_formula ht.2]
  have h := stretch_prod ht.2
  rw [stretch_formula ht.2] at h
  have hf : 0 < (1-t)⁻¹ := inv_pos.mpr (by linarith [ht.2])
  constructor <;> nlinarith [ht.1,ht.2]

theorem stretch_deriv {t : ℝ} (ht : t ≤ 1/2) :
    HasDerivAt stretch (stretch t ^ 2) t := by
  have h := ((hasDerivAt_id' t).const_sub (1:ℝ)).inv (by dsimp; linarith)
  have he : stretch =ᶠ[𝓝 t] fun s : ℝ => (1-s)⁻¹ := by
    filter_upwards [gt_mem_nhds (show t < 3/5 by linarith)] with s hs
    unfold stretch
    rw [Real.smoothTransition.one_of_one_le (by linarith),mul_one]
  rw [stretch_formula ht]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert h using 1
  simp [inv_pow]

end JSPPenrose.RestCorrection
