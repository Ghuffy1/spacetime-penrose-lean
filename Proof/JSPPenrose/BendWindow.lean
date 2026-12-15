import JSPPenrose.BendCutoff

/-! A transition on a fixed annulus with slope controlled by the timelike gap. -/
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

structure BendWindow (b : Boost) where
  χ : ℝ → ℝ
  outer : ℝ
  large : 6 < outer
  smooth : ∀ r, 0 < r → ContDiffAt ℝ ∞ χ r
  range : ∀ r, 0 ≤ χ r ∧ χ r ≤ 1
  inner : ∀ r, 0 < r → r ≤ 6 → χ r = 1
  rest : ∀ r, outer ≤ r → χ r = 0
  slow : ∀ r, 0 < r → |deriv χ r| * r * ‖b.p‖ ≤ (b.γ-‖b.p‖)/4

theorem Boost.bend_window (b : Boost) : Nonempty (BendWindow b) := by
  obtain ⟨B,hB,hb⟩ := transition_bound
  have hd := sub_pos.mpr b.p_lt
  obtain ⟨L,hl⟩ := exists_gt (4*B*‖b.p‖/(b.γ-‖b.p‖))
  have hL : 0 < L := lt_of_le_of_lt (by positivity) hl
  have h₀ : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL
  refine ⟨⟨logCut L, Real.exp L * 6,by linarith,fun _ hr => logCut_smooth hr L,
    fun r => ?_,fun r hr hu => ?_,fun r hr => ?_,fun r hr => ?_⟩⟩
  · exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  · have hs := Real.log_nonpos (by positivity : 0 ≤ r/6) (by linarith)
    rw [logCut,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs hL.le),
      sub_zero]
  · have hs : L ≤ Real.log (r/6) :=
      (Real.le_log_iff_exp_le (by linarith : 0 < r/6)).mpr (by linarith)
    rw [logCut,Real.smoothTransition.one_of_one_le ((one_le_div hL).mpr hs),sub_self]
  · rw [logCut_deriv hr hL,abs_div,abs_neg,abs_of_pos (mul_pos hr hL)]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hb _) (by positivity)) hr.le)
        (norm_nonneg b.p)) ?_
    have he := (div_lt_iff₀ hd).mp hl
    field_simp
    linarith

end JSPPenrose.RestCorrection
