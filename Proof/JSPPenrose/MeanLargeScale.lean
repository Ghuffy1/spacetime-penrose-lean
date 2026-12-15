import JSPPenrose.MeanDilation

/-! Averages of a decaying scalar tend to zero at large scale. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Mean
open Twist SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 105000

local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
local notation "G" => Develop.Form SpatialPoint

variable {x y z v : E} {t r : ℝ}

variable {w k : E → ℝ} (J : E ≃L[ℝ] E)

lemma sample_escape (x : E) (hy : y ≠ 0) :
    Tendsto (fun t : ℝ => sample J x t y) atTop (cocompact E) := by
  have hj : 0 < ‖J y‖ := norm_pos_iff.mpr ((J.map_ne_zero_iff).mpr hy)
  rw [← Metric.cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
  apply Filter.tendsto_atTop.2
  intro a
  filter_upwards [eventually_ge_atTop ((a + ‖x‖) / ‖J y‖),eventually_ge_atTop 0] with t ht h0
  have hh := norm_sub_le (sample J x t y) x
  rw [sample,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg h0] at hh
  exact le_of_add_le_add_right (((div_le_iff₀ hj).mp ht).trans hh)

lemma bounded (hw : Continuous w) (ht : Tendsto w (cocompact E) (𝓝 0)) :
    ∃ C : ℝ, ∀ y, ‖w y‖ ≤ C := by
  obtain ⟨K,hK,hs⟩ := mem_cocompact.mp (ht.norm.eventually_lt_const (by simp : ‖(0:ℝ)‖ < 1))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
  refine ⟨max C 1,fun y => ?_⟩
  by_cases hy : y ∈ K
  · exact (hC y hy).trans (le_max_left _ _)
  exact (show ‖w y‖ < 1 from hs hy).le.trans (le_max_right _ _)

lemma large (hw : Continuous w) (ht : Tendsto w (cocompact E) (𝓝 0)) (x : E) :
    Tendsto (average kernel w J x) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := bounded hw ht
  let F := fun (s : ℝ) (y : E) => kernel y * w (sample J x s y)
  have hi : Integrable kernel :=
    kernel_smooth.continuous.integrable_of_hasCompactSupport kernel_compact
  rw [← integral_zero E ℝ (μ := volume)]
  apply tendsto_integral_filter_of_dominated_convergence (F := F) (fun y => ‖kernel y‖ * C)
  · exact Eventually.of_forall fun s =>
      (kernel_smooth.continuous.mul (hw.comp (sample_cont J x s))).aestronglyMeasurable
  · refine Eventually.of_forall fun t => Eventually.of_forall fun y => ?_
    dsimp only [F]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · exact hi.norm.mul_const _
  filter_upwards [Measure.ae_ne (volume : Measure E) (0:E)] with y hy
  simpa only [F,Function.comp_apply,mul_zero] using! (ht.comp (sample_escape J x hy)).const_mul (kernel y)

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
