import JSPPenrose.LinearScaling
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Scaled cutoff tests against an integrable Euclidean source. Dominated convergence requires no finite first moment. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {w f : E → ℝ}

theorem scaled_test (w f : E → ℝ) {R : ℝ} (hR : 0 < R) :
    R * test w (rescale R f) =
      ∫ x, (w (R⁻¹ • x) * cut (R⁻¹ • x)) * f x := by
  let F := fun y : E => w y * (cut y * rescale R f y)
  have he := Measure.integral_comp_inv_smul_of_nonneg volume F hR.le
  have hd : Module.finrank ℝ E = 3 := by simp [SpatialPoint,SpatialIndex]
  rw [hd,smul_eq_mul] at he
  have eq : (fun x => F (R⁻¹ • x)) =
      fun x => R^2 * ((w (R⁻¹ • x) * cut (R⁻¹ • x)) * f x) := by
    funext x
    simp only [F,rescale,smul_inv_smul₀ hR.ne']
    ring
  rw [eq,integral_const_mul] at he
  change R * (∫ y, F y) = _
  apply mul_left_cancel₀ (pow_ne_zero 2 hR.ne')
  rw [he]
  ring

theorem weighted_cut_bound (hw : Continuous w) : ∃ C : ℝ, ∀ x, ‖w x * cut x‖ ≤ C := by
  have hc : IsCompact (tsupport cut.fn) := cut.compact
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    (show Continuous (fun x => w x * cut x) from hw.mul cut.smooth.continuous).continuousOn
  refine ⟨|C|,fun x => ?_⟩
  by_cases hx : cut x = 0
  · simp [hx]
  exact (hC x (subset_tsupport _ hx)).trans (le_abs_self _)

theorem test_limit (hw : Continuous w) (hf : Integrable f) :
    Tendsto (fun R : ℝ => R * test w (rescale R f)) atTop (𝓝 (w 0 * ∫ x, f x)) := by
  obtain ⟨C,hc⟩ := weighted_cut_bound hw
  let G := fun (R : ℝ) (x : E) => (w (R⁻¹ • x) * cut (R⁻¹ • x)) * f x
  have hm (R : ℝ) : AEStronglyMeasurable (G R) volume := by
    have hh : Continuous (fun x : E => w (R⁻¹ • x) * cut (R⁻¹ • x)) :=
      by
        have hct := cut.smooth.continuous
        fun_prop
    exact hh.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hb (R : ℝ) (x : E) : ‖G R x‖ ≤ C * ‖f x‖ := by
    unfold G
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _)
  have hl (x : E) : Tendsto (fun R => G R x) atTop (𝓝 (w 0 * f x)) := by
    have hr : Tendsto (fun R : ℝ => R⁻¹ • x) atTop (𝓝 (0:E)) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul (tendsto_const_nhds (x := x))
    have h := ((hw.continuousAt.tendsto.comp hr).mul
      (cut.smooth.continuous.continuousAt.tendsto.comp hr)).mul (tendsto_const_nhds (x := f x))
    simpa only [G,Function.comp_def,cut_inner (x := 0) (by simp),mul_one] using h
  have h := tendsto_integral_filter_of_dominated_convergence (F := G)
    (f := fun x => w 0 * f x) (fun x => C * ‖f x‖) (Eventually.of_forall hm)
    (Eventually.of_forall fun R => Eventually.of_forall (hb R)) (hf.norm.const_mul _) (Eventually.of_forall hl)
  rw [integral_const_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  exact (scaled_test w f hR).symm

end JSPPenrose.RestCorrection
