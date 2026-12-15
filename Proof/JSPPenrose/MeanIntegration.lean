import JSPPenrose.MeanDilation

/-! Directional integration by parts for the compactly supported averaging kernel. -/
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

def partialK (v y : E) := fderiv ℝ kernel y v

lemma partialK_smooth (v : E) : ContDiff ℝ ∞ (partialK v) :=
  (kernel_smooth.fderiv_right (by simp)).clm_apply contDiff_const

lemma partialK_compact (v : E) : HasCompactSupport (partialK v) :=
  kernel_compact.fderiv_apply ℝ v

lemma partialK_out (v : E) (hy : 1 < ‖y‖) : partialK v y = 0 := by
  have he : kernel =ᶠ[𝓝 y] fun _ => (0:ℝ) := by
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt hy] with a ha
    exact kernel_zero ha.le
  rw [partialK,he.fderiv_eq,fderiv_const_apply,zero_apply]

lemma weighted {w : E → ℝ} (hk : Continuous k) (hc : HasCompactSupport k) (hw : Continuous w) :
    Integrable (fun y => k y * w y) :=
  (hk.mul hw).integrable_of_hasCompactSupport (hc.mul_right (f' := w))

lemma by_parts (hw : ContDiff ℝ ∞ w) (v : E) :
    (∫ y, kernel y * fderiv ℝ w y v) = - ∫ y, partialK v y * w y := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (weighted (partialK_smooth v).continuous (partialK_compact v) hw.continuous)
    (weighted kernel_smooth.continuous kernel_compact
      ((hw.continuous_fderiv (by simp)).clm_apply continuous_const))
    (weighted kernel_smooth.continuous kernel_compact hw.continuous)
    (fun _ _ => kernel_smooth.differentiable (by simp) _)
    (fun _ _ => hw.differentiable (by simp) _)

lemma sample_diff (x : E) (t : ℝ) (y : E) :
    HasFDerivAt (sample J x t) (t • J.toContinuousLinearMap) y :=
  (J.hasFDerivAt.const_smul t).const_add x

lemma sample_smooth (x : E) (t : ℝ) : ContDiff ℝ ∞ (sample J x t) := by
  unfold sample
  fun_prop

lemma average_derivative (hw : ContDiff ℝ ∞ w) (x : E) (t : ℝ) (v : E) :
    t * average kernel (fun z => fderiv ℝ w z (J v)) J x t =
    -average (partialK v) w J x t := by
  have h := by_parts (hw.comp (sample_smooth J x t)) v
  have hd (y : E) : fderiv ℝ (w ∘ sample J x t) y v =
      t * fderiv ℝ w (sample J x t y) (J v) := by
    rw [((hw.differentiable (by simp) _).hasFDerivAt.comp y (sample_diff J x t y)).fderiv,
      comp_apply,smul_apply,map_smul,smul_eq_mul]
    rfl
  simp_rw [hd,mul_left_comm (kernel _) t,integral_const_mul] at h
  exact h

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
