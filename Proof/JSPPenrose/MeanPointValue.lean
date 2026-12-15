import JSPPenrose.MeanCalculus
import JSPPenrose.MeanFar

/-! Recover the first asymptotic coefficient from the residual flux identity by varying the radius of the mean. -/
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

variable {m : ℝ} {w f : E → ℝ} {V U : E → E} {B : E → G}

variable {g χ : E → ℝ} {D : ℝ}

local notation "I₀" => ContinuousLinearEquiv.refl ℝ E
variable (P : Residual f U)

include P in
theorem zero_coefficient :
    Tendsto (fun x => ‖x‖ * f x) (cocompact E) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hm := mass_positive
  filter_upwards [near_estimate P (show 0 < ε/4 by positivity),
    far_estimate P (show 0 < mass*ε/16 by positivity),
    tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hn hf hx
  have hd := average_diff I₀ kernel_smooth.continuous kernel_compact P.smooth x
  have hr : 0 < ‖x‖/4 := by positivity
  have hl := large I₀ P.smooth.continuous P.limit x
  have h₁ := increment hd hr (ε := mass * (4 * (ε/4) / ‖x‖^2))
    (fun t ht hs => hn t ht (by linarith))
  have h₂ := tail hd hr hl (ε := mass*ε/16)
    (fun t ht => hf t (hr.trans_le ht) (by linarith))
  rw [average_zero,norm_sub_rev] at h₁
  have h₃ := (norm_sub_norm_le (mass * f x) (average kernel f I₀ x (‖x‖/4))).trans h₁
  rw [norm_mul,Real.norm_of_nonneg hm.le] at h₃
  rw [dist_zero_right,norm_mul,Real.norm_of_nonneg hx.le]
  field_simp at h₂ h₃
  apply lt_of_mul_lt_mul_left _ hm.le
  nlinarith only [h₃,h₂,mul_pos hm he]

lemma leading (S : ScalarEnd w V B m) :
    Tendsto (fun z : E => ‖z‖ * (1-w z)) (cocompact E) (𝓝 m) := by
  obtain ⟨g,U',h,he⟩ := residual S
  have ht := (tendsto_const_nhds (x := m)).sub (zero_coefficient h)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [he,tendsto_norm_cocompact_atTop.eventually_gt_atTop 3] with z hz hh
  have hp : 0 < ‖z‖ := by linarith
  rw [hz,Pi.sub_apply,model,RestCorrection.coulomb_value hh.le]
  field_simp
  ring

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
