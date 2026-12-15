import JSPPenrose.MeanConservation

/-! Uniform control of the scale derivative of a scalar mean on balls separated from the compact core. -/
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

lemma kernel_nn (y : E) : 0 ≤ kernel y :=
  mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))

lemma kernel_integrable : Integrable kernel :=
  kernel_smooth.continuous.integrable_of_hasCompactSupport kernel_compact

include P

lemma near_eq : ∀ᶠ x in cocompact E, ∀ t, 0 < t → 4*t ≤ ‖x‖ →
    rate kernel f I₀ x t =
    ∫ y, kernel y * defect f U (sample I₀ x t y) y := by
  filter_upwards [local_test P.cancel primitive_smooth (fun _ hy => primitive_zero hy)] with x hx
  intro t ht hr
  have hs := sample_cont I₀ x t
  have h₁ := weighted kernel_smooth.continuous kernel_compact
    (((P.smooth.continuous_fderiv (by simp)).comp hs).clm_apply continuous_id)
  have h₂ := weighted kernel_smooth.continuous kernel_compact
    ((innerSL ℝ).continuous.comp (P.vector.comp hs) |>.clm_apply continuous_id)
  have he : (∫ y, kernel y * ⟪U (sample I₀ x t y),y⟫) = 0 := by
    refine Eq.trans ?_ (hx I₀ id_short t ht hr)
    apply integral_congr_ae
    filter_upwards with y
    rw [primitive_diff,smul_apply,smul_eq_mul,real_inner_comm]
    rfl
  change Integrable (fun y => kernel y * ⟪U (sample I₀ x t y),y⟫) at h₂
  change Integrable (fun y => kernel y * fderiv ℝ f (sample I₀ x t y) y) at h₁
  simp only [defect,sub_apply,mul_sub]
  change rate kernel f I₀ x t =
    ∫ y, kernel y * fderiv ℝ f (sample I₀ x t y) y - kernel y * ⟪U (sample I₀ x t y),y⟫
  rw [integral_sub h₁ h₂,he,sub_zero]
  rfl

lemma near_estimate {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in cocompact E, ∀ t, 0 < t → 4*t ≤ ‖x‖ →
      ‖rate kernel f I₀ x t‖ ≤ mass * (4 * ε / ‖x‖^2) := by
  obtain ⟨R,hR,h⟩ := beyond (P.error.eventually_lt_const hε)
  filter_upwards [near_eq P,tendsto_norm_cocompact_atTop.eventually_ge_atTop (2*R)] with x he hx
  intro t ht hr
  have hp : 0 < ‖x‖ := by linarith
  rw [he t ht hr,mass,← integral_mul_const]
  apply norm_integral_le_of_norm_le (kernel_integrable.mul_const _)
  filter_upwards with y
  rw [norm_mul,Real.norm_of_nonneg (kernel_nn _)]
  by_cases hy : ‖y‖ ≤ 1
  · apply mul_le_mul_of_nonneg_left _ (kernel_nn _)
    refine (le_opNorm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans ?_)
    let z := sample I₀ x t y
    have hb : ‖x‖/2 ≤ ‖z‖ := distant I₀ id_short ht hr hy
    have hz : R ≤ ‖z‖ := by linarith
    have hh : ‖z‖^2 * ‖defect f U z‖ < ε := h z hz
    rw [le_div_iff₀ (sq_pos_of_pos hp)]
    have hs : ‖x‖^2 ≤ 4 * ‖z‖^2 := by nlinarith
    change ‖defect f U z‖ * ‖x‖^2 ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hs (norm_nonneg (defect f U z))]
  rw [kernel_zero (le_of_not_ge hy),zero_mul,zero_mul]

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
