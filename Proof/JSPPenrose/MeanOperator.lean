import JSPPenrose.MeanSlopeBound
import JSPPenrose.MeanSlopeOuter

/-! The residual derivative decays strictly faster than the inverse squared radius, in operator norm. -/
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
  (S : ScalarEnd w V B m)

variable (D : Difference m w V f U)

include S D

lemma scaled_gradient {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x in cocompact E, mass * (‖x‖^2 * ‖fderiv ℝ f x‖) ≤ 9 * size * δ := by
  have hm := mass_positive
  have hs := size_nonneg
  filter_upwards [frame_bound S,slope_uniform S D hd,outer_slope D hd,
    tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hJ hx ho hp
  obtain ⟨J,hB,h₁,h₂⟩ := hJ
  have ht : 0 < ‖x‖/4 := by positivity
  rw [← mul_assoc,← le_div_iff₀' (by positivity : 0 < mass * ‖x‖^2)]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro u hu
  let v := J.symm u
  have hv : ‖v‖ ≤ 2 := by simpa [v,hu] using h₂ u
  have hw := along_smooth D.smooth (J v)
  have h := average_diff J kernel_smooth.continuous kernel_compact hw x
  have hh := increment h ht (ε := size * (4 * δ / ‖x‖^3))
    (fun t h0 hr => hx J h₁ hB t h0 (by linarith) v hv)
  rw [average_zero,norm_sub_rev] at hh
  have h₃ := (norm_sub_norm_le (mass * along f (J v) x)
    (average kernel (along f (J v)) J x (‖x‖/4))).trans hh
  have he := (sub_le_iff_le_add.mp h₃).trans (add_le_add le_rfl (ho J h₁ v hv))
  rw [norm_mul,Real.norm_of_nonneg hm.le,along,show J v = u from J.apply_symm_apply _] at he
  field_simp at he ⊢
  linarith

theorem derivative_small :
    Tendsto (fun x => ‖x‖^2 * ‖fderiv ℝ f x‖) (cocompact E) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hs := size_nonneg
  have hm := mass_positive
  let δ := mass*ε / (9*size + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hh : δ * (9*size + 1) = mass*ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [scaled_gradient S D hd] with x hx
  rw [dist_zero_right,Real.norm_of_nonneg (by positivity)]
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only [hh,hx,hd]

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
