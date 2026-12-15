import JSPPenrose.MeanFarEstimate

/-! Uniform inverse-square control of the scale derivative on all balls meeting a fixed fraction of the origin distance. -/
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


include P

lemma far_estimate {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in cocompact E, ∀ t, 0 < t → ‖x‖ ≤ 4*t →
      ‖rate kernel f I₀ x t‖ ≤ ε / t^2 := by
  obtain ⟨C,hC,hb⟩ := kernel_bound
  obtain ⟨A,hA,ha⟩ := flux_bound P.vector P.cancel
  let δ := ε / (2*C)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨B,hB,hb'⟩ := sublinear (defect_cont P) (fun y => norm_nonneg _)
    P.error 5 hd
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop
    (4*((A+B)/δ))] with x hx
  intro t ht hr
  have hw := window_smooth I₀ primitive_smooth x t
  have hc := window_compact I₀ primitive_compact ht x
  have h₁ := ha _ hw hc C (primitive_bound hb ht x)
  have h₂ := far_test P hC hb ht hr
  have h₃ := mul_le_mul_of_nonneg_left (hb' t ht) hC.le
  have h₄ : A+B ≤ δ*t := by
    rw [mul_comm,← div_le_iff₀ hd]
    linarith
  have h₅ : 2*C*δ = ε := mul_div_cancel₀ _ (by positivity)
  have hh : ‖∫ z, farTerm f x t z‖ ≤ ε * t := by
    have hs := norm_sub_norm_le (∫ z, farTerm f x t z)
      (∫ z, fderiv ℝ (window primitive I₀ x t) z (U z))
    linarith only [hs,h₁,h₂,h₃,mul_le_mul_of_nonneg_left h₄ hC.le,
      congrArg (fun a : ℝ => a*t) h₅]
  rw [total_far _ _ ht,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  refine (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (by positivity))).trans_eq ?_
  field_simp

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
