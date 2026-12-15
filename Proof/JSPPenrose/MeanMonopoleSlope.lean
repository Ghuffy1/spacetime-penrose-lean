import JSPPenrose.MeanPointValue

/-! Quantitative Lipschitz control of the exterior comparison vector field on distant balls. -/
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

lemma cube_inverse {a b : ℝ} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    ‖a⁻¹^3 - b⁻¹^3‖ * b ≤ 3 * r⁻¹^3 * ‖b-a‖ := by
  have ha' := hr.trans_le ha
  have hb' := hr.trans_le hb
  have he : (a⁻¹^3 - b⁻¹^3) * b = (b-a) * (a⁻¹^3 + a⁻¹^2 * b⁻¹ + a⁻¹ * b⁻¹^2) := by
    field_simp
    ring
  have h₁ := inv_anti₀ hr ha
  have h₂ := inv_anti₀ hr hb
  have h₃ : a⁻¹^3 + a⁻¹^2 * b⁻¹ + a⁻¹ * b⁻¹^2 ≤ 3 * r⁻¹^3 := by
    calc
      _ ≤ r⁻¹^3 + r⁻¹^2 * r⁻¹ + r⁻¹ * r⁻¹^2 := by gcongr
      _ = _ := by ring
  have hh := congrArg norm he
  rw [norm_mul,Real.norm_of_nonneg hb'.le,norm_mul,Real.norm_of_nonneg (by positivity :
    0 ≤ a⁻¹^3 + a⁻¹^2 * b⁻¹ + a⁻¹ * b⁻¹^2)] at hh
  rw [hh,mul_comm (3 * _)]
  exact mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)

lemma force_lipschitz (m : ℝ) (hr : 3 < r) (hx : r ≤ ‖x‖) (hz : r ≤ ‖z‖) :
    ‖force m z - force m x‖ ≤ 4 * ‖m‖ / r^3 * ‖z - x‖ := by
  have hp : 0 < r := by linarith
  have ha := hp.trans_le hz
  have hh := (cube_inverse hp hz hx).trans (mul_le_mul_of_nonneg_left
    (show ‖‖x‖ - ‖z‖‖ ≤ ‖x-z‖ by rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le x z) (by positivity))
  rw [norm_sub_rev x z] at hh
  have he : ‖z‖⁻¹^3 • z - ‖x‖⁻¹^3 • x =
      ‖z‖⁻¹^3 • (z-x) + (‖z‖⁻¹^3 - ‖x‖⁻¹^3) • x := by
    rw [smul_sub,sub_smul]
    abel
  rw [force,force,← smul_sub,RestCorrection.weight,RestCorrection.weight,
    RestCorrection.coulomb_value (hr.trans_le hz).le,
    RestCorrection.coulomb_value (hr.trans_le hx).le,he,norm_smul]
  have hb := inv_anti₀ hp hz
  have h₁ : ‖‖z‖⁻¹^3 • (z-x)‖ ≤ r⁻¹^3 * ‖z-x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    gcongr
  have h₂ : ‖(‖z‖⁻¹^3 - ‖x‖⁻¹^3) • x‖ ≤ 3 * r⁻¹^3 * ‖z-x‖ := by
    rw [norm_smul]
    exact hh
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ h₂))
    (norm_nonneg m)).trans_eq ?_
  ring

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
