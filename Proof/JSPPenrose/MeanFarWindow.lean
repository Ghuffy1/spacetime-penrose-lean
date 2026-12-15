import JSPPenrose.MeanNear

/-! Derivative bounds and the volume integral formula for large translated averages. -/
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

def farTerm (f : E → ℝ) (x : E) (t : ℝ) (z : E) :=
  let y := center I₀ x t z
  kernel y * fderiv ℝ f z y

lemma total_far (f : E → ℝ) (x : E) (ht : 0 < t) :
    rate kernel f I₀ x t = (t^3)⁻¹ * ∫ z, farTerm f x t z := by
  rw [← shifted x ht]
  unfold rate
  apply integral_congr_ae
  filter_upwards with y
  simp only [farTerm,center_sample I₀ ht]
  rfl

lemma far_identity (f : E → ℝ) (U : E → E) (x z : E) (ht : 0 < t) :
    farTerm f x t z - fderiv ℝ (window primitive I₀ x t) z (U z) =
    kernel (center I₀ x t z) * defect f U z (center I₀ x t z) := by
  rw [farTerm,window_diff I₀ primitive_smooth ht,primitive_diff,smul_apply,smul_eq_mul,
    defect,sub_apply,mul_sub]
  change _ - _ * ⟪center I₀ x t z,U z⟫ = _ - _ * ⟪U z,center I₀ x t z⟫
  rw [real_inner_comm]

lemma kernel_bound : ∃ C : ℝ, 0 < C ∧ ∀ y, ‖kernel y‖ ≤ C := by
  obtain ⟨C,h⟩ := bounded kernel_smooth.continuous
    (tendsto_const_nhds.congr' ((tendsto_norm_cocompact_atTop.eventually_ge_atTop 1).mono
      fun y hy => (kernel_zero hy).symm))
  exact ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),fun y => (h y).trans (le_max_right _ _)⟩

lemma primitive_bound {C : ℝ} (h : ∀ y, ‖kernel y‖ ≤ C) (ht : 0 < t) (x z : E) :
    ‖fderiv ℝ (window primitive I₀ x t) z‖ ≤ C := by
  have he : fderiv ℝ (window primitive I₀ x t) z =
      fderiv ℝ primitive (center I₀ x t z) :=
    ContinuousLinearMap.ext fun a => window_diff I₀ primitive_smooth ht x z a
  rw [he,primitive_diff,norm_smul,innerSL_apply_norm]
  let y := center I₀ x t z
  by_cases hy : ‖y‖ ≤ 1
  · exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans (h y)
  change ‖kernel y‖ * ‖y‖ ≤ C
  rw [kernel_zero (le_of_not_ge hy),norm_zero,zero_mul]
  exact (norm_nonneg _).trans (h y)

lemma center_cont (x : E) (t : ℝ) : Continuous (center I₀ x t) := by
  unfold center
  fun_prop

include P in
lemma far_cont (x : E) (t : ℝ) : Continuous (farTerm f x t) :=
  (kernel_smooth.continuous.comp (center_cont x t)).mul
    ((P.smooth.continuous_fderiv (by simp)).clm_apply (center_cont x t))

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
