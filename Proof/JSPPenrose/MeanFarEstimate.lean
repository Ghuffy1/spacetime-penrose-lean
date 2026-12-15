import JSPPenrose.MeanFarWindow

/-! Bound the ordinary Laplace test by the exact exterior flux and the total inverse-square error. -/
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


lemma outside_center (ht : 0 < t) (hx : ‖x‖ ≤ 4*t) (hz : z ∉ ball (0:E) (5*t)) :
    1 ≤ ‖center I₀ x t z‖ := by
  rw [mem_ball,dist_zero_right,not_lt] at hz
  change 1 ≤ ‖t⁻¹ • (z - x)‖
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht).le,le_inv_mul_iff₀ ht]
  linarith [norm_sub_norm_le z x]

include P

lemma defect_cont : Continuous (fun y => ‖defect f U y‖) :=
  ((P.smooth.continuous_fderiv (by simp)).sub ((euclidean E).continuous.comp P.vector)).norm

lemma far_integrable (ht : 0 < t) (hx : ‖x‖ ≤ 4*t) : Integrable (farTerm f x t) := by
  apply (far_cont P x t).integrable_of_hasCompactSupport
  apply (isCompact_closedBall 0 (5*t)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra hn
  have hh := outside_center ht hx (z := z) (fun h => hn (ball_subset_closedBall h))
  exact hz (by simp only [farTerm,kernel_zero hh,zero_mul])

lemma far_test {C : ℝ} (hC : 0 < C) (hb : ∀ y, ‖kernel y‖ ≤ C)
    (ht : 0 < t) (hx : ‖x‖ ≤ 4*t) :
    ‖(∫ z, farTerm f x t z) - (∫ z, fderiv ℝ (window primitive I₀ x t) z (U z))‖ ≤
      C * ∫ z in ball (0:E) (5*t), ‖defect f U z‖ := by
  let Q := fun z => ‖defect f U z‖
  let Z := ball (0:E) (5*t)
  have hi : Integrable (Z.indicator Q) :=
    (ball_total (defect_cont P) (5*t)).integrable_indicator measurableSet_ball
  have hg := integrable_test (window_smooth I₀ primitive_smooth x t)
    (window_compact I₀ primitive_compact ht x) P.vector
  rw [← integral_sub (far_integrable P ht hx) hg]
  refine (norm_integral_le_of_norm_le (hi.const_mul C) ?_).trans_eq ?_
  · filter_upwards with z
    rw [far_identity _ _ _ _ ht,norm_mul]
    let y := center I₀ x t z
    by_cases hy : 1 ≤ ‖y‖
    · rw [kernel_zero hy,norm_zero,zero_mul]
      exact mul_nonneg hC.le (indicator_nonneg (fun z _ => norm_nonneg _) _)
    have hz : z ∈ Z := Classical.byContradiction fun h => hy (outside_center ht hx h)
    rw [indicator_of_mem hz]
    exact mul_le_mul (hb y) ((le_opNorm _ y).trans
      (mul_le_of_le_one_right (norm_nonneg _) (le_of_not_ge hy))) (norm_nonneg _) hC.le
  rw [integral_const_mul,integral_indicator measurableSet_ball]

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
