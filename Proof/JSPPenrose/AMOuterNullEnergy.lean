import JSPPenrose.AMOuterNullCurrent

/-! The regularized twist flux has nonnegative divergence with no boundary error at a vanishing Killing norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 105000



local notation "ι₃" => (𝓡∂ 3)
local notation "ι₁" => 𝓘(ℝ,ℝ)
local notation "∂₃" => mvfderiv (I:=𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
variable {e : AsymptoticEnd X} {L : ℝ} {y : E} {p : X}
    {ℓ : Λ} {u : ℝ} {v : E}

namespace Null

variable (H : Equations R)
include H

lemma identity (x : X) :
    R.u x * (R.N x + 1)^2 * d.vectorDivergence (weighted R) x =
      (R.N x + 1) * square R x + 2 * d.metric.inner x (current R x) (current R x) +
      2 * R.N x * d.metric.inner x (electric R x) (electric R x) + 2 * (aligned R x)^2 := by
  have hh : d.vectorDivergence (combined R) x =
      (R.N x + 1) * d.vectorDivergence (weighted R) x + ∂₃ R.N x (weighted R x) := by
    have hd := (R.regular x).mdifferentiableAt (by simp)
    rw [← combined_product H,d.vectorDivergence_smul (hd.add mdifferentiableAt_const)
      ((weighted_reg H x).mdifferentiableAt (by simp)),mvfderiv_add hd mdifferentiableAt_const,
      mvfderiv_const,add_zero]
    rfl
  have hk := combined_derivative H x
  have he : combined R x = (R.N x + 1) • weighted R x := congrFun (combined_product H).symm x
  rw [he,map_smul,smul_eq_mul] at hk
  have hl := combined_divergence H x
  rw [hh] at hl
  linear_combination (R.N x + 1) * hl - hk

lemma nonnegative (hu : 0 < R.u x) : 0 ≤ d.vectorDivergence (weighted R) x := by
  apply nonneg_of_mul_nonneg_right _ (mul_pos hu (sq_pos_of_pos (pos H x)))
  rw [identity H]
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (pos H x).le (H.square_nonneg x))
    (mul_nonneg (by norm_num) (inner_nonneg d x _)))
    (mul_nonneg (mul_nonneg (by norm_num) (H.active x).2.1) (inner_nonneg d x _)))
    (mul_nonneg (by norm_num) (sq_nonneg _))

lemma stationary (hu : 0 < R.u x) (hz : d.vectorDivergence (weighted R) x = 0) :
    Vanishes R x ∧ ∂₃ R.N x = 0 := by
  have he := identity H x
  rw [hz,mul_zero] at he
  have h₁ := mul_nonneg (pos H x).le (H.square_nonneg x)
  have h₂ := inner_nonneg d x (current R x)
  have h₃ := mul_nonneg (H.active x).2.1 (inner_nonneg d x (electric R x))
  have h₄ := sq_nonneg (aligned R x)
  have hc : current R x = 0 := inner_zero d x _ (by linarith only [he,h₁,h₃,h₄])
  have hn : R.N x = 0 ∨ electric R x = 0 := by
    have hh : R.N x * d.metric.inner x (electric R x) (electric R x) = 0 :=
      le_antisymm (by linarith only [he,h₁,h₂,h₄]) h₃
    exact (mul_eq_zero.mp hh).imp_right fun h => inner_zero d x _ h.le
  have hs : square R x = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith only [he,h₂,h₃,h₄]) (pos H x))
      (H.square_nonneg x)
  refine ⟨H.vanish hs,?_⟩
  have ha : aligned R x = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith only [he,h₁,h₂,h₃]) h₄)
  unfold aligned at ha
  ext v
  rw [zero_apply]
  apply mul_left_cancel₀ hu.ne'
  rw [H.moment,ha,hc]
  rcases hn with h|h <;> simp [h]

end Null

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
