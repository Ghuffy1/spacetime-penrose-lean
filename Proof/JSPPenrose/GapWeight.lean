import JSPPenrose.GapFirstTouch

/-! A squared cutoff for the moving balls and the local transfer needed at a contact point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


def weight (a : SpatialPoint) (R : ℝ) (x : SpatialPoint) := (R^2 - ‖x-a‖^2)^2

theorem weight_continuous : Continuous (weight a R) := by unfold weight; fun_prop
theorem weight_nonneg (a : SpatialPoint) (R : ℝ) (x : SpatialPoint) : 0 ≤ weight a R x :=
  sq_nonneg _

theorem inside_of_weight (hx : x ∈ closedBall a R) (hp : 0 < weight a R x) : x ∈ ball a R := by
  apply mem_ball.mpr
  refine (mem_closedBall.mp hx).lt_of_ne fun he => hp.ne' ?_
  rw [dist_eq_norm] at he
  simp [weight,he]

theorem weight_bound (hx : x ∈ closedBall a R) : weight a R x ≤ R^4 := by
  rw [mem_closedBall,dist_eq_norm] at hx
  have hl := pow_le_pow_left₀ (norm_nonneg _) hx 2
  exact (pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_self _ (sq_nonneg _)) 2).trans_eq
    (by ring)

theorem weight_room (hA : A ⊆ closedBall a R) (hd : d * R^4 ≤ R) (hd' : 0 ≤ d) :
    Within A (weight a R) d (closedBall a (2*R)) := by
  intro x hx y hy
  apply mem_closedBall.mpr
  calc dist y a
    _ ≤ dist y x + dist x a := dist_triangle _ _ _
    _ ≤ d * R^4 + R := add_le_add ((mem_closedBall.mp hy).trans
      (mul_le_mul_of_nonneg_left (weight_bound (hA hx)) hd')) (mem_closedBall.mp (hA hx))
    _ ≤ 2*R := by linarith

def Transfers (data : SmoothInitialData M) (c : SmoothCoordinateChart M)
    (s l k : ℝ) (a : SpatialPoint) (R : ℝ) : Prop :=
  ∃ d > (0:ℝ), ∀ t ∈ Ioc 0 d, ∀ x ∈ ball a R, ∀ y : SpatialPoint,
    dist y x = t * weight a R x → ∀ φ : SpatialPoint → ℝ,
      ContDiffAt ℝ 2 φ y → grad φ y ≠ 0 → k ≤ chartExpansion data c s φ y →
        ∃ F : SpatialPoint → SpatialPoint, F x = y ∧ ContinuousAt F x ∧
          (∀ᶠ z in 𝓝 x, F z ∈ closedBall z (t * weight a R z)) ∧
          ContDiffAt ℝ 2 (φ ∘ F) x ∧ grad (φ ∘ F) x ≠ 0 ∧ l < chartExpansion data c s (φ ∘ F) x

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
