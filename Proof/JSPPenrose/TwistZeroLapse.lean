import JSPPenrose.TwistZeroFourth

/-! The original horizon integrand is locally bounded on any open zero-lapse face. -/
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

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

open EmbeddedSurface
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
variable {T : Type*} [TopologicalSpace T] [ChartedSpace SurfacePoint T] [IsManifold (𝓡 2) ∞ T]
  {Y : EmbeddedSurface X T} {p : T}
  {n : ∀ p, SpatialTangent (Y.map p)} {σ : T → Bool} {m : ℝ}
  {f : X → ℝ}

open SchwarzschildGraph
variable (H : Equations R) (L : Patch.SignedSurface Y R n σ m)

variable (cover : Set.range Y.map = (𝓡∂ 3).boundary X)
  (hm : 0 < m) (h0 : ∀ᶠ z in 𝓝 p, R.u (Y.map z) = 0)

include L cover hm h0

include H

theorem zero_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 (Y.map p), defect R x ≤ C := by
  obtain ⟨⟨A,hA,ha⟩,⟨B,hB,hb⟩⟩ := both_fourth H L cover hm h0
  have hs : ∀ᶠ y in 𝓝 (Y.map p), A * R.u y ^ 2 < 1/2 := by
    have hh : Continuous (fun y => A * R.u y ^ 2) := continuous_const.mul (R.lapse.continuous.pow 2)
    exact hh.continuousAt.eventually (gt_mem_nhds (by simp [h0.self_of_nhds]))
  refine ⟨4*B,by positivity,?_⟩
  filter_upwards [ha,hb,hs] with y hy hn hy'
  by_cases he : R.N y = 0
  · rw [defect,he,zero_pow (by decide : (2:ℕ) ≠ 0),div_zero]
    positivity
  have hl : R.u y ^ 2 / 2 ≤ R.N y := by
    change |d.metric.inner y (R.Y y) (R.Y y)| ≤ _ at hy
    rw [Potentials.N]
    linarith only [(le_abs_self _).trans hy,mul_le_mul_of_nonneg_right hy'.le (sq_nonneg (R.u y))]
  rw [defect,div_le_iff₀ (sq_pos_of_ne_zero he)]
  refine hn.trans ?_
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2) hB.le]

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
