import JSPPenrose.AMOuterCoframePair
import JSPPenrose.AMOuterCoframeCombine

/-! A normalized parallel time axis and spatial axes from null directions at infinity. -/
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

open scoped Develop.Instances RealInnerProductSpace
local notation "I" => SpatialIndex
local notation "𝓕" => cocompact SpatialPoint
local notation "C" => e.toSmoothCoordinateChart
local notation "D" => fderiv ℝ
variable {T : Potentials d} {t : ℝ} {w : E} {c : SmoothCoordinateChart X}

variable [T2Space X] [ConnectedSpace X]

theorem coframe (A : End e d) (he : (𝓡∂ 3).boundary X = ∅)
    (h : ∀ w : E, ‖w‖ = 1 → ∃ R : Potentials d, (∀ x, 0 < R.u x) ∧
      (∀ x, d.gradient R.u x = -(shape d x (R.Y x))) ∧
      (∀ x v, d.connection R.Y x v = -(R.u x • shape d x v)) ∧
      Falloff (R.u ∘ e.chart.symm) 1 ∧
      Falloff (e.toSmoothCoordinateChart.vectorInCoordinates R.Y) w) :
    Nonempty (Coframe e d) := by
  have unit (i : I) : ‖spatialDirection i‖ = 1 := by simp [spatialDirection]
  have axes (w : E) (hw : ‖w‖ = 1) :
      ∃ R : Potentials d, (∀ x, 0 < R.u x) ∧ ParallelAxis e R 1 w := by
    obtain ⟨R,hp,gh,ch,hl,hy⟩ := h w hw
    exact ⟨R,hp,gh,ch,hl.limit,hy.limit⟩
  choose P hP hp using (fun i => axes _ (unit i))
  choose Q hQ hq using (fun i => axes _ ((norm_neg _).trans (unit i)))
  let T := ParallelAxis.sum (ParallelAxis.scale (1/2) (P 0)) (ParallelAxis.scale (1/2) (Q 0))
  let S (i : I) := ParallelAxis.sum (ParallelAxis.scale (1/2) (P i)) (ParallelAxis.scale (-1/2) (Q i))
  have ht : ParallelAxis e T 1 0 := by
    have h₀ := ((hp 0).scaled (1/2)).plus ((hq 0).scaled (1/2))
    rw [smul_neg,add_neg_cancel,show (1:ℝ)/2 * 1 + 1/2 * 1 = 1 by norm_num] at h₀
    exact h₀
  have hs (i : I) : ParallelAxis e (S i) 0 (spatialDirection i) := by
    have h₁ := ((hp i).scaled (1/2)).plus ((hq i).scaled (-1/2))
    rw [show (1:ℝ)/2 * 1 + -1/2 * 1 = 0 by norm_num,
      show ((1:ℝ)/2) • spatialDirection i + (-1/2:ℝ) • -spatialDirection i =
        spatialDirection i by module] at h₁
    exact h₁
  refine ⟨T,S,?_,ht,hs,?_,?_,?_⟩
  · intro x
    change 0 < 1/2 * (P 0).u x + 1/2 * (Q 0).u x
    exact add_pos (mul_pos (by norm_num) (hP 0 x)) (mul_pos (by norm_num) (hQ 0 x))
  · intro x
    rw [ht.pairing ht A.decay he x]
    simp
  · intro x i
    rw [ht.pairing (hs i) A.decay he x]
    simp
  intro x i j
  rw [(hs i).pairing (hs j) A.decay he x]
  simp [spatialDirection,EuclideanSpace.inner_single_left,PiLp.single_apply,eq_comm]

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
