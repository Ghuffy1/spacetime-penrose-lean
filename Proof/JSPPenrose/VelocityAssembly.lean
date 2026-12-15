import JSPPenrose.VelocityVector

/-! Coordinate velocities assemble into a smooth global vector field by exact differential testing. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Velocity
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000

open Feasible Parallel ContinuousLinearMap
variable {n : ℕ} {F G : ℝ → X → ℝ} {a b c : X → ℝ}
local notation "SD" => ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

local notation "J" => SpatialIndex
local notation "𝑔" => d.metric.inner
variable {o : X} {P : Local.Window o} {D : ℝ → SmoothInitialData X} {A : Operator X}
  {Y Z : ℝ → SpatialVectorField X} {U : SpatialVectorField X}

omit [T2Space X] in
lemma vector_admits (P : Local.Window o) (h : ∀ i : J,
    Admits o (fun t y => column P (Y t) y i)) (hf : C∞ f) :
    Admits o (fun t => along (Y t) f) := by
  apply (Admits.sum Finset.univ (fun i =>
      (h i).mul ((Jet.fixed (along_reg (P.field_reg i) hf)).admits o))).local_eq
  filter_upwards [P.near] with y hy t
  exact fixed_lift P hy (Y t) (δ f y)

omit [T2Space X] in
lemma vector_rate (P : Local.Window o) (h : ∀ i : J,
    Admits o (fun t y => column P (Y t) y i)) :
    ∃ v : SpatialTangent o, ∀ f : X → ℝ, C∞ f →
      Change (fun t => along (Y t) f) o (δ f o v) := by
  choose a ha using h
  refine ⟨∑ i, a i o • P.field i o,?_⟩
  intro f hf
  have hk (i : J) :
      Change (fun t y => column P (Y t) y i * along (P.field i) f y) o
        (a i o * along (P.field i) f o) :=
    ((((ha i).self_of_nhds 0).base.derivative).mul
      (Change.fixed ((along_reg (P.field_reg i) hf o).continuousAt))).congr (by ring)
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  apply (Change.sum Finset.univ hk).local_eq
  · filter_upwards [P.near] with y hy
    exact fixed_lift P hy (Y 0) (δ f y)
  filter_upwards [tendsto_snd.eventually P.near] with p hp
  exact fixed_lift P hp (Y p.1) (δ f p.2)

lemma vector_exists (h : ∀ o (P : Local.Window o) (i : J),
    Admits o (fun t y => column P (Y t) y i)) : ∃ V, VectorJet Y V := by
  let P := fun o : X => Classical.choice (Local.window o)
  choose V hV using fun o => vector_rate (P o) (h o (P o))
  refine ⟨V,?_⟩
  intro f hf
  exact of_local (fun o => vector_admits (P o) (h o (P o)) hf) (fun y => hV y f hf)

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
