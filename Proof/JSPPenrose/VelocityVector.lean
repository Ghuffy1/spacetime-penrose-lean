import JSPPenrose.VelocityGram

/-! Smoothness of vector velocities from testing against exact covectors. -/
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

/-- The first variation of a vector field, tested against fixed differentials.
No choice of reference metric enters this definition. -/
def VectorJet (Y : ℝ → SpatialVectorField X) (V : SpatialVectorField X) :=
  ∀ f : X → ℝ, C∞ f → Jet (fun t => along (Y t) f) (along V f)

omit [T2Space X] in
lemma VectorJet.column (h : VectorJet Y V) (P : Local.Window o) (i : J) :
    Jet (fun t y => Velocity.column P (Y t) y i) (fun y => Velocity.column P V y i) :=
  h _ (P.slot_reg i)

lemma regular (h : ∀ f : X → ℝ, C∞ f → C∞ (along V f)) : Regular V := by
  intro x
  obtain ⟨P⟩ := Local.window x
  let B := fun i : J => along V (P.slot i) • P.field i
  have hb (i : J) : Regular (B i) := fun y =>
    (h _ (P.slot_reg i) y).smul_section (P.field_reg i y)
  apply (regular_sum B hb x).congr_of_eventuallyEq
  filter_upwards [P.near] with y hy
  have he : (∑ i, B i) y = V y := by
    rw [Finset.sum_apply]
    exact hy.frame _
  rw [he]

lemma VectorJet.reg (h : VectorJet Y V) : Regular V :=
  regular fun _ hf => (h _ hf).smooth

lemma VectorJet.slices (h : VectorJet Y V) (t : ℝ) : Regular (Y t) :=
  regular fun _ hf => (h _ hf).slices t

omit [T2Space X] in
lemma VectorJet.fixed (h : Regular V) : VectorJet (fun _ => V) 0 := by
  intro f hf
  apply (Jet.fixed (along_reg h hf)).congr rfl
  funext y
  change 0 = δ f y 0
  rw [map_zero]

omit [T2Space X] in
lemma fixed_lift (P : Local.Window o) (hy : P.Flat y) (V : SpatialVectorField X)
    (p : SpatialTangent y →L[ℝ] ℝ) :
    ∑ i, column P V y i * p (P.field i y) = p (V y) := by
  simpa only [column,map_sum,map_smul,smul_eq_mul] using congrArg p (hy.frame (V y))


end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
