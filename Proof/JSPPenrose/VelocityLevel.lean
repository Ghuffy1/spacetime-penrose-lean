import JSPPenrose.SecantConstraint

/-! A spatial derivative of a first variation is tested against a fixed smooth vector field. -/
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

def along (V : SpatialVectorField X) (f : X → ℝ) (x : X) := δ f x (V x)

def family (V : SpatialVectorField X) (F : ℝ → X → ℝ) := fun t => along V (F t)

structure Base (x : X) (F : ℝ → X → ℝ) (a : X → ℝ) : Prop where
  reg : ∀ᶠ y in 𝓝 x, SD a y ∧ ∀ t, SD (F t) y
  derivative : Change F x (a x)

/-- At depth n the parameter difference quotients commute with up to n
spatial differentiations, including at moving test points. -/
def Level (x : X) : ℕ → (ℝ → X → ℝ) → (X → ℝ) → Prop
  | 0, F, a => Base x F a
  | n+1, F, a => Base x F a ∧
      ∀ V : SpatialVectorField X, Regular V → Level x n (family V F) (along V a)

def Jet (F : ℝ → X → ℝ) (a : X → ℝ) := ∀ x n, Level x n F a

omit [T2Space X] in
lemma Level.base (h : Level x n F a) : Base x F a := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

omit [T2Space X] in
lemma Level.step (h : Level x (n+1) F a) (hv : Regular V) :
    Level x n (family V F) (along V a) := h.2 V hv

omit [T2Space X] in
lemma Level.lower (h : Level x (n+1) F a) : Level x n F a := by
  induction n generalizing F a with
  | zero => exact h.base
  | succ n ih => exact ⟨h.base,fun _ r => ih (h.step r)⟩

omit [T2Space X] in
lemma Jet.rate (h : Jet F a) (x : X) : Change F x (a x) :=
  (h x 0).base.derivative

omit [T2Space X] in
lemma Jet.smooth (h : Jet F a) : C∞ a :=
  fun x => (h x 0).base.reg.self_of_nhds.1

omit [T2Space X] in
lemma Jet.slices (h : Jet F a) (t : ℝ) : C∞ (F t) :=
  fun x => (h x 0).base.reg.self_of_nhds.2 t

omit [T2Space X] in
lemma Jet.diff (h : Jet F a) (hv : Regular V) : Jet (family V F) (along V a) :=
  fun y k => (h y (k+1)).step hv

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
