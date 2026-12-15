import JSPPenrose.VelocityProduct

/-! Fixed spatial coefficients and the scalar variation parameter. -/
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

omit [T2Space X]

lemma along_reg (hv : Regular V) (hf : C∞ f) : C∞ (along V f) :=
  fun x => (hf x).mvfderiv (hv x) (by simp)

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma along_const (V : SpatialVectorField X) (c : ℝ) :
    along V (fun _ => c) = (0 : X → ℝ) := by
  funext x
  rw [along,mvfderiv_const]
  rfl

lemma Jet.fixed (hf : C∞ f) : Jet (fun _ => f) 0 := by
  intro x n
  have hb : ∀ g : X → ℝ, C∞ g → Base x (fun _ => g) 0 := by
    intro g hg
    exact ⟨Eventually.of_forall (fun y => ⟨contMDiffAt_const,fun _ => hg y⟩),
      Change.fixed (hg x).continuousAt⟩
  induction n generalizing f with
  | zero => exact hb f hf
  | succ n ih =>
    refine ⟨hb f hf,?_⟩
    intro V hv
    rw [show along V (0 : X → ℝ) = 0 from along_const V 0]
    exact ih (along_reg hv hf)

lemma Jet.const (r : ℝ) : Jet (X := X) (fun _ _ => r) 0 := fixed contMDiff_const

lemma Jet.param : Jet (X := X) (fun t _ => t) 1 := by
  intro x n
  have h : Base x (fun t _ => t) 1 :=
    ⟨Eventually.of_forall (fun _ => ⟨contMDiffAt_const,fun _ => contMDiffAt_const⟩), Change.param⟩
  cases n with
  | zero => exact h
  | succ n =>
    refine ⟨h,?_⟩
    intro V _
    rw [show along V (1 : X → ℝ) = 0 from along_const V 1]
    exact ((Jet.const (X := X) 0).congr
      (G := family V (fun t _ => t)) (funext (fun t => (along_const V t).symm)) rfl) x n

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
