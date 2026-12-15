import JSPPenrose.VelocityFixed

/-! Local reparameterization of a family retaining smooth spatial slices. -/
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

variable {k : ℝ → ℝ}

omit [T2Space X]

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma Base.reparam (h : Base x F a) (hk : k =ᶠ[𝓝 0] id) :
    Base x (fun t => F (k t)) a := by
  have he : k 0 = 0 := hk.self_of_nhds
  refine ⟨h.reg.mono (fun _ r => ⟨r.1,fun t => r.2 (k t)⟩),?_,?_⟩
  · rw [he]
    exact h.derivative.base
  apply h.derivative.limit.congr'
  filter_upwards [tendsto_fst.eventually (hk.filter_mono nhdsWithin_le_nhds)]
    with p hp
  rw [he,hp,id_eq]

lemma Level.reparam (h : Level x n F a) (hk : k =ᶠ[𝓝 0] id) :
    Level x n (fun t => F (k t)) a := by
  induction n generalizing F a with
  | zero => exact h.base.reparam hk
  | succ n ih => exact ⟨h.base.reparam hk,fun _ hv => ih (h.step hv)⟩

lemma Jet.reparam (h : Jet F a) (hk : k =ᶠ[𝓝 0] id) :
    Jet (fun t => F (k t)) a := fun x n => (h x n).reparam hk

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
