import JSPPenrose.FeasibleSlot
import JSPPenrose.VariationBalance

/-! The strictly conformal variation supplies the positivity condition for separation, regardless of its bounded area and energy terms. -/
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

namespace Feasible
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000
local notation "E" => SpatialPoint
local notation "𝓕" => Filter.cocompact E
open BoundaryPoint

namespace Potential
variable (A : Potential e d)


variable {T I : Type*} {U : Submodule ℝ (Slots d ⊕ T ⊕ I → ℝ)}

/-- Membership of the variation of the metric by the strict conformal potential.
The final coordinate records the net area and energy response on the cuts. -/
def StrictIn (U : Submodule ℝ (Slots d ⊕ T ⊕ I → ℝ)) : Prop :=
  ∃ k : I → ℝ, Bdd k ∧ join A.response (join (fun _ => 4) k) ∈ U

lemma strong [ConnectedSpace X] (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty)
    (h : A.StrictIn U) : Strong U := by
  obtain ⟨k,hk,hU⟩ := h
  exact ⟨_,_,_,hU,A.bounded hd hc,constant _,hk,A.positive_slot,
    ⟨4,by norm_num,fun _ => le_rfl⟩⟩

end Potential
end Feasible
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
