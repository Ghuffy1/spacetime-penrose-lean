import JSPPenrose.FeasibleCompact
import JSPPenrose.FeasibleEnergy

/-! First order changes in the null expansion, together with compact control and an exterior estimate, imply strict nonlinear feasibility. -/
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

open Patch
variable {c : X → E} {u : E}

variable {D : ℝ → SmoothInitialData X} {a : Slots d → ℝ} {K : Set X}

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] {θ : T → ℝ}
  {Y : T → BoundaryPoint X} {σ : ConnectedComponents (BoundaryPoint X) → HorizonSign}

def faceScore (D : ℝ → SmoothInitialData X) (Y : T → BoundaryPoint X)
    (σ : ConnectedComponents (BoundaryPoint X) → HorizonSign) (s : ℝ) (p : T) :=
  -(D s).boundaryUnitNormal.nullExpansion (σ (ConnectedComponents.mk (Y p))) (Y p)

structure FaceChange (D : ℝ → SmoothInitialData X) (Y : T → BoundaryPoint X)
    (σ : ConnectedComponents (BoundaryPoint X) → HorizonSign) (θ : T → ℝ) : Prop where
  cover : Function.Surjective Y
  initial : ∀ p, faceScore D Y σ 0 p = 0
  expansion : ∀ p, Change (faceScore D Y σ) p (θ p)

omit [T2Space X] in
theorem FaceChange.trapped (H : FaceChange D Y σ θ) (hp : Positive θ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x : BoundaryPoint X,
      (D s).boundaryUnitNormal.nullExpansion (σ (ConnectedComponents.mk x)) x < 0 := by
  obtain ⟨ε,hε,h⟩ := hp
  have hh := Change.uniform (F := faceScore D Y σ) (A := θ) isCompact_univ
    (fun p _ => H.expansion p) (fun _ _ => Eventually.of_forall fun p => (H.initial p).ge)
    (fun p _ _ => hε.trans_le (h p))
  filter_upwards [hh] with s hs x
  obtain ⟨p,rfl⟩ := H.cover x
  exact neg_pos.mp (hs p (mem_univ p))

/-- It suffices to control the exterior for directions with positive value at the end point. -/
def TailStrict (D : ℝ → SmoothInitialData X) (a : Slots d → ℝ) : Prop :=
  0 < a none → ∃ K : Set X, IsCompact K ∧
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∉ K, StrictAt (D s) x

omit [T2Space X] in
theorem ConstraintChange.global (H : ConstraintChange D w a) (ht : TailStrict D a)
    (hw : ∀ x, 0 < w x) (ha : Positive a) (hd : d.SatisfiesDominantEnergyCondition) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x, StrictAt (D s) x := by
  obtain ⟨ε,hε,h⟩ := ha
  obtain ⟨L,hL,h'⟩ := ht (hε.trans_le (h none))
  filter_upwards [h',H.compact hw ⟨ε,hε,h⟩ hd hL] with s h1 h2 x
  by_cases hx : x ∈ L
  · exact h2 x hx
  exact h1 x hx

end Feasible
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
