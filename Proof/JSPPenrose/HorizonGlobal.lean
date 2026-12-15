import JSPPenrose.HorizonClosedGraph

/-! From calibrated static data to a proper closed graph on the full original space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000


set_option maxHeartbeats 2500000
variable {P : Static M} {m : ℝ} {S : Slice P} {C : P.Isotropic m}

namespace Patch
variable (D : Patch S) {z : SpatialPoint}

open SchwarzschildGraph Static.Isotropic.Realization

variable {D} {future : Bool}

open Kruskal
variable {F : Static.Isotropic.Realization S C} {g : SpatialPoint → Kruskal.Space}

variable {X : Type*} [TopologicalSpace X] {i : M → X} {x : X}

end Patch

namespace Ambient
variable {X : Type*} [TopologicalSpace X] [T2Space X] [NoncompactSpace X]
  [SigmaCompactSpace M] [Nonempty M] (B : Ambient P X ((1 / (4*m))^2))

theorem closed_rigidity (hm : 0 < m) (J : (cone P (B.calibrate hm)).EuclideanEnd)
    (S : Slice P) (ht : S.twistFree) (L : Patch.Atlas S m B.j) :
    Set.range B.j = B.I ∧ ∃ (C : P.Isotropic m) (F : Static.Isotropic.Realization S C)
      (A : X → Kruskal.Space), Patch.ClosedGraph F B.j A := by
  obtain ⟨he,C,⟨F⟩⟩ := B.open_rigidity hm J S ht
  obtain ⟨A,hA⟩ := Patch.close (B := B) F (B.calibrate hm) L
  exact ⟨he,C,F,A,hA⟩

end Ambient
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
