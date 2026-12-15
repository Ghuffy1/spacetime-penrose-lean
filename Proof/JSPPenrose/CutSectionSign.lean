import JSPPenrose.CutSectionOld

/-! Old components are clopen on the new boundary, so their chosen signs descend to the exterior component space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum WallExterior
open scoped Classical
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {e : AsymptoticEnd X}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace Section
variable (P : Section X)
variable {e' : AsymptoticEnd P.Outside} {a : Set P.Outside}
  {x : X} {y : P.Outside}

open SmoothInitialData
def old := {z : BoundaryPoint P.Outside | (𝓡∂ 3).IsBoundaryPoint z.val.val}

theorem clopen : IsClopen P.old := by
  let r : BoundaryPoint P.Outside → X := fun z => z.val.val
  have hr : Continuous r := continuous_subtype_val.comp continuous_subtype_val
  have hc : IsClosed ((𝓡∂ 3).boundary X) := (𝓡∂ 3).isClosed_boundary (n:=∞) (by simp)
  refine ⟨hc.preimage hr,isOpen_iff_mem_nhds.mpr ?_⟩
  intro z hz
  have hp : P.f z.val.val = 0 := (P.boundary _).mp z.property
  have he := P.wall_side (p := ⟨z.val.val,hz⟩) hp
  apply mem_of_superset ((hr.tendsto z).eventually he)
  intro y hy
  apply ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint y.val.val).mpr
  intro h
  exact ((P.boundary _).mp y.property).not_gt (hy.2.mpr h)

theorem old_same {z w : BoundaryPoint P.Outside}
    (hz : z ∈ P.old) (hw : w ∈ P.old) (he : ConnectedComponents.mk z = ConnectedComponents.mk w) :
    ConnectedComponents.mk (⟨z.val.val,hz⟩ : BoundaryPoint X) =
      ConnectedComponents.mk (⟨w.val.val,hw⟩ : BoundaryPoint X) := by
  have hh := P.clopen.connectedComponent_subset hw
  let A := connectedComponent w
  let H : A → BoundaryPoint X := fun y => ⟨y.val.val.val,hh y.property⟩
  have hc : Continuous H :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  let x : A := ⟨z,ConnectedComponents.coe_eq_coe'.mp he⟩
  let y : A := ⟨w,mem_connectedComponent⟩
  let : ConnectedSpace A := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have h : x ∈ connectedComponent y := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  exact ConnectedComponents.coe_eq_coe'.mpr (hc.mapsTo_connectedComponent y h)

theorem signs (σ : ConnectedComponents (BoundaryPoint X) → HorizonSign) :
    ∃ τ : ConnectedComponents (BoundaryPoint P.Outside) → HorizonSign,
    ∀ z : BoundaryPoint P.Outside, ∀ hz : z ∈ P.old,
      τ (ConnectedComponents.mk z) = σ (ConnectedComponents.mk ⟨z.val.val,hz⟩) := by
  have h (C : ConnectedComponents (BoundaryPoint P.Outside)) :
      ∃ s : HorizonSign, ∀ z : BoundaryPoint P.Outside, ∀ hz : z ∈ P.old,
      ConnectedComponents.mk z = C → s = σ (ConnectedComponents.mk ⟨z.val.val,hz⟩) := by
    by_cases he : ∃ w ∈ P.old, ConnectedComponents.mk w = C
    · obtain ⟨w,hw,rfl⟩ := he
      exact ⟨σ (ConnectedComponents.mk ⟨w.val.val,hw⟩),fun z hz h =>
        congrArg σ (P.old_same hw hz h.symm)⟩
    · exact ⟨.future,fun z hz h => (he ⟨z,hz,h⟩).elim⟩
  choose τ hτ using h
  exact ⟨τ,fun z hz => hτ _ z hz rfl⟩

end Section
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
