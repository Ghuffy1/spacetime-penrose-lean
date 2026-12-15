import JSPPenrose.SelectedFrontCover

/-! Select the connected component of an open sheet containing the given end. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
    {p : M} {x : ℝ × S}
local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)

variable {U F V K O U' V' F' : Set M} {C κ d : ℝ}
    {altered : SmoothInitialData M} {r : ℝ} {e : OpenPartialHomeomorph M (ℝ × S)}

variable (L : SheetStrip data altered U F V C κ S)

variable {W : Set M} {q : M}

structure SheetComponent (U W : Set M) : Prop where
  open_region : IsOpen U
  base : ∃ p ∈ U, W = connectedComponentIn U p

namespace SheetComponent
variable (h : SheetComponent U W)
include h

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem subset : W ⊆ U := by
  obtain ⟨z,_,rfl⟩ := h.base
  exact connectedComponentIn_subset U z

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem connected : IsConnected W := by
  obtain ⟨z,hz,rfl⟩ := h.base
  exact isConnected_connectedComponentIn_iff.mpr hz

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem open_side : IsOpen W := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  obtain ⟨z,_,rfl⟩ := h.base
  exact h.open_region.connectedComponentIn

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem relative (hp : p ∈ closure W) (hu : p ∈ U) : p ∈ W := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  obtain ⟨z,_,rfl⟩ := h.base
  obtain ⟨x,hx,hxz⟩ := mem_closure_iff.mp hp (connectedComponentIn U p)
    h.open_region.connectedComponentIn (mem_connectedComponentIn hu)
  rw [connectedComponentIn_eq hxz,← connectedComponentIn_eq hx]
  exact mem_connectedComponentIn hu

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem along (hV : IsPreconnected V) (hu : V ⊆ U) (hp : p ∈ V) (hq : q ∈ V) :
    p ∈ W ↔ q ∈ W := by
  obtain ⟨z,_,rfl⟩ := h.base
  constructor
  · intro h'
    rw [connectedComponentIn_eq h']
    exact hV.subset_connectedComponentIn hp hu hq
  intro h'
  rw [connectedComponentIn_eq h']
  exact hV.subset_connectedComponentIn hq hu hp

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem attached_nonempty [PreconnectedSpace M] (hne : U ≠ univ) (hc : closure Fᶜ ⊆ U) :
    (W ∩ F).Nonempty := by
  by_contra he
  have hh : W ⊆ Fᶜ := fun _ hp hf => he ⟨_,hp,hf⟩
  have hs : IsClosed W :=
    isClosed_of_closure_subset (fun _ hp => h.relative hp (hc (closure_mono hh hp)))
  have hw := (show IsClopen W from ⟨hs,h.open_side⟩).eq_univ h.connected.nonempty
  exact hne (eq_univ_of_univ_subset (hw.symm.subset.trans h.subset))

end SheetComponent

end JSPPenrose.FixedProfileJet.ExhaustionData
