import JSPPenrose.SmoothSeam

/-! The port is closed on closed subsets of its own closed half. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior RestCorrection
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {U F V K : Set M} {p q : M}

open SheetDouble
namespace MirrorCollar
variable (D : MirrorCollar data U) {s t : Bool} {z : D.Double} {x : closure U}

local notation "I₃" => (𝓡∂ 3)

theorem closed_port_image {T : Set D.Double} (ht : T ⊆ closure (D.half s)) (hc : IsClosed T) :
    IsClosed (D.port s '' T) := by
  apply isClosed_of_closure_subset
  intro p hp
  have hu : p ∈ closure U := by
    refine closure_minimal ?_ isClosed_closure hp
    rintro _ ⟨z,hz,rfl⟩
    exact (D.port_closure_iff (D.half_source (ht hz))).mp (ht hz)
  have hy : p ∈ (D.port s).target := by
    by_cases hi : p ∈ U
    · exact Or.inl hi
    exact Or.inr (D.front ⟨hu,fun h => hi (interior_subset h)⟩)
  have hh := mem_closure_image ((D.port s).continuousAt_symm hy) hp
  refine ⟨(D.port s).symm p,?_,(D.port s).right_inv hy⟩
  refine closure_minimal ?_ hc hh
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  rwa [(D.port s).left_inv (D.half_source (ht hz))]

theorem exterior_match [T2Space M] {X : Type*} [TopologicalSpace X]
    (A : CollarStrip (D.half s) X) (hK : IsCompact K) (ht : Kᶜ ⊆ U)
    (hs : A.e.source ⊆ (D.port s).source) (hl : D.port s '' A.band ⊆ K) :
    ExteriorMatch A (D.port s) := by
  refine ⟨fun _ hz => D.half_source hz.1,?_,
    D.closed_port_image (fun _ hz => hz.1) (isClosed_closure.sdiff isOpen_interior),?_⟩
  · intro x hx
    exact hs (A.e.map_target (A.box
      ⟨⟨(neg_nonpos.mpr A.left.le).trans hx.1.le,hx.2⟩,mem_univ _⟩))
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro p hp
  by_contra hn
  have hu := ht hn
  have he := (D.port s).right_inv (show p ∈ (D.port s).target from Or.inl hu)
  exact hp ⟨_,⟨D.section_side s hu,fun hh => hn (hl ⟨_,interior_subset hh,he⟩)⟩,he⟩

end MirrorCollar

end JSPPenrose.FixedProfileJet.ExhaustionData
