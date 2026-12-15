import JSPPenrose.AMOuterSigmaEnclose

/-! An annulus common to the entire increasing family of weak support regions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


variable [T2Space M] {I O H : Set M} {f : M → ℝ} {ν m z ε δ L : ℝ} {n : ℕ}

structure Room (data : SmoothInitialData M) (s l k : ℝ) (I O H : Set M) : Prop where
  gap : l < k
  inner : IsCompact I
  outer : IsCompact O
  seed : I ⊆ supportRegion data s l H
  wall : supportRegion data s k H ⊆ interior O
  fits : O ⊆ interior H
  free : band I O ⊆ (𝓡∂ 3).interior M

theorem Room.shell (h : Room data s l k I O H) (hl : l ≤ t) (ht : t ≤ k) :
    Shell I O (supportRegion data s t H) H :=
  ⟨h.inner,h.outer,h.seed.trans (supportRegion_mono _ _ _ hl),
    (supportRegion_mono data s H ht).trans h.wall, h.fits.trans interior_subset,h.free⟩

theorem Room.compact (h : Room data s l k I O H) (ht : t ≤ k) :
    IsCompact (supportRegion data s t H) :=
  h.outer.of_isClosed_subset (supportRegion_closed _ _ _ _)
    ((supportRegion_mono data s H ht).trans (h.wall.trans interior_subset))

theorem Room.nested [SigmaCompactSpace M] (h : Room data s l k I O H) (hl : l ≤ t)
    (ht : t ≤ k) (ha : t < r) :
    supportRegion data s t H ⊆ interior (supportRegion data s r H) :=
  strict_inside ha (supportRegion_closed _ _ _ _) (supportRegion_bound _ _ _ _)
    ((supportRegion_mono data s H ht).trans (h.wall.trans (interior_subset.trans h.fits)))
    ((h.shell hl ht).front (h.compact ht))

theorem Room.regular_closed [SigmaCompactSpace M] (h : Room data s l k I O H)
    (hf : FreeLevel data s k) :
    closure (interior (supportRegion data s k H)) = supportRegion data s k H := by
  refine Subset.antisymm (closure_minimal interior_subset (supportRegion_closed _ _ _ _))
    ((hf _ (h.compact le_rfl) (h.wall.trans (interior_subset.trans h.fits))).trans
      (closure_mono ?_))
  apply iUnion₂_subset
  intro t ht
  have ha := max_lt h.gap ht
  exact (supportRegion_mono data s H (le_max_right l t)).trans
    (h.nested (le_max_left _ _) ha.le ha)

theorem room_interior (hl : l < k) (hc : IsCompact (supportRegion data s k H))
    (hk : supportRegion data s k H ⊆ interior H)
    (hi : H ⊆ (𝓡∂ 3).interior M) : ∃ O, Room data s l k ∅ O H := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨O,hO,ho,ho'⟩ := exists_compact_between hc isOpen_interior hk
  exact ⟨O,hl,isCompact_empty,hO,empty_subset _,ho,ho',
    fun _ hp => hi (interior_subset (ho' hp.1))⟩

open TopologicalSpace
variable {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
  {σ : HorizonSign} {μ b : ℝ}

theorem room_search (hi : SearchInterval data B σ μ b H) (hk : -b < k) (hn : k < 0) :
    ∃ I O, Room data σ.factor (-b) k I O H := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨I,hI,hin,his⟩ := exists_compact_between (assigned_compact data σ B)
    isOpen_interior (hi _ le_rfl (hk.trans hn)).contains
  obtain ⟨O,hO,hout,hsep,hfit⟩ := (hi k hk.le hn).thick_room
  refine ⟨I,O,hk,hI,hO,his.trans interior_subset,hout,hfit,?_⟩
  intro p hp
  apply ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mpr
  intro hbd
  exact (assigned_cover σ B hbd).elim (fun h' => hp.2 (hin h'))
    (Set.disjoint_left.mp hsep hp.1)

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
