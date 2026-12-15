module

public import JSPPenrose.WallExteriorSurfaceArea
public import JSPPenrose.EnclosingSurface

/-!
Filling the removed nonpositive side of a closed exterior turns an
enclosure of its new boundary into an enclosure in the original
ambient manifold. The image cut retains exactly the same area.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.WallExterior

noncomputable section

open Filter Function Manifold Set
open scoped Classical ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  (function : M → ℝ)
  (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
  (hinterior : Side function)
  (hregular : ∀ point, function point = 0 → mvfderiv (I := 𝓡∂ 3) function point ≠ 0)

def filledRegion (region : Set (Retained function)) : Set M :=
  {point | function point ≤ 0} ∪ (Subtype.val '' region)

theorem filledRegion_isCompact {region : Set (Retained function)} (hregion : IsCompact region)
    (hremoved : IsCompact {point : M | function point ≤ 0}) :
    IsCompact (filledRegion function region) :=
  hremoved.union (hregion.image continuous_subtype_val)

include hsmooth in
theorem filledRegion_isClosed {region : Set (Retained function)} (hregion : IsClosed region) :
    IsClosed (filledRegion function region) := by
  have hretainedClosed : IsClosed {point : M | 0 ≤ function point} :=
    isClosed_le continuous_const hsmooth.continuous
  exact (isClosed_le hsmooth.continuous continuous_const).union
    (hretainedClosed.isClosedMap_subtype_val region hregion)

theorem point_mem_filledRegion_iff (region : Set (Retained function)) (point : Retained function)
    (hpositive : 0 < function point.val) :
    point.val ∈ filledRegion function region ↔ point ∈ region := by
  constructor
  · rintro (hnonpositive | himage)
    · exact (not_le_of_gt hpositive hnonpositive).elim
    · obtain ⟨other, hother, hequal⟩ := himage
      have hpoint : other = point := Subtype.ext hequal
      exact hpoint ▸ hother
  · intro hpoint
    exact Or.inr ⟨point, hpoint, rfl⟩

theorem mem_interior_filledRegion_of_relative_interior (region : Set (Retained function))
    (point : Retained function) (hinteriorPoint : point ∈ interior region) :
    point.val ∈ interior (filledRegion function region) := by
  have hneighborhood : region ∈ 𝓝 point := mem_interior_iff_mem_nhds.mp hinteriorPoint
  obtain ⟨neighborhood, hneighborhood, hsubset⟩ :=
    (mem_nhds_subtype {point : M | 0 ≤ function point} point region).mp hneighborhood
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset hneighborhood
  intro other hother
  by_cases hnonpositive : function other ≤ 0
  · exact Or.inl hnonpositive
  · have hpositive : 0 < function other := lt_of_not_ge hnonpositive
    exact Or.inr ⟨⟨other, hpositive.le⟩, hsubset hother, rfl⟩

include hsmooth in
theorem frontier_filledRegion_subset {region : Set (Retained function)} (hregion : IsClosed region)
    {cut : Set (Retained function)} (hfrontier : frontier region ⊆ cut)
    (hboundary : {point : Retained function | function point.val = 0} ⊆ region) :
    frontier (filledRegion function region) ⊆ Subtype.val '' cut := by
  intro point hpoint
  have hfilled : point ∈ filledRegion function region :=
    (filledRegion_isClosed function hsmooth hregion).frontier_subset hpoint
  have hnonnegative : 0 ≤ function point := by
    by_contra hnegative
    have hnegative' : function point < 0 := lt_of_not_ge hnegative
    have hin : point ∈ interior (filledRegion function region) := by
      apply interior_mono (s := {point : M | function point < 0})
        (fun other (h : function other < 0) =>
          show other ∈ filledRegion function region from Or.inl (show function other ≤ 0 from h.le))
      rw [(isOpen_lt hsmooth.continuous continuous_const).interior_eq]
      exact hnegative'
    exact hpoint.2 hin
  let retained : Retained function := ⟨point, hnonnegative⟩
  have hretained : retained ∈ region := by
    by_cases hzero : function point = 0
    · exact hboundary hzero
    · have hpositive : 0 < function point := lt_of_le_of_ne hnonnegative (Ne.symm hzero)
      exact (point_mem_filledRegion_iff function region retained hpositive).mp hfilled
  have hrelativeFrontier : retained ∈ frontier region := by
    refine ⟨subset_closure hretained, ?_⟩
    intro hrelativeInterior
    exact hpoint.2 (mem_interior_filledRegion_of_relative_interior function region retained hrelativeInterior)
  exact ⟨retained, hfrontier hrelativeFrontier, rfl⟩

include hsmooth in
theorem filledRegion_regular
    {region : Set (Retained function)} (hclosed : IsClosed region)
    (hregion : closure (interior region) = region)
    (hboundary : {point : Retained function | function point.val = 0} ⊆ region) :
    closure (interior (filledRegion function region)) = filledRegion function region := by
  apply Subset.antisymm (filledRegion_isClosed function hsmooth hclosed).closure_interior_subset
  have himageClosure (point : Retained function) (hpoint : point ∈ region) :
      point.val ∈ closure (interior (filledRegion function region)) := by
    have hrelative : point ∈ closure (interior region) := by rwa [hregion]
    have himage : point.val ∈ closure ((Subtype.val : Retained function → M) '' interior region) :=
      image_closure_subset_closure_image continuous_subtype_val ⟨point, hrelative, rfl⟩
    apply closure_mono (s := (Subtype.val : Retained function → M) '' interior region) ?_ himage
    rintro _ ⟨other, hother, rfl⟩
    exact mem_interior_filledRegion_of_relative_interior function region other hother
  intro point hpoint
  rcases hpoint with hnonpositive | himage
  · change function point ≤ 0 at hnonpositive
    rcases lt_or_eq_of_le hnonpositive with hnegative | hzero
    · apply subset_closure
      apply interior_mono (s := {point : M | function point < 0}) (fun other (h : function other < 0) =>
        show other ∈ filledRegion function _ from Or.inl (show function other ≤ 0 from h.le))
      rw [(isOpen_lt hsmooth.continuous continuous_const).interior_eq]
      exact hnegative
    · let retained : Retained function := ⟨point, hzero.ge⟩
      exact himageClosure retained (hboundary hzero)
  · obtain ⟨retained, hretained, rfl⟩ := himage
    exact himageClosure retained hretained

include hsmooth hinterior hregular in
theorem nonpositive_subset_interior_filledRegion
    (cut :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ClosedSurface (Retained function))
    (enclosure :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    CompactEnclosure cut ((𝓡∂ 3).boundary (Retained function)))
    (hcut :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ point : cut.carrier, (𝓡∂ 3).IsInteriorPoint point.val) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    {point : M | function point ≤ 0} ⊆ interior (filledRegion function enclosure.region) := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro point hpoint
  change function point ≤ 0 at hpoint
  rcases lt_or_eq_of_le hpoint with hnegative | hzero
  · apply interior_mono (s := {point : M | function point < 0}) (fun other (h : function other < 0) =>
        show other ∈ filledRegion function _ from Or.inl (show function other ≤ 0 from h.le))
    rw [(isOpen_lt hsmooth.continuous continuous_const).interior_eq]
    exact hnegative
  · let retained : Retained function := ⟨point, hzero.ge⟩
    have hboundary : (𝓡∂ 3).IsBoundaryPoint retained :=
      (isBoundaryPoint_iff function hsmooth hinterior hregular retained).mpr hzero
    have hregion : retained ∈ enclosure.region := enclosure.boundary_subset hboundary
    have hinside : retained ∈ interior enclosure.region := by
      apply (mem_interior_iff_notMem_frontier hregion).mpr
      intro hfrontier
      have hsurface := enclosure.frontier_subset hfrontier
      exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint retained).mp
        (hcut ⟨retained, hsurface⟩) hboundary
    exact mem_interior_filledRegion_of_relative_interior function enclosure.region retained hinside

end
end JSPPenrose.WallExterior
