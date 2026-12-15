module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
A regular closed region with local boundary contained in a coordinate
hyperplane occupies one side of that hyperplane at each boundary point.
-/

@[expose] public section

namespace JSPPenrose

open Filter Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

theorem preconnected_subset_or_compl_of_disjoint_frontier {region connectedSet : Set X}
    (hclosed : IsClosed region) (hconnected : IsPreconnected connectedSet)
    (hdisjoint : Disjoint connectedSet (frontier region)) :
    connectedSet ⊆ region ∨ connectedSet ⊆ regionᶜ := by
  have hcover : connectedSet ⊆ interior region ∪ regionᶜ := by
    intro point hpoint
    by_cases hregion : point ∈ region
    · left
      exact (mem_interior_iff_notMem_frontier hregion).mpr
        (Set.disjoint_left.mp hdisjoint hpoint)
    · exact Or.inr hregion
  by_cases hinside : (connectedSet ∩ region).Nonempty
  · left
    obtain ⟨point, hpoint, hregion⟩ := hinside
    have hinterior : (connectedSet ∩ interior region).Nonempty :=
      ⟨point, hpoint, (hcover hpoint).resolve_right (fun hnot => hnot hregion)⟩
    exact (hconnected.subset_left_of_subset_union isOpen_interior hclosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hcover hinterior).trans interior_subset
  · right
    intro point hpoint hregion
    exact hinside ⟨point, hpoint, hregion⟩

theorem region_side_in_product_neighborhood {region : Set (X × ℝ)} {horizontal : Set X}
    {center : X} {radius : ℝ}
    (hclosed : IsClosed region) (hregular : closure (interior region) = region)
    (hopen : IsOpen horizontal) (hconnected : IsPreconnected horizontal)
    (hcenter : center ∈ horizontal) (hradius : 0 < radius)
    (hfrontier : (center, 0) ∈ frontier region)
    (hplane : ∀ point ∈ horizontal ×ˢ Ioo (-radius) radius,
      point ∈ frontier region → point.2 = 0) :
    (∀ point ∈ horizontal ×ˢ Ioo (-radius) radius, point ∈ region ↔ point.2 ≤ 0) ∨
    (∀ point ∈ horizontal ×ˢ Ioo (-radius) radius, point ∈ region ↔ 0 ≤ point.2) := by
  let cylinder := horizontal ×ˢ Ioo (-radius) radius
  let positive := horizontal ×ˢ Ioo (0 : ℝ) radius
  let negative := horizontal ×ˢ Ioo (-radius) (0 : ℝ)
  have hpositiveIn : positive ⊆ cylinder := by
    intro point hpoint
    exact ⟨hpoint.1, (neg_lt_zero.mpr hradius).trans hpoint.2.1, hpoint.2.2⟩
  have hnegativeIn : negative ⊆ cylinder := by
    intro point hpoint
    exact ⟨hpoint.1, hpoint.2.1, hpoint.2.2.trans hradius⟩
  have hpositiveDisjoint : Disjoint positive (frontier region) := by
    refine Set.disjoint_left.mpr fun point hpoint hboundary => ?_
    exact (ne_of_gt hpoint.2.1) (hplane point (hpositiveIn hpoint) hboundary)
  have hnegativeDisjoint : Disjoint negative (frontier region) := by
    refine Set.disjoint_left.mpr fun point hpoint hboundary => ?_
    exact (ne_of_lt hpoint.2.2) (hplane point (hnegativeIn hpoint) hboundary)
  have hpositiveSides := preconnected_subset_or_compl_of_disjoint_frontier hclosed
    (hconnected.prod isPreconnected_Ioo) hpositiveDisjoint
  have hnegativeSides := preconnected_subset_or_compl_of_disjoint_frontier hclosed
    (hconnected.prod isPreconnected_Ioo) hnegativeDisjoint
  have hzeroPositive {point : X} (hpoint : point ∈ horizontal) :
      (point, 0) ∈ closure positive := by
    rw [closure_prod_eq, closure_Ioo (ne_of_lt hradius)]
    exact ⟨subset_closure hpoint, le_rfl, hradius.le⟩
  have hzeroNegative {point : X} (hpoint : point ∈ horizontal) :
      (point, 0) ∈ closure negative := by
    rw [closure_prod_eq, closure_Ioo (ne_of_lt (neg_lt_zero.mpr hradius))]
    exact ⟨subset_closure hpoint, (neg_lt_zero.mpr hradius).le, le_rfl⟩
  have hcylinderOpen : IsOpen cylinder := hopen.prod isOpen_Ioo
  have hcylinderCenter : (center, 0) ∈ cylinder :=
    ⟨hcenter, neg_lt_zero.mpr hradius, hradius⟩
  have hcenterRegion : (center, 0) ∈ region := hclosed.frontier_subset hfrontier
  have hcenterNotInterior : (center, 0) ∉ interior region :=
    (mem_frontier_iff_notMem_interior hcenterRegion).mp hfrontier
  have hnotBothInside (hpositive : positive ⊆ region) (hnegative : negative ⊆ region) : False := by
    have hwhole : cylinder ⊆ region := by
      intro point hpoint
      rcases lt_trichotomy point.2 0 with hless | hequal | hgreater
      · exact hnegative ⟨hpoint.1, hpoint.2.1, hless⟩
      · apply hclosed.closure_subset_iff.mpr hpositive
        simpa only [← hequal] using hzeroPositive hpoint.1
      · exact hpositive ⟨hpoint.1, hgreater, hpoint.2.2⟩
    exact hcenterNotInterior (mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (hcylinderOpen.mem_nhds hcylinderCenter) hwhole))
  have hnotBothOutside (hpositive : positive ⊆ regionᶜ) (hnegative : negative ⊆ regionᶜ) : False := by
    have hnone : ∀ point ∈ cylinder, point ∉ interior region := by
      intro point hpoint hinterior
      rcases lt_trichotomy point.2 0 with hless | hequal | hgreater
      · exact hnegative ⟨hpoint.1, hpoint.2.1, hless⟩ (interior_subset hinterior)
      · have hclosure : point ∈ closure regionᶜ := by
          apply closure_mono hpositive
          simpa only [← hequal] using hzeroPositive hpoint.1
        rw [closure_compl] at hclosure
        exact hclosure hinterior
      · exact hpositive ⟨hpoint.1, hgreater, hpoint.2.2⟩ (interior_subset hinterior)
    have hcenterClosure : (center, 0) ∈ closure (interior region) := by
      rwa [hregular]
    obtain ⟨point, hpoint, hinterior⟩ := mem_closure_iff_nhds.mp hcenterClosure cylinder
      (hcylinderOpen.mem_nhds hcylinderCenter)
    exact hnone point hpoint hinterior
  rcases hpositiveSides with hpositive | hpositive <;>
    rcases hnegativeSides with hnegative | hnegative
  · exact (hnotBothInside hpositive hnegative).elim
  · right
    intro point hpoint
    constructor
    · intro hregion
      by_contra hnegativeHeight
      exact hnegative ⟨hpoint.1, hpoint.2.1, lt_of_not_ge hnegativeHeight⟩ hregion
    · intro hheight
      rcases eq_or_lt_of_le hheight with hequal | hgreater
      · apply hclosed.closure_subset_iff.mpr hpositive
        simpa only [positive, hequal] using hzeroPositive hpoint.1
      · exact hpositive ⟨hpoint.1, hgreater, hpoint.2.2⟩
  · left
    intro point hpoint
    constructor
    · intro hregion
      by_contra hpositiveHeight
      exact hpositive ⟨hpoint.1, lt_of_not_ge hpositiveHeight, hpoint.2.2⟩ hregion
    · intro hheight
      rcases lt_or_eq_of_le hheight with hless | hequal
      · exact hnegative ⟨hpoint.1, hpoint.2.1, hless⟩
      · apply hclosed.closure_subset_iff.mpr hnegative
        simpa only [negative, ← hequal] using hzeroNegative hpoint.1
  · exact (hnotBothOutside hpositive hnegative).elim

end JSPPenrose
