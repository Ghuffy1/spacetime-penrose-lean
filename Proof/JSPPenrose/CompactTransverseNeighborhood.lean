module

public import JSPPenrose.CompactTransverseInjectivity

/-!
Continuity at the compact zero slice suffices for uniform injectivity.
This local form applies to a family smooth only on a time neighborhood.
-/

@[expose] public section

namespace JSPPenrose

open Filter Set
open scoped Topology

variable {S M : Type*} [TopologicalSpace S] [CompactSpace S]
  [TopologicalSpace M] [T2Space M]

theorem exists_uniform_injective_interval_of_continuousAt (family : ℝ × S → M)
    (hcontinuous : ∀ point : S, ContinuousAt family (0, point))
    (hinjectiveZero : Function.Injective (fun point => family (0, point)))
    (hlocal : ∀ point : S, ∃ interval : Set ℝ, ∃ neighborhood : Set S,
      interval ∈ 𝓝 (0 : ℝ) ∧ IsOpen neighborhood ∧ point ∈ neighborhood ∧
      Set.InjOn family (interval ×ˢ neighborhood)) :
    ∃ interval : Set ℝ, interval ∈ 𝓝 (0 : ℝ) ∧
      Set.InjOn family (interval ×ˢ (univ : Set S)) := by
  classical
  choose interval neighborhood hinterval hneighborhood hpoint hinjective using hlocal
  obtain ⟨cover, hcover⟩ := isCompact_univ.elim_finite_subcover
    neighborhood hneighborhood (by
      intro point _
      exact mem_iUnion.mpr ⟨point, hpoint point⟩)
  let diagonalNeighborhood : Set (S × S) :=
    ⋃ point ∈ cover, neighborhood point ×ˢ neighborhood point
  have hdiagonalOpen : IsOpen diagonalNeighborhood :=
    isOpen_biUnion (fun point _ => (hneighborhood point).prod (hneighborhood point))
  have hoffCompact : IsCompact (diagonalNeighborhoodᶜ) :=
    isCompact_univ.of_isClosed_subset hdiagonalOpen.isClosed_compl (subset_univ _)
  have hnearPair : ∀ pair ∈ diagonalNeighborhoodᶜ,
      ∀ᶠ data : (ℝ × ℝ) × (S × S) in 𝓝 ((0, 0), pair),
        family (data.1.1, data.2.1) ≠ family (data.1.2, data.2.2) := by
    intro pair hpair
    have hneq : pair.1 ≠ pair.2 := by
      intro hequal
      apply hpair
      obtain ⟨point, hmember, hnear⟩ := mem_iUnion₂.mp (hcover (mem_univ pair.1))
      exact mem_iUnion₂.mpr ⟨point, hmember, hnear, hequal ▸ hnear⟩
    have hleft : ContinuousAt
        (fun data : (ℝ × ℝ) × (S × S) => family (data.1.1, data.2.1)) ((0, 0), pair) :=
      (hcontinuous pair.1).comp
        (f := fun data : (ℝ × ℝ) × (S × S) => (data.1.1, data.2.1))
        (continuous_fst.fst.prodMk continuous_snd.fst).continuousAt
    have hright : ContinuousAt
        (fun data : (ℝ × ℝ) × (S × S) => family (data.1.2, data.2.2)) ((0, 0), pair) :=
      (hcontinuous pair.2).comp
        (f := fun data : (ℝ × ℝ) × (S × S) => (data.1.2, data.2.2))
        (continuous_fst.snd.prodMk continuous_snd.snd).continuousAt
    exact (hleft.ne_iff_eventually_ne hright).mp
      (fun hequal => hneq (hinjectiveZero hequal))
  have hoff := hoffCompact.eventually_forall_of_forall_eventually
    (X := ℝ × ℝ) (x₀ := ((0 : ℝ), 0))
    (P := fun times pair => family (times.1, pair.1) ≠ family (times.2, pair.2)) hnearPair
  obtain ⟨left, hleft, right, hright, hproduct⟩ := mem_nhds_prod_iff.mp hoff
  let localInterval : Set ℝ := ⋂ point ∈ cover, interval point
  have hlocalInterval : localInterval ∈ 𝓝 (0 : ℝ) :=
    (Filter.biInter_mem cover.finite_toSet).mpr (fun point _ => hinterval point)
  refine ⟨left ∩ right ∩ localInterval, inter_mem (inter_mem hleft hright) hlocalInterval, ?_⟩
  intro first hfirst second hsecond hequal
  by_cases hdiag : (first.2, second.2) ∈ diagonalNeighborhood
  · obtain ⟨point, hmember, hfirstNeighborhood, hsecondNeighborhood⟩ := mem_iUnion₂.mp hdiag
    have hnearFirst : first.1 ∈ interval point := mem_iInter₂.mp hfirst.1.2 point hmember
    have hnearSecond : second.1 ∈ interval point := mem_iInter₂.mp hsecond.1.2 point hmember
    exact hinjective point ⟨hnearFirst, hfirstNeighborhood⟩ ⟨hnearSecond, hsecondNeighborhood⟩ hequal
  · have hseparated := hproduct
      (show (first.1, second.1) ∈ left ×ˢ right from ⟨hfirst.1.1.1, hsecond.1.1.2⟩)
      (first.2, second.2) hdiag
    exact False.elim (hseparated hequal)

end JSPPenrose
