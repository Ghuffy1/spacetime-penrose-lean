import JSPPenrose.SupportRegion

/-! Countably many exceptional thresholds suffice even when the compact search window is selected after the threshold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open TopologicalSpace
variable {X : Type*} [TopologicalSpace X]

theorem compact_basis_windows {B : Set (Set X)} (hb : IsTopologicalBasis B)
    {S H : Set X} (hc : IsCompact S) (hi : S ⊆ interior H) :
    ∃ V ∈ sUnion '' {t : Set (Set X) | t.Finite ∧ t ⊆ B}, S ⊆ V ∧ V ⊆ H := by
  let R := {U ∈ B | U ⊆ H}
  have ho : ∀ U ∈ R, IsOpen (id U) := fun _ hu => hb.isOpen hu.1
  have hu : S ⊆ ⋃ U ∈ R, id U := by
    intro x hx
    obtain ⟨U,hU,hx',hsub⟩ := hb.exists_subset_of_mem_open (hi hx) isOpen_interior
    exact mem_iUnion₂.mpr ⟨U,⟨hU,hsub.trans interior_subset⟩,hx'⟩
  obtain ⟨t,ht,ht',hs⟩ := hc.elim_finite_subcover_image ho hu
  refine ⟨⋃₀ t,⟨t,⟨ht',fun _ h => (ht h).1⟩,rfl⟩,?_,?_⟩
  · intro x hx
    obtain ⟨U,hU,hh⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_sUnion.mpr ⟨U,hU,hh⟩
  rintro x hx
  obtain ⟨U,hU,hh⟩ := mem_sUnion.mp hx
  exact (ht hU).2 hh

variable (R : Set X → ℝ → Set X)
def firstContactLevels (V U : Set X) :=
  {t : ℝ | (U ∩ R V t).Nonempty ∧ ∀ b < t, ¬(U ∩ R V b).Nonempty}

omit [TopologicalSpace X] in
theorem firstContact_unique (V U : Set X) : (firstContactLevels R V U).Subsingleton := by
  intro a ha b hb
  exact le_antisymm (le_of_not_gt (fun h => ha.2 b h hb.1))
    (le_of_not_gt (fun h => hb.2 a h ha.1))

theorem generic_free_level [SecondCountableTopology X]
    (hm : ∀ {V H : Set X}, V ⊆ H → ∀ t, R V t ⊆ R H t)
    (hmx : ∀ {V H : Set X} {t}, R H t ⊆ V → R H t ⊆ R V t) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ t ∉ E, ∀ H, IsCompact (R H t) → R H t ⊆ interior H →
      R H t ⊆ closure (⋃ b < t, R H b) := by
  obtain ⟨B,hB,_,hb⟩ := exists_countable_basis X
  let W := sUnion '' {t : Set (Set X) | t.Finite ∧ t ⊆ B}
  have hw : W.Countable := (countable_ofPred_finite_subset hB).image sUnion
  let E := ⋃ V ∈ W, ⋃ U ∈ B, firstContactLevels R V U
  refine ⟨E,hw.biUnion fun V _ => hB.biUnion fun U _ => (firstContact_unique R V U).countable,?_⟩
  intro t ht H hc hi x hx
  obtain ⟨V,hV,hs,hv⟩ := compact_basis_windows hb hc hi
  apply _root_.mem_closure_iff.mpr
  intro O ho hxo
  obtain ⟨U,hU,hxu,hu⟩ := hb.exists_subset_of_mem_open hxo ho
  have hnt : t ∉ firstContactLevels R V U := fun h =>
    ht (mem_iUnion₂.mpr ⟨V,hV,mem_iUnion₂.mpr ⟨U,hU,h⟩⟩)
  by_contra hn
  apply hnt
  refine ⟨⟨x,hxu,hmx hs hx⟩,?_⟩
  rintro b hbt ⟨y,hy,hy'⟩
  exact hn ⟨y,hu hy,mem_iUnion₂.mpr ⟨b,hbt,hm hv b hy'⟩⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
