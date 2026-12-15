import JSPPenrose.CollarMove

/-! Matching the positive collar to an exterior chart. A closed image at the far edge and a relatively compact missing core guarantee the same end after compression. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


variable {M N X : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X]
  {Ω : Set M} {g : ℝ → ℝ} {κ : ℝ}

variable {A : CollarStrip Ω X} {H : OpenPartialHomeomorph M N}

def CollarStrip.far (A : CollarStrip Ω X) := closure Ω \ interior A.band

structure ExteriorMatch (A : CollarStrip Ω X) (H : OpenPartialHomeomorph M N) : Prop where
  remote : A.far ⊆ H.source
  positive : ∀ x : ℝ × X, x.1 ∈ Ioc (0:ℝ) A.d → A.e.symm x ∈ H.source
  closed : IsClosed (H '' A.far)
  core : IsCompact (closure ((H '' (Ω \ interior A.band))ᶜ))

theorem ExteriorMatch.in_region (a : ExteriorMatch A H) (h : StripMap A.B A.d κ g) :
    MapsTo (A.move g) (closure Ω) H.source := by
  intro p hp
  by_cases ha : p ∈ A.band
  · obtain ⟨_,hl,hu⟩ := A.mem_iff.mp ha
    rw [A.move_in ha]
    exact a.positive _ (h.range hl hu)
  rw [A.move_out ha]
  exact a.remote ⟨hp,fun h' => ha (interior_subset h')⟩

theorem ExteriorMatch.injective (a : ExteriorMatch A H) (h : StripMap A.B A.d κ g) :
    InjOn (H ∘ A.move g) (closure Ω) :=
  fun _ hx _ hy he => A.move_injective h (H.injOn (a.in_region h hx) (a.in_region h hy) he)

theorem ExteriorMatch.closed_far (a : ExteriorMatch A H) (T : Set M) (ht : IsClosed T) :
    IsClosed (H '' (T ∩ A.far)) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨y,hy,rfl⟩ := closure_minimal (image_mono inter_subset_right) a.closed hx
  have hy' := a.remote hy
  have hh : H.symm (H y) ∈ closure T := by
    refine closure_mono ?_ (mem_closure_image (H.continuousAt_symm (H.map_source hy')) hx)
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    rw [H.left_inv (a.remote hp.2)]
    exact hp.1
  rw [H.left_inv hy',ht.closure_eq] at hh
  exact ⟨_,⟨hh,hy⟩,rfl⟩

variable [T2Space M] [CompactSpace X]

theorem ExteriorMatch.opens (a : ExteriorMatch A H) (h : StripMap A.B A.d κ g)
    (T : Set M) (ht : T ⊆ Ω) (ho : IsOpen T) : IsOpen ((H ∘ A.move g) '' T) := by
  rw [image_comp]
  apply H.isOpen_image_of_subset_source (A.move_open h ht ho)
  exact (image_mono (ht.trans subset_closure)).trans (a.in_region h).image_subset

theorem ExteriorMatch.compact_core (a : ExteriorMatch A H) (h : StripMap A.B A.d κ g)
    (ho : IsOpen Ω) : IsCompact ((H ∘ A.move g) '' Ω)ᶜ := by
  refine a.core.of_isClosed_subset (a.opens h Ω Subset.rfl ho).isClosed_compl
    ((compl_subset_compl.mpr ?_).trans subset_closure)
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p,hp.1,congrArg H (A.move_fixed h (subset_closure hp.1) hp.2)⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
