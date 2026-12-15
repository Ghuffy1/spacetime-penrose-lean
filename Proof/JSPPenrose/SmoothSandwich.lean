import JSPPenrose.SmoothSearchHull

/-! The strict enclosure and the smooth maximal region coincide with the weak region at a free level. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


universe u
open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M} {f : M → ℝ} {p : M}
    {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {H A K V W U : Set M} {σ : HorizonSign} {k a b μ χ η ε Δ cap C κ : ℝ}

open NormalCollarData EmbeddedSurface EmbeddedSurface.UnitNormalField

variable [T2Space M]

open TopologicalSpace

variable {D E Z T G : Set M} {s t : ℝ}


theorem SmoothBarrierLaws.enclose (h : SmoothBarrierLaws data B σ k H)
    (sep : SupportClearance data) (hs : SignedSearch data B σ t μ H) (ht : t < k) :
    ∃ E, SmoothRegionFor B σ H E ∧ ExpansionBound data σ.factor k E ∧
      supportRegion data σ.factor t H ⊆ interior E := by
  obtain ⟨Z,hZ,hd,ha,hz⟩ := hs.thick_room
  obtain ⟨U,hu,hi,hw⟩ := sep _ _ _ _ Z ht hs.compact_region
    (supportRegion_bound _ _ _ _) (fun _ hp => hs.interior_point hp) hd
  obtain ⟨E,he,hc,hl,ho⟩ := h.surround _ Z (U ∩ interior Z) hs.compact_region hZ
    hs.contains ha hz (hu.inter isOpen_interior) (subset_inter hi hd) inter_subset_right
  have hh := hw E he.compact.isClosed hc hl
  exact ⟨E,he,expansion_of_frontier fun p hp hf =>
    ho p hp hf (fun hv => hf.2 (hh hv.1)),hc⟩

theorem SmoothBarrierLaws.generic (h : SmoothBarrierLaws data B σ k H)
    (sep : SupportClearance data) (hb : -b < k) (hn : k < 0)
    (hs : SearchInterval data B σ μ b H) (hf : FreeLevel data σ.factor k) :
    SmoothSearchFront (supportRegion data σ.factor k H) := by
  obtain ⟨E,he,hm,hmax⟩ := h.maximum
  have hy := hs k hb.le hn
  have hh : supportRegion data σ.factor k H = E := by
    refine Subset.antisymm ((hf H hy.compact_region hy.free).trans
      (closure_minimal ?_ he.compact.isClosed))
      (hm.subset_region he.compact.isClosed (he.free.trans interior_subset))
    apply iUnion₂_subset
    intro t ht
    have ht' := max_lt hb ht
    obtain ⟨G,hg,hk,hsub⟩ := h.enclose sep (hs (max (-b) t) (le_max_left _ _)
      (ht'.trans hn)) ht'
    exact (supportRegion_mono data σ.factor H (le_max_right (-b) t)).trans
      (hsub.trans (interior_subset.trans (hmax G hg hk)))
  rw [hh]
  exact he.surface

end JSPPenrose.FixedProfileJet.ExhaustionData
