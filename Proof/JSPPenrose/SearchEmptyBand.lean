import JSPPenrose.SearchSingleBand

/-! The same comparison applies if one search has no trapped region. Its band and added rim are empty and the original manifold is retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {m : ℝ} [T2Space M]

variable {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
  {σ : HorizonSign} {a : ℝ} {U A H K : Set M}

variable {μ b l : ℝ}


open RestCorrection

theorem SignedSearch.empty_band (h : SignedSearch data B σ k μ H)
    (he : supportRegion data σ.factor k H = ∅) (Δ : ℝ) :
    ∃ δ > (0:ℝ), SearchBand data data σ.factor k Δ δ H univ ∅ univ ∅ := by
  have hx : Disjoint H (supportRegion data σ.factor k H) := by simp [he]
  obtain ⟨d,hd,hh⟩ := h.shield h.compact hx
  obtain ⟨δ,hδ,hlt⟩ := exists_between (lt_min hd (neg_pos.mpr h.negative))
  obtain ⟨hl,hu⟩ := lt_min_iff.mp hlt
  refine ⟨δ,hδ,⟨h.negative,⟨hδ,by linarith⟩,h.compact,isOpen_univ,(by simp [he]),isClosed_empty,isClosed_univ,
    by simp [he],isClosed_empty,empty_subset _,?_,empty_signed_leaves _ _ _ _ _,
    fun _ _ _ => univ_mem,?_,?_⟩⟩
  · intro c y _ hp
    exact (notMem_empty _ hp).elim
  · intro p _ _
    exact ⟨univ_mem,fun hp =>
      Set.disjoint_left.mp (hh (k+δ) (by linarith)) (supportRegion_subset _ _ _ h.compact.isClosed hp) hp⟩
  exact fun _ _ => ⟨Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ => rfl⟩

theorem SignedSearch.empty_of_no_front [PreconnectedSpace M] (h : SignedSearch data B σ k μ H)
    (hp : ∃ p, p ∉ H) (he : frontier (supportRegion data σ.factor k H) = ∅) :
    supportRegion data σ.factor k H = ∅ := by
  have hc := isClopen_iff_frontier_eq_empty.mpr he
  by_contra hx
  have ht := hc.eq_univ (Set.nonempty_iff_ne_empty.mpr hx)
  obtain ⟨p,hp⟩ := hp
  exact False.elim (hp (supportRegion_subset _ _ _ h.compact.isClosed (by rw [ht]; exact mem_univ p)))

end JSPPenrose.FixedProfileJet.ExhaustionData
