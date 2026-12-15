import JSPPenrose.TraceRelaxedSets

/-! Compactness and nonemptiness of relaxed negative levels from a uniform exterior bound. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

variable {X : Type*} [TopologicalSpace X] {u : ℕ → X → ℝ} {k : ℝ}
  {Ω : Set X} {x : X}

theorem compact_avoids_decreasing {K : Set X} (hK : IsCompact K) (A : ℕ → Set X)
    (ha : Antitone A) (hc : ∀ i, IsClosed (A i)) (h : ∀ p ∈ K, p ∉ ⋂ i, A i) :
    ∃ i, ∀ p ∈ K, p ∉ A i := by
  have hcover : K ⊆ ⋃ i, (A i)ᶜ := by
    intro p hp
    obtain ⟨i,hi⟩ := not_forall.mp (mt mem_iInter.mpr (h p hp))
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨i,hi⟩ := hK.elim_directed_cover _ (fun i => (hc i).isOpen_compl) hcover
    (fun i j => ⟨max i j,compl_subset_compl.mpr (ha (le_max_left _ _)),
      compl_subset_compl.mpr (ha (le_max_right _ _))⟩)
  exact ⟨i,fun _ hp => hi hp⟩

variable [T2Space X]

theorem relaxedLevel_compact (u : ℕ → X → ℝ) (Ω : Set X) (hk : k < 0)
    (ht : ∀ b < (0:ℝ), ∃ K : Set X, IsCompact K ∧ ∀ i p, u i p ≤ b → p ∈ K) :
    IsCompact (relaxedLevel u Ω k) := by
  obtain ⟨i,hi⟩ := (slack_zero.eventually_lt_const (neg_pos.mpr hk)).exists
  obtain ⟨K,hK,h⟩ := ht (k+slack i) (by linarith only [hi])
  refine hK.of_isClosed_subset (relaxedLevel_closed _ _ _)
    ((iInter_subset (nearLevel u Ω k) i).trans (closure_minimal ?_ hK.isClosed))
  exact fun _ ⟨_,j,_,hj⟩ => h j _ hj

omit [T2Space X] in
theorem relaxedLevel_nonempty (hk : k < 0)
    (ht : ∀ b < (0:ℝ), ∃ K : Set X, IsCompact K ∧ ∀ i p, u i p ≤ b → p ∈ K)
    (h : ∃ᶠ i in atTop, ∃ p ∈ Ω, u i p ≤ k) :
    (relaxedLevel u Ω k).Nonempty := by
  obtain ⟨K,hK,hb⟩ := ht k hk
  by_contra hempty
  obtain ⟨i,hi⟩ := compact_avoids_decreasing hK (nearLevel u Ω k)
    (nearLevel_anti _ _ _) (fun _ => isClosed_closure) (fun p _ hp => hempty ⟨p,hp⟩)
  obtain ⟨j,⟨p,hp,hj⟩,hij⟩ := (h.and_eventually (eventually_ge_atTop i)).exists
  exact hi p (hb j p hj) (subset_closure ⟨hp,j,hij,hj.trans
    (le_add_of_nonneg_right (slack_pos i).le)⟩)

end JSPPenrose.FixedProfileJet.Exterior
