import JSPPenrose.InsertionBandControl

/-! The two modifications agree with the original outside disjoint compact sets and therefore assemble into a single smooth set of fields. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M} {c : SmoothCoordinateChart M}
    {f : M → ℝ} {p : M}



open Exterior RestCorrection
variable {F G Z : SmoothInitialData M} {A B : Set M}

variable {H U C L E : Set M} {s k Δ δ ε a : ℝ}

variable {H' U' C' L' E' B' : Set M} {δ' b : ℝ}

structure JoinedOn (data F G Z : SmoothInitialData M) (B B' : Set M) : Prop where
  left : ∀ p ∈ B, SameNear Z F p
  right : ∀ p ∈ B', SameNear Z G p
  off : ∀ p ∉ B ∪ B', SameNear Z data p

theorem BandControl.join (h : BandControl data F s b a ε H C B)
    (h' : BandControl data G (-s) k a ε H' C' B') (hd : Disjoint B B') :
    ∃ Z : SmoothInitialData M, JoinedOn data F G Z B B' := by
  have he (p : M) : SameNear F data p ∨ SameNear G data p := by
    by_cases hp : p ∈ B
    · exact Or.inr (h'.off p (Set.disjoint_left.mp hd hp))
    exact Or.inl (h.off p hp)
  obtain ⟨Z,hZ⟩ := exists_local_join he
  refine ⟨Z,⟨fun p hp => (hZ p).1 (h'.off p (Set.disjoint_left.mp hd hp)),
    fun p hp => (hZ p).2 (h.off p (Set.disjoint_left.mp hd.symm hp)),?_⟩⟩
  intro p hp
  exact sameNear_trans ((hZ p).1 (h'.off p (fun ht => hp (Or.inr ht))))
    (h.off p (fun ht => hp (Or.inl ht)))

theorem JoinedOn.common (h : JoinedOn data F G Z B B') (hp : SameNear F data p)
    (hp' : SameNear G data p) : SameNear Z data p := by
  by_cases hh : p ∈ B ∪ B'
  · exact hh.elim (fun h₁ => sameNear_trans (h.left p h₁) hp)
      (fun h₂ => sameNear_trans (h.right p h₂) hp')
  exact h.off p hh

theorem JoinedOn.margin (h : JoinedOn data F G Z B B')
    (h₁ : SearchBand data F s b Δ δ H U C L E) (h₂ : SearchBand data G (-s) k Δ δ' H' U' C' L' E')
    (hc : BandControl data F s b a ε H C B) (hc' : BandControl data G (-s) k a ε H' C' B')
    (hm : ∀ p, MarginTrace data a p) (hp : p ∈ closure (U ∩ U')) : MarginTrace Z a p := by
  by_cases hh : p ∈ B ∪ B'
  · rcases hh with hx|hx
    · exact (h₁.margin hc hm (closure_mono inter_subset_left hp)).transfer (h.left p hx)
    exact (h₂.margin hc' hm (closure_mono inter_subset_right hp)).transfer (h.right p hx)
  exact (hm p).transfer (h.off p hh)

theorem JoinedOn.metric (h : JoinedOn data F G Z B B')
    (h₁ : SearchBand data F 1 b Δ δ H U C L E) (h₂ : SearchBand data G (-1) k Δ δ' H' U' C' L' E')
    (hc : BandControl data F 1 b a ε H C B) (hc' : BandControl data G (-1) k a ε H' C' B')
    (hε : 0 ≤ ε) (hp : p ∈ closure (U ∩ U')) (hx : p ∈ outsideSearches data b k H H') :
    FormError data Z ε p := by
  by_cases hh : p ∈ B ∪ B'
  · rcases hh with hz|hz
    · exact (h₁.metric hc hε (closure_mono inter_subset_left hp) (fun ht => hx (Or.inl ht))).transfer
        (h.left p hz)
    exact (h₂.metric hc' hε (closure_mono inter_subset_right hp) (fun ht => hx (Or.inr ht))).transfer
      (h.right p hz)
  exact (formError_identity data hε p).transfer (h.off p hh)

end JSPPenrose.FixedProfileJet.ExhaustionData
