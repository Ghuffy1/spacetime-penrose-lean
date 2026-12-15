import JSPPenrose.SearchStrip

/-! A full signed region absorbs every small outward strip of leaves satisfying its expansion bound. -/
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

variable {S : Type*} [TopologicalSpace S]
    {c : OpenPartialHomeomorph (ℝ × S) M} {r t : ℝ}
    {σ : HorizonSign} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {A H : Set M} {μ : ℝ}

variable {d : ℝ} {z : S}

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem strip_level (hc : c.source = Ioo (-r) r ×ˢ (univ : Set S))
    (hl : ∀ t, |t| < r → ∀ z, f (c (t,z)) = t)
    (hp : p ∈ c.target) (hlo : 0 ≤ f p) (hhi : f p ≤ d) :
    p ∈ c '' (Icc 0 d ×ˢ (univ : Set S)) := by
  have hs := c.map_target hp
  rw [hc] at hs
  have he := hl (c.symm p).1 (abs_lt.mpr hs.1) (c.symm p).2
  rw [Prod.mk.eta,c.right_inv hp] at he
  exact ⟨c.symm p,⟨⟨hlo.trans_eq he,he.ge.trans hhi⟩,mem_univ _⟩,c.right_inv hp⟩

theorem strip_bound (hc : c.source = Ioo (-r) r ×ˢ (univ : Set S))
    (hl : ∀ t, |t| < r → ∀ z, f (c (t,z)) = t) (ht : 0 < t) (hu : t ≤ d) (hd : d < r)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    (hv : ∀ x ∈ c.target, mvfderiv (I:=𝓡∂ 3) f x ≠ 0)
    (he : lev data σ f (c (t,z)) ≤ k) :
    BoundAt data σ.factor k (A ∪ c '' (Icc 0 d ×ˢ (univ : Set S))) (c (t,z)) := by
  have hs : |t| < r := by rw [abs_of_pos ht]; exact hu.trans_lt hd
  have hx := c.map_source (strip_source hc z hs)
  apply boundAt_of_sublevel ((hf _).of_le (by norm_num)) (hv _ hx) _ he
  have hp := ht.trans_eq (hl t hs z).symm
  filter_upwards [c.open_target.mem_nhds hx,
    hf.continuous.continuousAt.eventually_const_lt hp] with y hy hl' he'
  exact Or.inr (strip_level hc hl hy hl'.le ((he'.trans_eq (hl t hs z)).trans hu))

variable [T2Space M] [CompactSpace S]

theorem SignedSearch.absorb (h : SignedSearch data B σ k μ H)
    (hr : 0 < r) (hc : c.source = Ioo (-r) r ×ˢ (univ : Set S))
    (h₀ : ∀ z, c (0,z) ∈ supportRegion data σ.factor k H)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    (hv : ∀ x ∈ c.target, mvfderiv (I:=𝓡∂ 3) f x ≠ 0)
    (hl : ∀ t, |t| < r → ∀ z, f (c (t,z)) = t)
    (he : ∀ t, 0 < t → t < r → ∀ z, lev data σ f (c (t,z)) ≤ k) :
    ∃ d > (0:ℝ), ∀ t ∈ Icc 0 d, ∀ z, c (t,z) ∈ supportRegion data σ.factor k H := by
  obtain ⟨w,hw,hu,hi⟩ := small_strip hr hc fun z => h.free (h₀ z)
  let D := supportRegion data σ.factor k H
  let P := Icc 0 w ×ˢ (univ : Set S)
  have hi' : P ⊆ c.source := by
    rintro ⟨a,z⟩ ⟨ha,_⟩
    exact strip_source hc z (by rw [abs_of_nonneg ha.1]; exact ha.2.trans_lt hu)
  have hP : IsCompact (c '' P) := (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
    (c.continuousOn.mono hi')
  have hb : ExpansionBound data σ.factor k (D ∪ c '' P) := by
    apply expansion_of_frontier
    rintro y (hy|hy) _
    · exact ((supportRegion_bound data σ.factor k H).point hy).enlarge
        (Eventually.of_forall fun _ => Or.inl)
    obtain ⟨⟨a,z⟩,⟨ha,_⟩,rfl⟩ := hy
    rcases (show 0 ≤ a from ha.1).eq_or_lt with h'|h'
    · subst a
      exact ((supportRegion_bound data σ.factor k H).point (h₀ z)).enlarge
        (Eventually.of_forall fun _ => Or.inl)
    exact strip_bound hc hl h' ha.2 hu hf hv (he a h' (ha.2.trans_lt hu) z)
  have hsub := hb.subset_region ((supportRegion_closed _ _ _ _).union hP.isClosed)
    (union_subset (h.free.trans interior_subset) hi)
  exact ⟨w,hw,fun t ht z => hsub (Or.inr ⟨(t,z),⟨ht,mem_univ _⟩,rfl⟩)⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
