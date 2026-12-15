import JSPPenrose.RestSecondSearch

/-! Uniform signed search parameters for a strict rest exterior. Only the second step requires regularity of the first frontier. -/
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

structure MixedSearch (data : SmoothInitialData M)
    (B : ConnectedComponents (BoundaryPoint M) → HorizonSign)
    (b k μ : ℝ) (H A : Set M) : Prop where
  future : SignedSearch data B .future b μ H
  past : SignedSearch data B .past k μ A
  disjoint : Disjoint (supportRegion data 1 b H) (supportRegion data (-1) k A)

omit [T2Space M] in
theorem MixedSearch.cover (h : MixedSearch data B b k μ H A) :
    (𝓡∂ 3).boundary M ⊆ interior (supportRegion data 1 b H) ∪
      interior (supportRegion data (-1) k A) :=
  (assigned_cover .future B).trans (union_subset_union h.future.contains h.past.contains)

theorem MixedSearch.separated (h : MixedSearch data B b k μ H A) :
    ∃ δ > (0:ℝ), Disjoint (supportRegion data 1 (b+δ) H)
      (supportRegion data (-1) (k+δ) A) := by
  obtain ⟨r,hr,hb⟩ := h.future.shield h.past.compact_region h.disjoint.symm
  have hc : IsCompact (supportRegion data 1 (b+r) H) :=
    h.future.compact.of_isClosed_subset (supportRegion_closed _ _ _ _)
      (supportRegion_subset _ _ _ h.future.compact.isClosed)
  obtain ⟨t,ht,hk⟩ := h.past.shield hc (hb _ le_rfl).symm
  exact ⟨min r t,lt_min hr ht,(hk _ (add_le_add_right (min_le_right r t) _)).mono_left
    (supportRegion_mono _ _ _ (add_le_add_right (min_le_left r t) _))⟩

theorem RestExterior.mixed_search [ConnectedSpace M] (h : RestExterior data e m) :
    ∃ r > e.radius, ∃ B f a μ H, SearchParameters data B f (e.outerTail r)ᶜ a μ ∧
      H ⊆ (e.outerTail r)ᶜ ∧
      ∀ b : ℝ, -a ≤ b → b < 0 →
      SignedSearch data B .future b μ H ∧
      (RegularFront (supportRegion data 1 b H) →
        ∃ A ⊆ (e.outerTail r)ᶜ, ∀ k : ℝ, -a ≤ k → k < 0 →
          MixedSearch data B b k μ H A) := by
  obtain ⟨r,hr,B,f,a,μ,hp⟩ := h.search_parameters
  obtain ⟨H,hH,hs⟩ := hp.first_domain .future
  refine ⟨r,hr,B,f,a,μ,H,hp,hH,fun b hl hb => ⟨hs b hl hb,?_⟩⟩
  intro hreg
  obtain ⟨A,hA,hw⟩ := hp.second_domain (hs b hl hb) hreg
  refine ⟨A,hA,fun k hk hu => ?_⟩
  exact ⟨hs b hl hb,(hw k hk hu).1,(hw k hk hu).2.symm⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
