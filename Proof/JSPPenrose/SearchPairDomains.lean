import JSPPenrose.RestMixedSearch
import JSPPenrose.SearchCoreSeparation

/-! The common original exterior in the compact core belongs to both search domains. The past seed removed in the first search is contained in the entire later past region. -/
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


def outsideSearches (data : SmoothInitialData M) (b k : ℝ) (H A : Set M) : Set M :=
  (supportRegion data 1 b H ∪ supportRegion data (-1) k A)ᶜ

structure PairedDomains (data : SmoothInitialData M)
    (B : ConnectedComponents (BoundaryPoint M) → HorizonSign)
    (b k μ : ℝ) (K H A : Set M) : Prop extends MixedSearch data B b k μ H A where
  retained : K ∩ outsideSearches data b k H A ⊆ H ∩ A

omit [T2Space M] in
theorem PairedDomains.interior (h : PairedDomains data B b k μ K H A)
    (hp : p ∈ outsideSearches data b k H A) : (𝓡∂ 3).IsInteriorPoint p := by
  apply ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mpr
  intro hb
  exact hp ((union_subset_union interior_subset interior_subset) (h.cover hb))

theorem SearchParameters.paired_domains (h : SearchParameters data B f K a μ) :
    ∃ H ⊆ K, ∀ b : ℝ, -a ≤ b → b < 0 →
      SignedSearch data B .future b μ H ∧
      (RegularFront (supportRegion data 1 b H) →
        ∃ A ⊆ K, ∀ k : ℝ, -a ≤ k → k < 0 → PairedDomains data B b k μ K H A) := by
  have hd := assigned_disjoint .future B
  have hi : assigned .past B ⊆ (assigned .future B)ᶜ :=
    fun _ hp => Set.disjoint_left.mp hd.symm hp
  obtain ⟨L,hl,hs,hb,hw⟩ := h.seed .past
    (assigned_compact data .future B).isClosed.isOpen_compl hi
  have hlK : L ⊆ K :=
    (h.core.confine _ _ (neg_nonpos.mpr h.core.width.le) _ hl hw.bound).trans interior_subset
  have hw' : SearchWall data (-HorizonSign.future.factor) (-a) L := by
    rw [show -HorizonSign.future.factor = HorizonSign.past.factor by norm_num [HorizonSign.factor]]
    exact hw
  let H := K \ interior L
  refine ⟨H,sdiff_subset,?_⟩
  intro b hbl hbn
  obtain ⟨hf,hfL⟩ := h.search (σ:=.future) hl.isClosed hb
    (Set.disjoint_left.mpr fun _ h' hp => hs hp h') hw' hbl hbn (by linarith [h.core.width])
  refine ⟨hf,?_⟩
  intro hr
  let F := supportRegion data 1 b H
  let A := K \ interior F
  have hL : L ⊆ A := fun _ hp =>
    ⟨hlK hp,fun hh => Set.disjoint_left.mp hfL (interior_subset hh) hp⟩
  have hwall : SearchWall data (-HorizonSign.past.factor) b F := by
    rw [show -HorizonSign.past.factor = HorizonSign.future.factor by norm_num [HorizonSign.factor]]
    exact hf.wall hr
  refine ⟨A,sdiff_subset,?_⟩
  intro k hkl hkn
  obtain ⟨hp,hpf⟩ := h.search (σ:=.past) (supportRegion_closed _ _ _ _) hf.contains
    hf.avoids.symm hwall hkl hkn (by linarith)
  have hLP : L ⊆ supportRegion data (-1) k A :=
    (hw.bound.mono_level hkl).subset_region hl.isClosed hL
  refine ⟨⟨hf,hp,hpf.symm⟩,?_⟩
  intro z hz
  exact ⟨⟨hz.1,fun hh => hz.2 (Or.inr (hLP (interior_subset hh)))⟩,
    ⟨hz.1,fun hh => hz.2 (Or.inl (interior_subset hh))⟩⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
