import JSPPenrose.RestSearchParameters

/-! Full first signed region with a fixed search domain and strict opposite barriers. -/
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

theorem SearchParameters.search (h : SearchParameters data B f K a μ)
    (ha : IsClosed A) (hb : assigned σ.opposite B ⊆ interior A)
    (hd : Disjoint (assigned σ B) A) (hw : SearchWall data (-σ.factor) b A)
    (hl : -a ≤ k) (hk : k < 0) (ht : b < -k) :
    SignedSearch data B σ k μ (K \ interior A) ∧
      Disjoint (supportRegion data σ.factor k (K \ interior A)) A := by
  let X := K \ interior A
  have hc : IsCompact X := h.core.compact.diff isOpen_interior
  have he : Disjoint (supportRegion data σ.factor k X) A :=
    hw.avoids ht hc.isClosed fun _ hp => hp.2
  have hX : supportRegion data σ.factor k X ⊆ X :=
    supportRegion_subset _ _ _ hc.isClosed
  have hy : IsCompact (supportRegion data σ.factor k X) :=
    hc.of_isClosed_subset (supportRegion_closed _ _ _ _) hX
  have hi : supportRegion data σ.factor k X ⊆ interior K :=
    h.core.confine _ _ hk.le _ hy (supportRegion_bound _ _ _ _)
  have ho : IsOpen (interior K \ A) := isOpen_interior.sdiff ha
  have hu : assigned σ B ⊆ interior K \ A := fun _ hp =>
    ⟨h.core.boundary (assigned_boundary σ B hp),Set.disjoint_left.mp hd hp⟩
  have hu' : interior K \ A ⊆ X :=
    fun _ hp => ⟨interior_subset hp.1,fun hn => hp.2 (interior_subset hn)⟩
  obtain ⟨T,hT,hs,hb',ht'⟩ := h.seed σ ho hu
  refine ⟨⟨hc,hk,h.core.margin,?_,?_,he.mono_right (hb.trans interior_subset),?_⟩,he⟩
  · have hp : |k| ≤ a := by rw [abs_of_neg hk]; linarith
    exact fun p hz => h.core.shifted σ k hp p hz.1
  · exact hb'.trans (interior_mono ((ht'.bound.mono_level hl).subset_region hT.isClosed
      (hs.trans hu')))
  · exact fun _ hp => ho.subset_interior_iff.mpr hu' ⟨hi hp,Set.disjoint_left.mp he hp⟩

theorem SearchParameters.first_domain (h : SearchParameters data B f K a μ)
    (σ : HorizonSign) :
    ∃ H ⊆ K, ∀ k : ℝ, -a ≤ k → k < 0 → SignedSearch data B σ k μ H := by
  have hd := assigned_disjoint σ B
  have hi : assigned σ.opposite B ⊆ (assigned σ B)ᶜ :=
    fun _ hp => Set.disjoint_left.mp hd.symm hp
  obtain ⟨A,ha,hs,hb,hw⟩ := h.seed σ.opposite
    (assigned_compact data σ B).isClosed.isOpen_compl hi
  rw [show σ.opposite.factor = -σ.factor by cases σ <;>
    norm_num [HorizonSign.factor,HorizonSign.opposite]] at hw
  refine ⟨K \ interior A,sdiff_subset,fun k hl hk => ?_⟩
  exact (h.search ha.isClosed hb (Set.disjoint_left.mpr fun _ h' hp => hs hp h') hw hl hk
    (by linarith [h.core.width])).1

end JSPPenrose.FixedProfileJet.ExhaustionData
