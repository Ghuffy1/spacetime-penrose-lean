import JSPPenrose.SearchRimExpansion

/-! A positive tolerance in the original level keeps the entire larger support region inside the original region and the fixed positive band. -/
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

variable [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {Y : EmbeddedSurface M S} {N : Y.UnitNormalField (data.traceShift σ k)}

open EmbeddedSurface

variable {X : Y.UnitNormalField data} {D η : ℝ}

variable [CompactSpace S]

open NormalCollarData

variable {a b : ℝ} [Fact (a < b)]

attribute [local instance] faceStripAtlas faceStripSmooth


open RestCorrection

variable {T : FaceTube X} {P : FaceProfile X σ D η}
    {d l u scale m : ℝ} {ha : -T.width < a} {hb : b < T.width}

variable {ε C : ℝ}

variable {result : SmoothInitialData M}

open EmbeddedSurface.UnitNormalField

variable {W Δ : ℝ} {Ω : Set M}
set_option maxHeartbeats 390000

omit [CompactSpace S] in
theorem FaceTube.Represents.cover (h : T.Represents A) (hW : 0 < W) :
    A ⊆ _root_.interior (T.extendRegion A W) := by
  intro p hp
  by_cases hi : p ∈ _root_.interior A
  · exact interior_mono (show A ⊆ T.extendRegion A W from subset_union_left) hi
  have hf : p ∈ _root_.frontier A := ⟨subset_closure hp,hi⟩
  rw [h.frontier] at hf
  obtain ⟨z,rfl⟩ := hf
  have ht : Y.map z ∈ T.chart.target := T.zero z ▸ T.chart.map_source (T.zero_mem z)
  exact mem_interior_iff_mem_nhds.mpr (h.extend_near hW ht (((h.side _ ht).mp hp).trans_lt hW))

variable [T2Space M]

omit [CompactSpace S] in
theorem SignedSearch.fixed_shield (hs : SignedSearch data B σ k μ H)
    (ht : T.Represents (supportRegion data σ.factor k H)) (hW : 0 < W) :
    ∃ δ > (0:ℝ), k + δ < 0 ∧ ∀ b ≤ k + δ,
      supportRegion data σ.factor b H ⊆
        _root_.interior (T.extendRegion (supportRegion data σ.factor k H) W) := by
  let U := _root_.interior (T.extendRegion (supportRegion data σ.factor k H) W)
  obtain ⟨d,hd,he⟩ := hs.shield (hs.compact.diff (show IsOpen U from isOpen_interior))
    (Set.disjoint_left.mpr fun _ hp hq => hp.2 (ht.cover hW hq))
  obtain ⟨δ,hδ,hlt⟩ := exists_between (lt_min hd (neg_pos.mpr hs.negative))
  obtain ⟨hl,hu⟩ := lt_min_iff.mp hlt
  refine ⟨δ,hδ,by linarith,?_⟩
  intro b hb p hp
  by_contra hv
  exact Set.disjoint_left.mp (he b (hb.trans (by linarith)))
    ⟨supportRegion_subset _ _ _ hs.compact.isClosed hp,hv⟩ hp

omit [CompactSpace S] in
theorem SearchCore.extend_domain {K Q : Set M} {w : ℝ}
    (hc : SearchCore data K w μ) (hH : IsCompact H) (hQ : IsCompact Q)
    (h : Q ∩ K ⊆ H) (hk : k ≤ 0) :
    supportRegion data s k (H ∪ Q) = supportRegion data s k H := by
  have hU := hH.union hQ
  have hi := supportRegion_subset data s k hU.isClosed
  have hx := supportRegion_bound data s k (H ∪ Q)
  have hc' := supportRegion_closed data s k (H ∪ Q)
  have hK := hc.confine s k hk _ (hU.of_isClosed_subset hc' hi) hx
  apply Set.Subset.antisymm
  · exact hx.subset_region hc' fun _ hp =>
      (hi hp).elim id fun hq => h ⟨hq,interior_subset (hK hp)⟩
  exact (supportRegion_bound data s k H).subset_region (supportRegion_closed _ _ _ _)
    ((supportRegion_subset _ _ _ hH.isClosed).trans subset_union_left)

end JSPPenrose.FixedProfileJet.ExhaustionData
