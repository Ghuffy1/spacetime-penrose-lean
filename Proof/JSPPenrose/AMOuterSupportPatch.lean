import JSPPenrose.AMOuterPlates
import JSPPenrose.SupportChart

/-! Coordinate neighborhoods of the support and their admissible compact enlargements. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter


variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


open JSPPenrose.AMOuter.Curvature.Sheets
variable {H : Set M} {S : Set SpatialPoint} {z : SpatialPoint}

def patch (c : SmoothCoordinateChart M) (D : Set M) : Set SpatialPoint :=
  c.chart.target ∩ c.chart.symm ⁻¹' D

theorem symm_image_nhds (hz : z ∈ c.chart.target) (hS : S ∈ 𝓝 z) :
    c.chart.symm '' S ∈ 𝓝 (c.chart.symm z) := by
  have ht := c.chart.map_target hz
  have h' : c.chart ⁻¹' S ∈ 𝓝 (c.chart.symm z) :=
    (c.chart.continuousAt ht).preimage_mem_nhds (by rwa [c.chart.right_inv hz])
  filter_upwards [c.chart.open_source.mem_nhds ht,h'] with p hp h
  exact ⟨c.chart p,h,c.chart.left_inv hp⟩

theorem patch_nhds (hz : z ∈ c.chart.target) :
    patch c D ∈ 𝓝 z ↔ D ∈ 𝓝 (c.chart.symm z) := by
  constructor
  · intro h
    exact mem_of_superset (symm_image_nhds hz h) (image_subset_iff.mpr inter_subset_right)
  intro h
  exact inter_mem (c.chart.open_target.mem_nhds hz) ((c.chart.continuousAt_symm hz).preimage_mem_nhds h)

theorem patch_interior (hz : z ∈ c.chart.target) :
    z ∈ interior (patch c D) ↔ c.chart.symm z ∈ interior D := by
  rw [mem_interior_iff_mem_nhds,patch_nhds hz,mem_interior_iff_mem_nhds]

theorem patch_frontier (hz : z ∈ c.chart.target) (hd : IsClosed D) :
    z ∈ frontier (patch c D) ↔ c.chart.symm z ∈ frontier D := by
  have h : z ∈ closure (patch c D) ↔ c.chart.symm z ∈ D := by
    refine ⟨fun hh => ?_,fun hh => subset_closure (show z ∈ patch c D from ⟨hz,hh⟩)⟩
    by_contra hn
    have hf := (c.chart.continuousAt_symm hz).preimage_mem_nhds (hd.isOpen_compl.mem_nhds hn)
    obtain ⟨y,hy,hy'⟩ := ((mem_closure_iff_frequently.mp hh).and_eventually hf).exists
    exact hy' hy.2
  rw [frontier,frontier,Set.mem_sdiff,Set.mem_sdiff,h,hd.closure_eq,patch_interior hz]

variable [T2Space M]

theorem patch_enlarge (hd : D = supportRegion data s k H) (hH : D ⊆ H)
    (hs : IsCompact S) (ht : S ⊆ patch c H)
    (hb : ∀ z ∈ S, z ∉ patch c D → BoundAt data s k (D ∪ c.chart.symm '' S) (c.chart.symm z)) :
    S ⊆ patch c D := by
  subst D
  let D := supportRegion data s k H
  let U := D ∪ c.chart.symm '' S
  have hu : ExpansionBound data s k U := by
    intro e v hv hp
    suffices h : BoundAt data s k U (e.chart.symm v) from h e v hv rfl
    by_cases h : e.chart.symm v ∈ D
    · exact ((supportRegion_bound data s k H).point h).enlarge (Eventually.of_forall fun _ => Or.inl)
    obtain ⟨z,hz,he⟩ := hp.resolve_left h
    rw [← he] at h ⊢
    exact hb z hz fun hz' => h hz'.2
  have hc : IsClosed U := (supportRegion_closed data s k H).union
    (hs.image_of_continuousOn (c.chart.continuousOn_symm.mono (ht.trans inter_subset_left))).isClosed
  have hi : U ⊆ H := union_subset hH
    (image_subset_iff.mpr (ht.trans inter_subset_right))
  exact fun z hz => ⟨(ht hz).1,hu.subset_region hc hi (.inr ⟨z,hz,rfl⟩)⟩

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
