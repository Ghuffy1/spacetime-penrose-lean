module

public import JSPPenrose.SurfaceProductChart

/-!
Regular closed regions bounded by an embedded surface occupy one side
of the surface in its local product coordinates.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.ProductChart

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S] {surface : EmbeddedSurface M S} {point : S}

def regularImage (localChart : surface.ProductChart point) (region : Set M) : Set (SurfacePoint × ℝ) :=
  closure (localChart.chart '' (localChart.chart.source ∩ interior region))

theorem regularImage_isClosed (localChart : surface.ProductChart point) (region : Set M) :
    IsClosed (localChart.regularImage region) := isClosed_closure

theorem regularImage_isRegular (localChart : surface.ProductChart point) (region : Set M) :
    closure (interior (localChart.regularImage region)) = localChart.regularImage region := by
  let imageSet := localChart.chart '' (localChart.chart.source ∩ interior region)
  have hopen : IsOpen imageSet := localChart.chart.isOpen_image_source_inter isOpen_interior
  apply Subset.antisymm
  · exact isClosed_closure.closure_subset_iff.mpr interior_subset
  · exact closure_mono hopen.subset_interior_closure

theorem isImage_regularImage (localChart : surface.ProductChart point) {region : Set M}
    (hregular : closure (interior region) = region) :
    localChart.chart.IsImage region (localChart.regularImage region) := by
  have himage : localChart.chart.IsImage (interior region)
      (localChart.chart '' (localChart.chart.source ∩ interior region)) := by
    intro x hx
    constructor
    · rintro ⟨other, ⟨hother, hregion⟩, hequal⟩
      have heq : other = x := localChart.chart.injOn hother hx hequal
      rwa [← heq]
    · intro hregion
      exact ⟨x, ⟨hx, hregion⟩, rfl⟩
  have hclosure := himage.closure
  rwa [hregular] at hclosure

theorem region_side (localChart : surface.ProductChart point) {region : Set M}
    (hregular : closure (interior region) = region)
    (hfrontier : frontier region ⊆ range surface.map)
    (hpoint : surface.map point ∈ frontier region) :
    (∀ x ∈ localChart.chart.source, x ∈ region ↔ (localChart.chart x).2 ≤ 0) ∨
    (∀ x ∈ localChart.chart.source, x ∈ region ↔ 0 ≤ (localChart.chart x).2) := by
  have himage := localChart.isImage_regularImage hregular
  have hcoordinatePoint : (localChart.center, 0) ∈ frontier (localChart.regularImage region) := by
    rw [← localChart.center_eq]
    exact (himage.frontier localChart.mem_source).mpr hpoint
  have hcoordinatePlane : ∀ coordinate ∈
      Metric.ball localChart.center localChart.horizontalRadius ×ˢ
        Ioo (-localChart.verticalRadius) localChart.verticalRadius,
      coordinate ∈ frontier (localChart.regularImage region) → coordinate.2 = 0 := by
    intro coordinate hcoordinate hboundary
    have htarget : coordinate ∈ localChart.chart.target := by
      rwa [localChart.target_eq]
    have hsource := localChart.chart.map_target htarget
    have hboundaryOriginal := (himage.frontier.symm_apply_mem_iff htarget).mpr hboundary
    have hzero := (localChart.zero_set _ hsource).mpr (hfrontier hboundaryOriginal)
    rwa [localChart.chart.right_inv htarget] at hzero
  have hsides := region_side_in_product_neighborhood
    (localChart.regularImage_isClosed region) (localChart.regularImage_isRegular region)
    Metric.isOpen_ball (convex_ball localChart.center localChart.horizontalRadius).isPreconnected
    (Metric.mem_ball_self localChart.horizontalRadius_pos) localChart.verticalRadius_pos
    hcoordinatePoint hcoordinatePlane
  rcases hsides with hnegative | hpositive
  · left
    intro x hx
    exact (himage hx).symm.trans (hnegative (localChart.chart x)
      (by simpa only [← localChart.target_eq] using localChart.chart.map_source hx))
  · right
    intro x hx
    exact (himage hx).symm.trans (hpositive (localChart.chart x)
      (by simpa only [← localChart.target_eq] using localChart.chart.map_source hx))

theorem local_frontier_eq_surface (localChart : surface.ProductChart point) {region : Set M}
    (hregular : closure (interior region) = region)
    (hfrontier : frontier region ⊆ range surface.map)
    (hpoint : surface.map point ∈ frontier region) {x : M} (hx : x ∈ localChart.chart.source) :
    x ∈ frontier region ↔ x ∈ range surface.map := by
  refine ⟨fun hboundary => hfrontier hboundary, fun hsurface => ?_⟩
  have hzero := (localChart.zero_set x hx).mpr hsurface
  rcases localChart.region_side hregular hfrontier hpoint with hnegative | hpositive
  · have himage : localChart.chart.IsImage region ((univ : Set SurfacePoint) ×ˢ Iic (0 : ℝ)) := by
      intro other hother
      simpa only [mem_prod, mem_univ, true_and, mem_Iic] using (hnegative other hother).symm
    apply (himage.frontier hx).mp
    simp [frontier, closure_prod_eq, interior_prod_eq, hzero]
  · have himage : localChart.chart.IsImage region ((univ : Set SurfacePoint) ×ˢ Ici (0 : ℝ)) := by
      intro other hother
      simpa only [mem_prod, mem_univ, true_and, mem_Ici] using (hpositive other hother).symm
    apply (himage.frontier hx).mp
    simp [frontier, closure_prod_eq, interior_prod_eq, hzero]

end

end JSPPenrose.EmbeddedSurface.ProductChart

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem isOpen_frontier_preimage (surface : EmbeddedSurface M S) {region : Set M}
    (hregular : closure (interior region) = region)
    (hfrontier : frontier region ⊆ range surface.map)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point)) :
    IsOpen (surface.map ⁻¹' frontier region) := by
  apply isOpen_iff_mem_nhds.mpr
  intro point hpoint
  obtain ⟨localChart⟩ := surface.exists_productChart point (hinterior point)
  have hneighborhood := surface.smoothEmbedding.contMDiff.continuous.continuousAt.preimage_mem_nhds
    (localChart.chart.open_source.mem_nhds localChart.mem_source)
  apply mem_of_superset hneighborhood
  intro other hother
  exact (localChart.local_frontier_eq_surface hregular hfrontier hpoint hother).mpr
    (mem_range_self other)

theorem isClopen_frontier_preimage (surface : EmbeddedSurface M S) {region : Set M}
    (hregular : closure (interior region) = region)
    (hfrontier : frontier region ⊆ range surface.map)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point)) :
    IsClopen (surface.map ⁻¹' frontier region) := by
  exact ⟨isClosed_frontier.preimage surface.smoothEmbedding.contMDiff.continuous,
    surface.isOpen_frontier_preimage hregular hfrontier hinterior⟩

theorem connectedComponent_subset_frontier (surface : EmbeddedSurface M S) {region : Set M}
    (hregular : closure (interior region) = region)
    (hfrontier : frontier region ⊆ range surface.map)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point))
    {point : S} (hpoint : surface.map point ∈ frontier region) :
    connectedComponent point ⊆ surface.map ⁻¹' frontier region :=
  (surface.isClopen_frontier_preimage hregular hfrontier hinterior).connectedComponent_subset hpoint

theorem exists_local_outward_definingFunction (surface : EmbeddedSurface M S) {region : Set M}
    (hregular : closure (interior region) = region)
    (hfrontier : frontier region ⊆ range surface.map)
    (point : S) (hpoint : surface.map point ∈ frontier region)
    (hinterior : (𝓡∂ 3).IsInteriorPoint (surface.map point)) :
    ∃ function : M → ℝ, ∀ᶠ x in 𝓝 (surface.map point),
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function x ∧
      mvfderiv (I := 𝓡∂ 3) function x ≠ 0 ∧
      (x ∈ region ↔ function x ≤ 0) ∧
      (x ∈ range surface.map ↔ function x = 0) := by
  obtain ⟨localChart⟩ := surface.exists_productChart point hinterior
  rcases localChart.region_side hregular hfrontier hpoint with hnegative | hpositive
  · refine ⟨fun x => (localChart.chart x).2, ?_⟩
    filter_upwards [localChart.chart.open_source.mem_nhds localChart.mem_source] with x hx
    exact ⟨localChart.height_smooth x hx, localChart.height_regular x hx,
      hnegative x hx, (localChart.zero_set x hx).symm⟩
  · refine ⟨fun x => -(localChart.chart x).2, ?_⟩
    filter_upwards [localChart.chart.open_source.mem_nhds localChart.mem_source] with x hx
    refine ⟨(localChart.height_smooth x hx).neg, ?_, ?_, ?_⟩
    · change mvfderiv (I := 𝓡∂ 3) (-(fun y : M => (localChart.chart y).2)) x ≠ 0
      rw [mvfderiv_neg]
      exact neg_ne_zero.mpr (localChart.height_regular x hx)
    · simpa only [neg_nonpos] using hpositive x hx
    · simpa only [neg_eq_zero] using (localChart.zero_set x hx).symm

end

end JSPPenrose.EmbeddedSurface
