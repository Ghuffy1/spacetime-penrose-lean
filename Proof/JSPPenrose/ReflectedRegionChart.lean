module

public import JSPPenrose.SmoothRegionChart

/-!
Normal reflection of the same smooth surface chart places the region in
the upper half-space used by the coordinate boundary-flux theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def reflectNormal (chart : SmoothCoordinateChart M) : SmoothCoordinateChart M where
  chart := chart.chart.transHomeomorph (NeumannReflection.reflection (0 : SpatialIndex)).toHomeomorph
  chart_smooth := by
    change ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞
      (NeumannReflection.reflection (0 : SpatialIndex) ∘ chart.chart) chart.chart.source
    exact (NeumannReflection.reflection (0 : SpatialIndex)).toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
      chart.chart_smooth
  inverse_smooth := by
    change ContMDiffOn 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞
      (chart.chart.symm ∘ (NeumannReflection.reflection (0 : SpatialIndex)).symm)
      ((NeumannReflection.reflection (0 : SpatialIndex)).symm ⁻¹' chart.chart.target)
    exact chart.inverse_smooth.comp
      (NeumannReflection.reflection (0 : SpatialIndex)).symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn
        (fun _ hpoint => hpoint)

theorem reflectNormal_source (chart : SmoothCoordinateChart M) :
    chart.reflectNormal.chart.source = chart.chart.source := rfl

theorem reflectNormal_apply (chart : SmoothCoordinateChart M) (point : M) :
    chart.reflectNormal.chart point = NeumannReflection.reflection (0 : SpatialIndex) (chart.chart point) := rfl

theorem reflectNormal_normal (chart : SmoothCoordinateChart M) (point : M) :
    chart.reflectNormal.chart point 0 = -chart.chart point 0 := by
  rw [reflectNormal_apply, NeumannReflection.reflection_apply_normal]

theorem reflectNormal_side (chart : SmoothCoordinateChart M) {region : Set M}
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ chart.chart point 0 ≤ 0) :
    ∀ point ∈ chart.reflectNormal.chart.source,
      point ∈ region ↔ 0 ≤ chart.reflectNormal.chart point 0 := by
  intro point hpoint
  rw [reflectNormal_normal, neg_nonneg]
  exact hside point hpoint

theorem interior_nonnegative_coordinate :
    interior {coordinate : SpatialPoint | 0 ≤ coordinate 0} =
      {coordinate : SpatialPoint | 0 < coordinate 0} :=
  interior_halfSpace 2 0 0

theorem frontier_nonnegative_coordinate :
    frontier {coordinate : SpatialPoint | 0 ≤ coordinate 0} =
      {coordinate : SpatialPoint | coordinate 0 = 0} := by
  simpa only [eq_comm] using (frontier_halfSpace (n := 3) 2 0 0)

theorem isImage_nonnegative_of_region_side (chart : SmoothCoordinateChart M) {region : Set M}
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ 0 ≤ chart.chart point 0) :
    chart.chart.IsImage region {coordinate : SpatialPoint | 0 ≤ coordinate 0} := by
  intro point hpoint
  exact (hside point hpoint).symm

theorem isImage_positive_of_region_side (chart : SmoothCoordinateChart M) {region : Set M}
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ 0 ≤ chart.chart point 0) :
    chart.chart.IsImage (interior region) {coordinate : SpatialPoint | 0 < coordinate 0} := by
  have h := (chart.isImage_nonnegative_of_region_side hside).interior
  rwa [interior_nonnegative_coordinate] at h

theorem isImage_zero_of_nonnegative_region_side (chart : SmoothCoordinateChart M) {region : Set M}
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ 0 ≤ chart.chart point 0) :
    chart.chart.IsImage (frontier region) {coordinate : SpatialPoint | coordinate 0 = 0} := by
  have h := (chart.isImage_nonnegative_of_region_side hside).frontier
  rwa [frontier_nonnegative_coordinate] at h

theorem image_region_of_nonnegative_side (chart : SmoothCoordinateChart M) {region : Set M}
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ 0 ≤ chart.chart point 0) :
    chart.chart '' (chart.chart.source ∩ region) =
      chart.chart.target ∩ {coordinate : SpatialPoint | 0 ≤ coordinate 0} :=
  (chart.isImage_nonnegative_of_region_side hside).image_eq

theorem image_interior_of_nonnegative_region_side (chart : SmoothCoordinateChart M) {region : Set M}
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ 0 ≤ chart.chart point 0) :
    chart.chart '' (chart.chart.source ∩ interior region) =
      chart.chart.target ∩ {coordinate : SpatialPoint | 0 < coordinate 0} :=
  (chart.isImage_positive_of_region_side hside).image_eq

theorem image_frontier_of_nonnegative_region_side (chart : SmoothCoordinateChart M) {region : Set M}
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ 0 ≤ chart.chart point 0) :
    chart.chart '' (chart.chart.source ∩ frontier region) =
      chart.chart.target ∩ {coordinate : SpatialPoint | coordinate 0 = 0} :=
  (chart.isImage_zero_of_nonnegative_region_side hside).image_eq

theorem inverse_region_iff_nonnegative_of_region_side (chart : SmoothCoordinateChart M)
    {region : Set M}
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ 0 ≤ chart.chart point 0)
    {coordinate : SpatialPoint} (hcoordinate : coordinate ∈ chart.chart.target) :
    chart.chart.symm coordinate ∈ region ↔ 0 ≤ coordinate 0 :=
  (chart.isImage_nonnegative_of_region_side hside).symm_apply_mem_iff hcoordinate

theorem inverse_interior_iff_positive_of_region_side (chart : SmoothCoordinateChart M)
    {region : Set M}
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ 0 ≤ chart.chart point 0)
    {coordinate : SpatialPoint} (hcoordinate : coordinate ∈ chart.chart.target) :
    chart.chart.symm coordinate ∈ interior region ↔ 0 < coordinate 0 :=
  (chart.isImage_positive_of_region_side hside).symm_apply_mem_iff hcoordinate

theorem inverse_frontier_iff_zero_of_nonnegative_region_side (chart : SmoothCoordinateChart M)
    {region : Set M}
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ 0 ≤ chart.chart point 0)
    {coordinate : SpatialPoint} (hcoordinate : coordinate ∈ chart.chart.target) :
    chart.chart.symm coordinate ∈ frontier region ↔ coordinate 0 = 0 :=
  (chart.isImage_zero_of_nonnegative_region_side hside).symm_apply_mem_iff hcoordinate

end

end JSPPenrose.SmoothCoordinateChart

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Manifold Set
open scoped Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem exists_inward_smoothCoordinateChart (surface : EmbeddedSurface M S) {region : Set M}
    (hregular : closure (interior region) = region)
    (hfrontier : frontier region ⊆ range surface.map)
    (point : S) (hpoint : surface.map point ∈ frontier region)
    (hinterior : (𝓡∂ 3).IsInteriorPoint (surface.map point)) :
    ∃ coordinateChart : SmoothCoordinateChart M,
      surface.map point ∈ coordinateChart.chart.source ∧
      coordinateChart.chart (surface.map point) 0 = 0 ∧
      (∀ x ∈ coordinateChart.chart.source, (𝓡∂ 3).IsInteriorPoint x) ∧
      (∀ x ∈ coordinateChart.chart.source, x ∈ region ↔ 0 ≤ coordinateChart.chart x 0) ∧
      coordinateChart.chart.IsImage (interior region) {coordinate : SpatialPoint | 0 < coordinate 0} ∧
      coordinateChart.chart.IsImage (frontier region) {coordinate : SpatialPoint | coordinate 0 = 0} := by
  obtain ⟨chart, hsource, hzero, hsourceInterior, hside, _hsurface, _hboundary⟩ :=
    surface.exists_outward_smoothCoordinateChart hregular hfrontier point hpoint hinterior
  have hsideReflected := chart.reflectNormal_side hside
  refine ⟨chart.reflectNormal, hsource, ?_, hsourceInterior, hsideReflected,
    chart.reflectNormal.isImage_positive_of_region_side hsideReflected,
    chart.reflectNormal.isImage_zero_of_nonnegative_region_side hsideReflected⟩
  rw [SmoothCoordinateChart.reflectNormal_normal, hzero, neg_zero]

end

end JSPPenrose.EmbeddedSurface
