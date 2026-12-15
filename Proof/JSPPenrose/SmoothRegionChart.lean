module

public import JSPPenrose.SmoothSurfaceProductChart

/-!
Images and inverse-image tests for a regular region in an outward smooth
surface chart. The region interior is the strictly negative half-space.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem interior_nonpositive_coordinate :
    interior {coordinate : SpatialPoint | coordinate 0 ≤ 0} =
      {coordinate : SpatialPoint | coordinate 0 < 0} := by
  change interior ((fun coordinate : SpatialPoint => coordinate 0) ⁻¹' Iic (0 : ℝ)) =
    (fun coordinate : SpatialPoint => coordinate 0) ⁻¹' Iio (0 : ℝ)
  rw [← (PiLp.isOpenMap_apply 2 (fun _ : SpatialIndex => ℝ) 0).preimage_interior_eq_interior_preimage
    (PiLp.continuous_apply 2 (fun _ : SpatialIndex => ℝ) 0) (Iic (0 : ℝ)),
    interior_Iic]

theorem frontier_nonpositive_coordinate :
    frontier {coordinate : SpatialPoint | coordinate 0 ≤ 0} =
      {coordinate : SpatialPoint | coordinate 0 = 0} := by
  have hclosed : IsClosed {coordinate : SpatialPoint | coordinate 0 ≤ 0} :=
    isClosed_le (PiLp.continuous_apply 2 (fun _ : SpatialIndex => ℝ) 0) continuous_const
  rw [frontier, hclosed.closure_eq, interior_nonpositive_coordinate]
  ext coordinate
  change (coordinate 0 ≤ 0 ∧ ¬ coordinate 0 < 0) ↔ coordinate 0 = 0
  constructor
  · rintro ⟨hnonpositive, hnotnegative⟩
    exact le_antisymm hnonpositive (le_of_not_gt hnotnegative)
  · intro hzero
    simp only [hzero, le_refl, lt_self_iff_false, not_false_eq_true, and_self]

theorem isImage_nonpositive_of_region_side (chart : SmoothCoordinateChart M) {region : Set M}
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ chart.chart point 0 ≤ 0) :
    chart.chart.IsImage region {coordinate : SpatialPoint | coordinate 0 ≤ 0} := by
  intro point hpoint
  exact (hside point hpoint).symm

theorem isImage_negative_of_region_side (chart : SmoothCoordinateChart M) {region : Set M}
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ chart.chart point 0 ≤ 0) :
    chart.chart.IsImage (interior region) {coordinate : SpatialPoint | coordinate 0 < 0} := by
  have h := (chart.isImage_nonpositive_of_region_side hside).interior
  rwa [interior_nonpositive_coordinate] at h

theorem isImage_zero_of_region_side (chart : SmoothCoordinateChart M) {region : Set M}
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ chart.chart point 0 ≤ 0) :
    chart.chart.IsImage (frontier region) {coordinate : SpatialPoint | coordinate 0 = 0} := by
  have h := (chart.isImage_nonpositive_of_region_side hside).frontier
  rwa [frontier_nonpositive_coordinate] at h

theorem mem_interior_iff_negative_of_region_side (chart : SmoothCoordinateChart M)
    {region : Set M}
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ chart.chart point 0 ≤ 0)
    {point : M} (hpoint : point ∈ chart.chart.source) :
    point ∈ interior region ↔ chart.chart point 0 < 0 :=
  ((chart.isImage_negative_of_region_side hside) hpoint).symm

theorem image_region_of_side (chart : SmoothCoordinateChart M) {region : Set M}
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ chart.chart point 0 ≤ 0) :
    chart.chart '' (chart.chart.source ∩ region) =
      chart.chart.target ∩ {coordinate : SpatialPoint | coordinate 0 ≤ 0} :=
  (chart.isImage_nonpositive_of_region_side hside).image_eq

theorem image_interior_of_region_side (chart : SmoothCoordinateChart M) {region : Set M}
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ chart.chart point 0 ≤ 0) :
    chart.chart '' (chart.chart.source ∩ interior region) =
      chart.chart.target ∩ {coordinate : SpatialPoint | coordinate 0 < 0} :=
  (chart.isImage_negative_of_region_side hside).image_eq

theorem image_frontier_of_region_side (chart : SmoothCoordinateChart M) {region : Set M}
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ chart.chart point 0 ≤ 0) :
    chart.chart '' (chart.chart.source ∩ frontier region) =
      chart.chart.target ∩ {coordinate : SpatialPoint | coordinate 0 = 0} :=
  (chart.isImage_zero_of_region_side hside).image_eq

theorem inverse_region_iff_nonpositive_of_region_side (chart : SmoothCoordinateChart M)
    {region : Set M}
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ chart.chart point 0 ≤ 0)
    {coordinate : SpatialPoint} (hcoordinate : coordinate ∈ chart.chart.target) :
    chart.chart.symm coordinate ∈ region ↔ coordinate 0 ≤ 0 :=
  (chart.isImage_nonpositive_of_region_side hside).symm_apply_mem_iff hcoordinate

theorem inverse_interior_iff_negative_of_region_side (chart : SmoothCoordinateChart M)
    {region : Set M}
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ chart.chart point 0 ≤ 0)
    {coordinate : SpatialPoint} (hcoordinate : coordinate ∈ chart.chart.target) :
    chart.chart.symm coordinate ∈ interior region ↔ coordinate 0 < 0 :=
  (chart.isImage_negative_of_region_side hside).symm_apply_mem_iff hcoordinate

theorem inverse_frontier_iff_zero_of_region_side (chart : SmoothCoordinateChart M)
    {region : Set M}
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ chart.chart point 0 ≤ 0)
    {coordinate : SpatialPoint} (hcoordinate : coordinate ∈ chart.chart.target) :
    chart.chart.symm coordinate ∈ frontier region ↔ coordinate 0 = 0 :=
  (chart.isImage_zero_of_region_side hside).symm_apply_mem_iff hcoordinate

end

end JSPPenrose.SmoothCoordinateChart
