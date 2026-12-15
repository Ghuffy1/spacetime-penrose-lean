module

public import JSPPenrose.BoundaryModel

/-!
Boundary points and boundary charts of the original three-dimensional
manifold, expressed in the two-dimensional boundary-plane coordinates.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold Classical

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

abbrev BoundaryPoint (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] :=
  (𝓡∂ 3).boundary M

theorem boundary_iff_chart_zero (center point : M)
    (hpoint : point ∈ (chartAt (EuclideanHalfSpace 3) center).source) :
    point ∈ (𝓡∂ 3).boundary M ↔
      (chartAt (EuclideanHalfSpace 3) center point).val 0 = 0 := by
  let chart := chartAt (EuclideanHalfSpace 3) center
  have hmodel : range (𝓡∂ 3) = {point : SpatialPoint | 0 ≤ point 0} :=
    range_euclideanHalfSpace 3
  have hinterior : (𝓡∂ 3).IsInteriorPoint point ↔ 0 < (chart point).val 0 := by
    rw [(𝓡∂ 3).isInteriorPoint_iff_of_mem_atlas (n := ∞)
      (by simp) (chart_mem_atlas _ center) hpoint]
    constructor
    · intro h
      have hrange := chart.interior_extend_target_subset_interior_range h
      rw [hmodel, interior_halfSpace] at hrange
      exact hrange
    · intro h
      apply chart.mem_interior_extend_target (chart.map_source hpoint)
      rw [hmodel, interior_halfSpace]
      exact h
  change (𝓡∂ 3).IsBoundaryPoint point ↔ _
  rw [(𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint, hinterior]
  have hnonneg := (chart point).property
  exact ⟨fun h => le_antisymm (not_lt.mp h) hnonneg, fun h => by rw [h]; exact lt_irrefl _⟩

namespace BoundaryPoint

def chartInversePoint (center : BoundaryPoint M) (coordinate : SurfacePoint) : M :=
  (chartAt (EuclideanHalfSpace 3) center.val).symm (BoundaryModel.halfSpaceInclusion coordinate)

theorem chartInversePoint_mem (center : BoundaryPoint M) {coordinate : SurfacePoint}
    (hcoordinate : BoundaryModel.halfSpaceInclusion coordinate ∈
      (chartAt (EuclideanHalfSpace 3) center.val).target) :
    chartInversePoint center coordinate ∈ (𝓡∂ 3).boundary M := by
  let chart := chartAt (EuclideanHalfSpace 3) center.val
  apply (boundary_iff_chart_zero center.val _ (chart.map_target hcoordinate)).mpr
  change (chart (chart.symm (BoundaryModel.halfSpaceInclusion coordinate))).val 0 = 0
  rw [chart.right_inv hcoordinate]
  exact BoundaryModel.inclusion_zero coordinate

def chartInverse (center : BoundaryPoint M) (coordinate : SurfacePoint) : BoundaryPoint M :=
  if hboundary : chartInversePoint center coordinate ∈ (𝓡∂ 3).boundary M then
    ⟨chartInversePoint center coordinate, hboundary⟩
  else center

theorem chartInverse_val (center : BoundaryPoint M) {coordinate : SurfacePoint}
    (hcoordinate : BoundaryModel.halfSpaceInclusion coordinate ∈
      (chartAt (EuclideanHalfSpace 3) center.val).target) :
    (chartInverse center coordinate).val = chartInversePoint center coordinate := by
  simp only [chartInverse, dite_eq_left (chartInversePoint_mem center hcoordinate)]

def chart (center : BoundaryPoint M) : OpenPartialHomeomorph (BoundaryPoint M) SurfacePoint where
  toFun point := BoundaryModel.projection (chartAt (EuclideanHalfSpace 3) center.val point.val).val
  invFun := chartInverse center
  source := {point | point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source}
  target := {coordinate | BoundaryModel.halfSpaceInclusion coordinate ∈
    (chartAt (EuclideanHalfSpace 3) center.val).target}
  map_source' point hpoint := by
    have hzero := (boundary_iff_chart_zero center.val point.val hpoint).mp point.property
    have hvalue : BoundaryModel.halfSpaceInclusion
        (BoundaryModel.projection (chartAt (EuclideanHalfSpace 3) center.val point.val).val) =
        chartAt (EuclideanHalfSpace 3) center.val point.val := by
      apply Subtype.ext
      exact BoundaryModel.inclusion_projection hzero
    change BoundaryModel.halfSpaceInclusion
      (BoundaryModel.projection (chartAt (EuclideanHalfSpace 3) center.val point.val).val) ∈
        (chartAt (EuclideanHalfSpace 3) center.val).target
    rw [hvalue]
    exact (chartAt (EuclideanHalfSpace 3) center.val).map_source hpoint
  map_target' coordinate hcoordinate := by
    change (chartInverse center coordinate).val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source
    rw [chartInverse_val center hcoordinate]
    exact (chartAt (EuclideanHalfSpace 3) center.val).map_target hcoordinate
  left_inv' point hpoint := by
    apply Subtype.ext
    have hzero := (boundary_iff_chart_zero center.val point.val hpoint).mp point.property
    have hvalue : BoundaryModel.halfSpaceInclusion
        (BoundaryModel.projection (chartAt (EuclideanHalfSpace 3) center.val point.val).val) =
        chartAt (EuclideanHalfSpace 3) center.val point.val := by
      apply Subtype.ext
      exact BoundaryModel.inclusion_projection hzero
    rw [chartInverse_val center (by rw [hvalue]; exact
      (chartAt (EuclideanHalfSpace 3) center.val).map_source hpoint)]
    unfold chartInversePoint
    rw [hvalue, (chartAt (EuclideanHalfSpace 3) center.val).left_inv hpoint]
  right_inv' coordinate hcoordinate := by
    rw [chartInverse_val center hcoordinate]
    unfold chartInversePoint
    rw [(chartAt (EuclideanHalfSpace 3) center.val).right_inv hcoordinate]
    exact BoundaryModel.projection_inclusion coordinate
  open_source := (chartAt (EuclideanHalfSpace 3) center.val).open_source.preimage continuous_subtype_val
  open_target := (chartAt (EuclideanHalfSpace 3) center.val).open_target.preimage
    BoundaryModel.halfSpaceInclusion_continuous
  continuousOn_toFun := BoundaryModel.projection.continuous.comp_continuousOn
    (continuous_subtype_val.comp_continuousOn
      ((chartAt (EuclideanHalfSpace 3) center.val).continuousOn.comp
        continuous_subtype_val.continuousOn (fun _ hpoint => hpoint)))
  continuousOn_invFun := by
    let target : Set SurfacePoint := {coordinate | BoundaryModel.halfSpaceInclusion coordinate ∈
      (chartAt (EuclideanHalfSpace 3) center.val).target}
    have hcontinuous : ContinuousOn (chartInversePoint center) target :=
      (chartAt (EuclideanHalfSpace 3) center.val).continuousOn_invFun.comp
        BoundaryModel.halfSpaceInclusion_continuous.continuousOn (fun _ hpoint => hpoint)
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_induced_rng.mpr
    have hrestricted := continuousOn_iff_continuous_domRestrict.mp hcontinuous
    convert! hrestricted using 1
    funext point
    exact chartInverse_val center point.property

theorem mem_chart_source (point : BoundaryPoint M) : point ∈ (chart point).source :=
  _root_.mem_chart_source (EuclideanHalfSpace 3) point.val

theorem chart_source (center : BoundaryPoint M) :
    (chart center).source = Subtype.val ⁻¹' (chartAt (EuclideanHalfSpace 3) center.val).source := rfl

theorem chart_target (center : BoundaryPoint M) :
    (chart center).target = BoundaryModel.halfSpaceInclusion ⁻¹'
      (chartAt (EuclideanHalfSpace 3) center.val).target := rfl

theorem chart_apply (center point : BoundaryPoint M) :
    chart center point = BoundaryModel.projection
      (chartAt (EuclideanHalfSpace 3) center.val point.val).val := rfl

theorem chart_symm_apply (center : BoundaryPoint M) {coordinate : SurfacePoint}
    (hcoordinate : coordinate ∈ (chart center).target) :
    ((chart center).symm coordinate).val =
      (chartAt (EuclideanHalfSpace 3) center.val).symm (BoundaryModel.halfSpaceInclusion coordinate) :=
  chartInverse_val center hcoordinate

@[instance_reducible]
def chartedSpace : ChartedSpace SurfacePoint (BoundaryPoint M) where
  atlas := Set.range chart
  chartAt := chart
  mem_chart_source := mem_chart_source
  chart_mem_atlas point := ⟨point, rfl⟩

end BoundaryPoint

end

end JSPPenrose
