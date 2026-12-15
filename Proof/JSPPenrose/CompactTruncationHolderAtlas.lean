module

public import JSPPenrose.CompactHolderCoordinatePatch
public import JSPPenrose.CoordinateTruncationGeometry

/-! A finite compact atlas covers the whole closed truncation, including its artificial boundary. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Metric Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] in
theorem exists_compact_holder_patch_of_half_chart
    (carrier : Set M) (chart : SmoothCoordinateChart M) (point : M)
    (hpoint : point ∈ chart.chart.source) (hzero : chart.chart point = 0)
    (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall (0 : SpatialPoint) radius ⊆ chart.chart.target)
    (hside : ∀ other ∈ chart.chart.source,
      other ∈ carrier ↔ 0 ≤ chart.chart other 0) :
    ∃ patch : CompactHolderCoordinatePatch carrier, point ∈ patch.neighborhood := by
  let region := closedBall (0 : SpatialPoint) radius ∩ range (𝓡∂ 3)
  let neighborhood := chart.chart.source ∩ chart.chart ⁻¹' ball (0 : SpatialPoint) radius
  have hmodel : (0 : SpatialPoint) ∈ range (𝓡∂ 3) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    simp
  have hregionTarget : region ⊆ chart.chart.target := inter_subset_left.trans htarget
  let patch : CompactHolderCoordinatePatch carrier := {
    region := region
    compact := (isCompact_closedBall _ _).inter_right (𝓡∂ 3).isClosed_range
    convex := (convex_closedBall _ _).inter (𝓡∂ 3).convex_range
    closure_interior := closure_interior_closedBall_inter_model hmodel hradius
    uniqueDiff := uniqueDiffOn_closedBall_inter_halfSpace hmodel hradius
    coordinate := chart.chart
    parametrization := chart.chart.symm
    neighborhood := neighborhood
    neighborhood_open := chart.chart.isOpen_inter_preimage isOpen_ball
    coordinate_mapsTo := by
      intro other hother
      refine ⟨ball_subset_closedBall hother.1.2, ?_⟩
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact (hside other hother.1.1).mp hother.2
    parametrization_mapsTo := by
      intro other hother
      have hsource := chart.chart.map_target (hregionTarget hother)
      apply (hside (chart.chart.symm other) hsource).mpr
      rw [chart.chart.right_inv (hregionTarget hother)]
      have hupper := hother.2
      rwa [range_modelWithCornersEuclideanHalfSpace] at hupper
    coordinate_parametrization := fun other hother => chart.chart.right_inv (hregionTarget hother)
    parametrization_coordinate := fun other hother => chart.chart.left_inv hother.1.1
    coordinate_smooth := chart.chart_smooth.mono inter_subset_left
    parametrization_smooth := chart.inverse_smooth.mono hregionTarget }
  refine ⟨patch, hpoint, ?_⟩
  change chart.chart point ∈ ball (0 : SpatialPoint) radius
  rw [hzero]
  exact mem_ball_self hradius

namespace AsymptoticEnd

theorem sphere_chart_mem_closed_truncation_iff
    (endChart : AsymptoticEnd M) (radius : ℝ) (hlarge : endChart.radius < radius)
    (chart : SmoothCoordinateChart M) (hsource : chart.chart.source ⊆ endChart.chart.source)
    (hpositive : ∀ point ∈ chart.chart.source,
      point ∈ interior (endChart.outerTail radius)ᶜ ↔ 0 < chart.chart point 0)
    (hface : ∀ point ∈ chart.chart.source,
      ‖endChart.chart point‖ = radius ↔ chart.chart point 0 = 0) :
    ∀ point ∈ chart.chart.source,
      point ∈ (endChart.outerTail radius)ᶜ ↔ 0 ≤ chart.chart point 0 := by
  intro point hpoint
  constructor
  · intro hmember
    have hnorm := (endChart.mem_compl_outerTail_iff_norm_le hlarge.le (hsource hpoint)).mp hmember
    rcases lt_or_eq_of_le hnorm with hstrict | hequal
    · have hinterior := (ArtificialSphereCoordinates.mem_truncation_iff_norm_lt
        endChart (endChart.radius_pos.trans hlarge) hlarge.le (hsource hpoint)).mpr hstrict
      exact ((hpositive point hpoint).mp hinterior).le
    · exact le_of_eq ((hface point hpoint).mp hequal).symm
  · intro hnonnegative
    rcases lt_or_eq_of_le hnonnegative with hstrict | hequal
    · exact interior_subset ((hpositive point hpoint).mpr hstrict)
    · exact (endChart.mem_compl_outerTail_iff_norm_le hlarge.le (hsource hpoint)).mpr
        ((hface point hpoint).mpr hequal.symm).le

theorem exists_compact_holder_patch_on_closed_truncation
    (endChart : AsymptoticEnd M) (radius : ℝ) (hlarge : endChart.radius < radius)
    (hcore : endChart.compactSet ⊆ interior (endChart.outerTail radius)ᶜ)
    (point : M) (hpoint : point ∈ (endChart.outerTail radius)ᶜ) :
    ∃ patch : CompactHolderCoordinatePatch ((endChart.outerTail radius)ᶜ),
      point ∈ patch.neighborhood := by
  rcases (endChart.mem_compl_outerTail_iff_interior_or_sphere hlarge.le hcore point).mp hpoint with
    hinterior | ⟨hsource, hnorm⟩
  · exact exists_compact_holder_patch_of_interior point hinterior
  · obtain ⟨chart, localRadius, hlocalRadius, hcenter, hzero, htarget, hchartSource,
      hpositive, hface⟩ := ArtificialSphereCoordinates.exists_smooth_artificial_sphere_chart
        endChart radius hlarge (endChart.chart point) hnorm
    have hpointEq : endChart.chart.symm (endChart.chart point) = point :=
      endChart.chart.left_inv hsource
    rw [hpointEq] at hcenter hzero
    exact exists_compact_holder_patch_of_half_chart ((endChart.outerTail radius)ᶜ)
      chart point hcenter hzero localRadius hlocalRadius htarget
      (endChart.sphere_chart_mem_closed_truncation_iff radius hlarge chart hchartSource hpositive hface)

theorem exists_finite_closed_truncation_holder_atlas
    (endChart : AsymptoticEnd M) (radius : ℝ) (hlarge : endChart.radius < radius)
    (hcore : endChart.compactSet ⊆ interior (endChart.outerTail radius)ᶜ)
    (hcompact : IsCompact ((endChart.outerTail radius)ᶜ)) :
    ∃ (indices : Finset ↥((endChart.outerTail radius)ᶜ))
      (patch : indices → CompactHolderCoordinatePatch ((endChart.outerTail radius)ᶜ)),
      ∀ point ∈ (endChart.outerTail radius)ᶜ,
        ∃ index : indices, point ∈ (patch index).neighborhood ∧
          ∃ coordinate ∈ (patch index).region, (patch index).parametrization coordinate = point :=
  exists_finite_compact_holder_cover hcompact
    (endChart.exists_compact_holder_patch_on_closed_truncation radius hlarge hcore)

end AsymptoticEnd

end

end JSPPenrose
