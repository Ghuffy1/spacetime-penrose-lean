module

public import JSPPenrose.BoundaryPushRegularity

/-!
The inward deformation maps open subsets of the manifold interior to open
subsets of the ambient manifold. This controls the exterior of a transported
enclosing region.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set Topology
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

omit [T2Space M] in
theorem extendedChart_image_isOpen (center : M) {region : Set M}
    (hopen : IsOpen region) (hsource : region ⊆ (extendedChart center).source)
    (hinterior : ∀ point ∈ region, (𝓡∂ 3).IsInteriorPoint point) :
    IsOpen ((extendedChart center) '' region) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨point, hpoint, rfl⟩
  have hchart : point ∈ (chartAt (EuclideanHalfSpace 3) center).source := by
    simpa only [extendedChart, extChartAt_source] using hsource hpoint
  have hcoordinate : (extChartAt (𝓡∂ 3) center) point ∈ interior (range (𝓡∂ 3)) :=
    (chart_interior_iff center point hchart).mp (hinterior point hpoint)
  have hmap : Filter.map (extendedChart center) (𝓝 point) =
      𝓝 ((extendedChart center) point) :=
    (chartAt (EuclideanHalfSpace 3) center).map_extend_nhds_of_mem_interior_range
      hchart hcoordinate
  rw [← hmap]
  exact image_mem_map (hopen.mem_nhds hpoint)

theorem boundaryChartMap_image_isOpen (center : M)
    (coordinateMap : SpatialPoint → SpatialPoint) (hhomeomorph : IsHomeomorph coordinateMap)
    (hmaps : MapsTo coordinateMap (extChartAt (𝓡∂ 3) center).target
      (extChartAt (𝓡∂ 3) center).target)
    {motionSet region : Set M} (hcompact : IsCompact motionSet)
    (hsource : motionSet ⊆ (extChartAt (𝓡∂ 3) center).source)
    (hfixed : ∀ point ∈ (extChartAt (𝓡∂ 3) center).source, point ∉ motionSet →
      coordinateMap ((extChartAt (𝓡∂ 3) center) point) = (extChartAt (𝓡∂ 3) center) point)
    (hopen : IsOpen region)
    (hinterior : ∀ point ∈ region, (𝓡∂ 3).IsInteriorPoint point) :
    IsOpen (boundaryChartMap center coordinateMap '' region) := by
  let chart := extendedChart center
  have hsourceOpen : IsOpen chart.source := by
    change IsOpen (extChartAt (𝓡∂ 3) center).source
    exact isOpen_extChartAt_source center
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨point, hpoint, rfl⟩
  by_cases hchart : point ∈ chart.source
  · let neighborhood := region ∩ chart.source
    have hneighborhood : IsOpen neighborhood := hopen.inter hsourceOpen
    have hcoordinates : IsOpen (coordinateMap '' (chart '' neighborhood)) :=
      hhomeomorph.isOpenMap _ (extendedChart_image_isOpen center hneighborhood
        inter_subset_right (fun other hother => hinterior other hother.1))
    have htarget : coordinateMap '' (chart '' neighborhood) ⊆ chart.target := by
      rintro _ ⟨_, ⟨other, hother, rfl⟩, rfl⟩
      exact hmaps (chart.map_source hother.2)
    have hequal : boundaryChartMap center coordinateMap '' neighborhood =
        chart.symm '' (coordinateMap '' (chart '' neighborhood)) := by
      rw [image_image, image_image]
      apply image_congr
      intro other hother
      exact ChartLocalization.localize_of_mem chart coordinateMap hother.2
    refine ⟨boundaryChartMap center coordinateMap '' neighborhood,
      image_mono inter_subset_left, ?_, ⟨point, ⟨hpoint, hchart⟩, rfl⟩⟩
    rw [hequal, chart.symm_image_eq_source_inter_preimage htarget]
    exact chart.continuousOn.isOpen_inter_preimage hsourceOpen hcoordinates
  · have houtside : point ∉ motionSet := fun hmember => hchart (hsource hmember)
    refine ⟨region \ motionSet, ?_, hopen.sdiff hcompact.isClosed, ?_⟩
    · intro other hother
      exact ⟨other, hother.1, boundaryChartMap_eq_self_off center coordinateMap hfixed hother.2⟩
    · rw [boundaryChartMap_eq_self_off center coordinateMap hfixed houtside]
      exact ⟨hpoint, houtside⟩

namespace BoundaryLocalPush

theorem map_image_isOpen {center : M} (push : BoundaryLocalPush center) {parameter : ℝ}
    (hparameter : 0 ≤ parameter) (hsmall : parameter < push.radius)
    {region : Set M} (hopen : IsOpen region)
    (hinterior : ∀ point ∈ region, (𝓡∂ 3).IsInteriorPoint point) :
    IsOpen (push.map parameter '' region) := by
  have hregular := push.coordinate_regular parameter (by rwa [abs_of_nonneg hparameter])
  apply boundaryChartMap_image_isOpen center _ hregular.1
    (push.maps_target parameter hparameter hsmall) push.motionSet_compact push.motionSet_source
    ?_ hopen hinterior
  intro point hsource houtside
  exact BoundaryModel.inwardPush_of_zero _ _ _ (push.cutoff_zero_off point hsource houtside)

end BoundaryLocalPush

namespace BoundaryPushFamily

theorem compose_image_isOpen (pushes : ∀ point : M, BoundaryLocalPush point) (points : List M)
    {parameter : ℝ} (hparameter : 0 ≤ parameter) (hsmall : parameter < radius pushes points)
    {region : Set M} (hopen : IsOpen region)
    (hinterior : ∀ point ∈ region, (𝓡∂ 3).IsInteriorPoint point) :
    IsOpen (compose pushes points parameter '' region) := by
  induction points with
  | nil => simpa only [compose, image_id] using hopen
  | cons center rest ih =>
      have hfirst := hsmall.trans_le (min_le_left (pushes center).radius (radius pushes rest))
      have hrest := hsmall.trans_le (min_le_right (pushes center).radius (radius pushes rest))
      change IsOpen (((pushes center).map parameter ∘ compose pushes rest parameter) '' region)
      rw [image_comp]
      apply (pushes center).map_image_isOpen hparameter hfirst (ih hrest)
      rintro _ ⟨point, hpoint, rfl⟩
      exact compose_preserves_interior pushes rest hparameter hrest (hinterior point hpoint)

end BoundaryPushFamily

end

end JSPPenrose
