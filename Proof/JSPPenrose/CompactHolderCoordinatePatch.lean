module

public import JSPPenrose.RefinedCoordinateCover

/-! Compact coordinate patches for functions defined on a closed carrier. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Metric Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

structure CompactHolderCoordinatePatch (carrier : Set M) where
  region : Set SpatialPoint
  compact : IsCompact region
  convex : Convex ℝ region
  closure_interior : closure (interior region) = region
  uniqueDiff : UniqueDiffOn ℝ region
  coordinate : M → SpatialPoint
  parametrization : SpatialPoint → M
  neighborhood : Set M
  neighborhood_open : IsOpen neighborhood
  coordinate_mapsTo : MapsTo coordinate (neighborhood ∩ carrier) region
  parametrization_mapsTo : MapsTo parametrization region carrier
  coordinate_parametrization : ∀ point ∈ region,
    coordinate (parametrization point) = point
  parametrization_coordinate : ∀ point ∈ neighborhood ∩ carrier,
    parametrization (coordinate point) = point
  coordinate_smooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞ coordinate neighborhood
  parametrization_smooth : ContMDiffOn 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞ parametrization region

namespace CompactHolderCoordinatePatch

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem scalar_contDiffOn {carrier : Set M} (patch : CompactHolderCoordinatePatch carrier)
    (function : M → ℝ)
    (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function carrier) :
    ContDiffOn ℝ 1 (function ∘ patch.parametrization) patch.region :=
  (hfunction.comp (patch.parametrization_smooth.of_le (by simp))
    patch.parametrization_mapsTo).contDiffOn

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem parametrization_injective {carrier : Set M}
    (patch : CompactHolderCoordinatePatch carrier) :
    InjOn patch.parametrization patch.region := by
  intro first hfirst last hlast hequal
  have h := congrArg patch.coordinate hequal
  simpa only [patch.coordinate_parametrization first hfirst,
    patch.coordinate_parametrization last hlast] using h

end CompactHolderCoordinatePatch

theorem closure_interior_closedBall_inter_model
    {center : SpatialPoint} (hcenter : center ∈ range (𝓡∂ 3))
    {radius : ℝ} (hradius : 0 < radius) :
    closure (interior (closedBall center radius ∩ range (𝓡∂ 3))) =
      closedBall center radius ∩ range (𝓡∂ 3) := by
  have hconvex := (convex_closedBall center radius).inter (𝓡∂ 3).convex_range
  have hclosed : IsClosed (closedBall center radius ∩ range (𝓡∂ 3)) := isClosed_closedBall.inter (𝓡∂ 3).isClosed_range
  have hinterior : (interior (closedBall center radius ∩ range (𝓡∂ 3))).Nonempty := by
    obtain ⟨point, hball, hmodel⟩ := mem_closure_iff.mp
      ((𝓡∂ 3).range_subset_closure_interior hcenter)
      (ball center radius) isOpen_ball (mem_ball_self hradius)
    refine ⟨point, ?_⟩
    rw [interior_inter]
    exact ⟨mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (isOpen_ball.mem_nhds hball) ball_subset_closedBall), hmodel⟩
  exact (hconvex.closure_interior_eq_closure_of_nonempty_interior hinterior).trans hclosed.closure_eq

theorem exists_compact_holder_patch_of_interior {carrier : Set M}
    (point : M) (hpoint : point ∈ interior carrier) :
    ∃ patch : CompactHolderCoordinatePatch carrier, point ∈ patch.neighborhood := by
  obtain ⟨radius, hradius, htarget, hmaps⟩ :=
    exists_compact_coordinate_radius_subordinate point (interior carrier)
      (isOpen_interior.mem_nhds hpoint)
  let chart := extChartAt (𝓡∂ 3) point
  let region := closedBall (chart point) radius ∩ range (𝓡∂ 3)
  let neighborhood := interior (chart.source ∩ chart ⁻¹' ball (chart point) radius)
  have hneighborhood : point ∈ neighborhood := by
    apply mem_interior_iff_mem_nhds.mpr
    exact inter_mem (extChartAt_source_mem_nhds point)
      ((continuousAt_extChartAt point).preimage_mem_nhds (ball_mem_nhds _ hradius))
  have hmodel : chart point ∈ range (𝓡∂ 3) :=
    extChartAt_target_subset_range point (mem_extChartAt_target point)
  let patch : CompactHolderCoordinatePatch carrier := {
    region := region
    compact := (isCompact_closedBall _ _).inter_right (𝓡∂ 3).isClosed_range
    convex := (convex_closedBall _ _).inter (𝓡∂ 3).convex_range
    closure_interior := closure_interior_closedBall_inter_model hmodel hradius
    uniqueDiff := uniqueDiffOn_closedBall_inter_halfSpace hmodel hradius
    coordinate := chart
    parametrization := chart.symm
    neighborhood := neighborhood
    neighborhood_open := isOpen_interior
    coordinate_mapsTo := by
      intro other hother
      have hlocal := interior_subset hother.1
      exact ⟨ball_subset_closedBall hlocal.2,
        extChartAt_target_subset_range point (chart.map_source hlocal.1)⟩
    parametrization_mapsTo := fun other hother => interior_subset (hmaps hother)
    coordinate_parametrization := fun other hother => chart.right_inv (htarget hother)
    parametrization_coordinate := fun other hother => chart.left_inv (interior_subset hother.1).1
    coordinate_smooth := by
      apply (contMDiffOn_extChartAt (I := 𝓡∂ 3) (x := point) (n := ∞)).mono
      intro other hother
      have hsource : other ∈ (extChartAt (𝓡∂ 3) point).source := (interior_subset hother).1
      simpa only [extChartAt_source] using hsource
    parametrization_smooth := (contMDiffOn_extChartAt_symm (I := 𝓡∂ 3) (n := ∞) point).mono htarget }
  exact ⟨patch, hneighborhood⟩

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem exists_finite_compact_holder_cover {carrier : Set M} (hcompact : IsCompact carrier)
    (hlocal : ∀ point ∈ carrier,
      ∃ patch : CompactHolderCoordinatePatch carrier, point ∈ patch.neighborhood) :
    ∃ (indices : Finset carrier) (patch : indices → CompactHolderCoordinatePatch carrier),
      ∀ point ∈ carrier, ∃ index : indices, point ∈ (patch index).neighborhood ∧
        ∃ coordinate ∈ (patch index).region, (patch index).parametrization coordinate = point := by
  classical
  choose localPatch hlocalPatch using fun point : carrier => hlocal point point.property
  obtain ⟨indices, hcover⟩ := hcompact.elim_finite_subcover
    (fun point : carrier => (localPatch point).neighborhood)
    (fun point => (localPatch point).neighborhood_open)
    (fun point hpoint => mem_iUnion.mpr ⟨⟨point, hpoint⟩, hlocalPatch ⟨point, hpoint⟩⟩)
  refine ⟨indices, fun index => localPatch index.val, ?_⟩
  intro point hpoint
  obtain ⟨index, hindex, hmember⟩ := mem_iUnion₂.mp (hcover hpoint)
  exact ⟨⟨index, hindex⟩, hmember, (localPatch index).coordinate point,
    (localPatch index).coordinate_mapsTo ⟨hmember, hpoint⟩,
    (localPatch index).parametrization_coordinate point ⟨hmember, hpoint⟩⟩

end

end JSPPenrose
