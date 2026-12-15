module

public import JSPPenrose.EnclosureFrontier
public import Mathlib.Topology.Connected.LocallyPathConnected

/-!
The interior of a connected manifold with the three-dimensional half-space
model is connected by paths. This identifies the interior component which
contains the selected asymptotic end.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

theorem dense_isPreconnected_of_local_intersections {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {denseSet : Set X} (hdense : Dense denseSet)
    (hlocal : ∀ point : X, ∃ neighborhood : Set X, IsOpen neighborhood ∧
      point ∈ neighborhood ∧ IsPreconnected (denseSet ∩ neighborhood)) :
    IsPreconnected denseSet := by
  choose neighborhood hopen hpoint hconnected using hlocal
  have hcover : (⋃ point, neighborhood point) = univ := by
    apply eq_univ_of_forall
    intro point
    exact mem_iUnion_of_mem point (hpoint point)
  have hcoverConnected : IsPreconnected (⋃ point, neighborhood point) := by
    rw [hcover]
    exact isPreconnected_univ
  have hintersections : (⋃ point, denseSet ∩ neighborhood point) = denseSet := by
    rw [← inter_iUnion, hcover, inter_univ]
  rw [← hintersections]
  apply IsPreconnected.iUnion_of_reflTransGen hconnected
  intro first second
  apply Relation.TransGen.to_reflTransGen
  have htransfer : (fun left right => (neighborhood left ∩ neighborhood right).Nonempty) ≤
      fun left right => ((denseSet ∩ neighborhood left) ∩ (denseSet ∩ neighborhood right)).Nonempty := by
    intro left right hoverlap
    obtain ⟨point, ⟨hleft, hright⟩, hdensePoint⟩ :=
      hdense.inter_open_nonempty (neighborhood left ∩ neighborhood right)
        ((hopen left).inter (hopen right)) hoverlap
    exact ⟨point, ⟨hdensePoint, hleft⟩, ⟨hdensePoint, hright⟩⟩
  exact Relation.TransGen.mono htransfer first second
    (hcoverConnected.transGen_of_iUnion hopen first second ⟨first, hpoint first⟩ ⟨second, hpoint second⟩)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem chart_interior_iff (center point : M)
    (hsource : point ∈ (chartAt (EuclideanHalfSpace 3) center).source) :
    (𝓡∂ 3).IsInteriorPoint point ↔
      extChartAt (𝓡∂ 3) center point ∈ interior (range (𝓡∂ 3)) := by
  have hchart := (𝓡∂ 3).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas (EuclideanHalfSpace 3) center) hsource
  constructor
  · intro hinterior
    exact OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ (hchart.mp hinterior)
  · intro hinterior
    apply hchart.mpr
    exact (chartAt (EuclideanHalfSpace 3) center).mem_interior_extend_target
      ((chartAt (EuclideanHalfSpace 3) center).map_source hsource) hinterior

theorem manifoldInterior_dense : Dense ((𝓡∂ 3).interior M) := by
  apply dense_iff_inter_open.mpr
  intro neighborhood hopen hnonempty
  obtain ⟨point, hpoint⟩ := hnonempty
  let chart := extChartAt (𝓡∂ 3) point
  have htarget : chart point ∈ chart.target := chart.map_source (mem_extChartAt_source point)
  have hinverse : chart.symm (chart point) = point := chart.left_inv (mem_extChartAt_source point)
  have hpreimage : chart.symm ⁻¹' neighborhood ∈ 𝓝 (chart point) := by
    apply (continuousAt_extChartAt_symm (I := 𝓡∂ 3) point).preimage_mem_nhds
    rw [hinverse]
    exact hopen.mem_nhds hpoint
  obtain ⟨coordinate, hneighborhood, hinterior⟩ :=
    (mem_closure_iff_nhds.mp (extChartAt_target_subset_closure_interior htarget)) _ hpreimage
  have hcoordinateTarget : coordinate ∈ chart.target := interior_subset hinterior
  have hsource : chart.symm coordinate ∈ (chartAt (EuclideanHalfSpace 3) point).source := by
    simpa only [chart, extChartAt_source] using chart.map_target hcoordinateTarget
  refine ⟨chart.symm coordinate, hneighborhood, ?_⟩
  change (𝓡∂ 3).IsInteriorPoint (chart.symm coordinate)
  apply ((𝓡∂ 3).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas (EuclideanHalfSpace 3) point) hsource).mpr
  change chart (chart.symm coordinate) ∈ interior chart.target
  rwa [chart.right_inv hcoordinateTarget]

theorem exists_preconnected_interior_patch (point : M) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ point ∈ neighborhood ∧
      IsPreconnected ((𝓡∂ 3).interior M ∩ neighborhood) := by
  let chart := extChartAt (𝓡∂ 3) point
  let coordinate := chart point
  obtain ⟨radius, hradius, hball⟩ :=
    Metric.mem_nhdsWithin_iff.mp (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 3) point)
  let neighborhood := chart.source ∩ chart ⁻¹' Metric.ball coordinate radius
  let positivePatch := Metric.ball coordinate radius ∩ interior (range (𝓡∂ 3))
  have hpatchTarget : positivePatch ⊆ chart.target := by
    intro other hother
    exact hball ⟨hother.1, interior_subset hother.2⟩
  have hpatchConnected : IsPreconnected positivePatch :=
    ((convex_ball coordinate radius).inter (𝓡∂ 3).convex_range.interior).isPreconnected
  have himage : chart.symm '' positivePatch = (𝓡∂ 3).interior M ∩ neighborhood := by
    apply Subset.antisymm
    · rintro imagePoint ⟨other, hother, rfl⟩
      have htarget := hpatchTarget hother
      have hsource := chart.map_target htarget
      refine ⟨?_, hsource, ?_⟩
      · change (𝓡∂ 3).IsInteriorPoint (chart.symm other)
        apply (chart_interior_iff point (chart.symm other) (by
          simpa only [chart, extChartAt_source] using hsource)).mpr
        change chart (chart.symm other) ∈ interior (range (𝓡∂ 3))
        simpa only [chart.right_inv htarget] using hother.2
      · change chart (chart.symm other) ∈ Metric.ball coordinate radius
        simpa only [chart.right_inv htarget] using hother.1
    · intro imagePoint hpoint
      have hsource := hpoint.2.1
      refine ⟨chart imagePoint, ⟨hpoint.2.2, ?_⟩, chart.left_inv hsource⟩
      apply (chart_interior_iff point imagePoint (by
        simpa only [chart, extChartAt_source] using hsource)).mp
      exact hpoint.1
  refine ⟨neighborhood, isOpen_extChartAt_preimage' (I := 𝓡∂ 3) point Metric.isOpen_ball,
    ⟨mem_extChartAt_source point, Metric.mem_ball_self hradius⟩, ?_⟩
  rw [← himage]
  exact hpatchConnected.image chart.symm ((continuousOn_extChartAt_symm point).mono hpatchTarget)

theorem manifoldInterior_isPreconnected [PreconnectedSpace M] :
    IsPreconnected ((𝓡∂ 3).interior M) :=
  dense_isPreconnected_of_local_intersections manifoldInterior_dense exists_preconnected_interior_patch

theorem manifoldInterior_isConnected [ConnectedSpace M] :
    IsConnected ((𝓡∂ 3).interior M) :=
  ⟨manifoldInterior_dense.nonempty, manifoldInterior_isPreconnected⟩

theorem manifoldInterior_isPathConnected [ConnectedSpace M] :
    IsPathConnected ((𝓡∂ 3).interior M) := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  exact ((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).isConnected_iff_isPathConnected.mp
    manifoldInterior_isConnected

theorem AsymptoticEnd.joinedIn_interior_to_end [ConnectedSpace M] (endChart : AsymptoticEnd M)
    (point : M) (hpoint : (𝓡∂ 3).IsInteriorPoint point) (coordinate : SpatialPoint)
    (hcoordinate : coordinate ∈ endChart.chart.target) :
    JoinedIn ((𝓡∂ 3).interior M) point (endChart.chart.symm coordinate) :=
  manifoldInterior_isPathConnected.joinedIn point hpoint (endChart.chart.symm coordinate)
    (endChart.source_subset_interior (endChart.chart.map_target hcoordinate))

end

end JSPPenrose
