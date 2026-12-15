module

public import JSPPenrose.ChartLocalization
public import JSPPenrose.BoundaryPushModel
public import JSPPenrose.InteriorConnectivity

/-!
Coordinate changes supported inside a boundary chart extend smoothly by the
identity. Their global maps are closed embeddings and preserve the manifold
interior under the corresponding half-space condition.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def extendedChart (center : M) : PartialHomeomorph M SpatialPoint where
  toPartialEquiv := extChartAt (𝓡∂ 3) center
  continuousOn_toFun := by
    simpa only [extChartAt_source] using
      (contMDiffOn_extChartAt (I := 𝓡∂ 3) (x := center) (n := ∞)).continuousOn
  continuousOn_invFun := (contMDiffOn_extChartAt_symm (I := 𝓡∂ 3) (n := ∞) center).continuousOn

def boundaryChartMap (center : M) (coordinateMap : SpatialPoint → SpatialPoint) : M → M :=
  ChartLocalization.localize (extendedChart center) coordinateMap

theorem boundaryChartMap_eq_self_off (center : M) (coordinateMap : SpatialPoint → SpatialPoint)
    {motionSet : Set M}
    (hfixed : ∀ point ∈ (extChartAt (𝓡∂ 3) center).source, point ∉ motionSet →
      coordinateMap ((extChartAt (𝓡∂ 3) center) point) = (extChartAt (𝓡∂ 3) center) point)
    {point : M} (hpoint : point ∉ motionSet) : boundaryChartMap center coordinateMap point = point :=
  ChartLocalization.localize_eq_self_off _ _ hfixed hpoint

theorem boundaryChartMap_contMDiff [T2Space M] (center : M)
    (coordinateMap : SpatialPoint → SpatialPoint) (hsmooth : ContDiff ℝ ∞ coordinateMap)
    (hmaps : MapsTo coordinateMap (extChartAt (𝓡∂ 3) center).target
      (extChartAt (𝓡∂ 3) center).target)
    {motionSet : Set M} (hcompact : IsCompact motionSet)
    (hsource : motionSet ⊆ (extChartAt (𝓡∂ 3) center).source)
    (hfixed : ∀ point ∈ (extChartAt (𝓡∂ 3) center).source, point ∉ motionSet →
      coordinateMap ((extChartAt (𝓡∂ 3) center) point) = (extChartAt (𝓡∂ 3) center) point) :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (boundaryChartMap center coordinateMap) := by
  let chart := extendedChart center
  have hchart : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞ chart chart.source := by
    change ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞ (extChartAt (𝓡∂ 3) center)
      (extChartAt (𝓡∂ 3) center).source
    simpa +instances only [extChartAt_source] using
      (contMDiffOn_extChartAt (I := 𝓡∂ 3) (x := center) (n := ∞))
  have hcomposition : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞
      (fun point => chart.symm (coordinateMap (chart point))) chart.source :=
    (contMDiffOn_extChartAt_symm (I := 𝓡∂ 3) (n := ∞) center).comp
      (hsmooth.contMDiff.comp_contMDiffOn hchart)
      (fun _ hpoint => hmaps (chart.map_source hpoint))
  have hlocal : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞
      (boundaryChartMap center coordinateMap) chart.source :=
    hcomposition.congr (fun point hpoint => ChartLocalization.localize_of_mem chart coordinateMap hpoint)
  have hopen : IsOpen chart.source := by
    simpa only [chart, extendedChart, extChartAt_source] using (chartAt (EuclideanHalfSpace 3) center).open_source
  intro point
  by_cases hpoint : point ∈ chart.source
  · exact (hlocal point hpoint).contMDiffAt (hopen.mem_nhds hpoint)
  · have houtside : point ∉ motionSet := fun hmember => hpoint (hsource hmember)
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [hcompact.isClosed.isOpen_compl.mem_nhds houtside] with other hother
    exact boundaryChartMap_eq_self_off center coordinateMap hfixed hother

theorem boundaryChartMap_isClosedEmbedding [T2Space M] (center : M)
    (coordinateMap : SpatialPoint → SpatialPoint) (hcontinuous : Continuous coordinateMap)
    (hinjective : Function.Injective coordinateMap)
    (hmaps : MapsTo coordinateMap (extChartAt (𝓡∂ 3) center).target
      (extChartAt (𝓡∂ 3) center).target)
    {motionSet : Set M} (hcompact : IsCompact motionSet)
    (hsource : motionSet ⊆ (extChartAt (𝓡∂ 3) center).source)
    (hfixed : ∀ point ∈ (extChartAt (𝓡∂ 3) center).source, point ∉ motionSet →
      coordinateMap ((extChartAt (𝓡∂ 3) center) point) = (extChartAt (𝓡∂ 3) center) point) :
    IsClosedEmbedding (boundaryChartMap center coordinateMap) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  apply ChartLocalization.localize_isClosedEmbedding _ coordinateMap
    (by
      change IsOpen (extChartAt (𝓡∂ 3) center).source
      rw [extChartAt_source]
      exact (chartAt (EuclideanHalfSpace 3) center).open_source)
    hcontinuous.continuousOn (fun _ _ _ _ hequal => hinjective hequal) hmaps hcompact hsource hfixed

theorem boundaryChartMap_isInterior_of_coordinates (center : M)
    (coordinateMap : SpatialPoint → SpatialPoint)
    (hmaps : MapsTo coordinateMap (extChartAt (𝓡∂ 3) center).target
      (extChartAt (𝓡∂ 3) center).target)
    {point : M} (hpoint : point ∈ (extChartAt (𝓡∂ 3) center).source)
    (hinterior : coordinateMap ((extChartAt (𝓡∂ 3) center) point) ∈ interior (range (𝓡∂ 3))) :
    (𝓡∂ 3).IsInteriorPoint (boundaryChartMap center coordinateMap point) := by
  let chart := extendedChart center
  have htarget := hmaps (chart.map_source hpoint)
  rw [boundaryChartMap, ChartLocalization.localize_of_mem chart coordinateMap hpoint]
  have hsource := chart.map_target htarget
  change chart.symm (coordinateMap (chart point)) ∈ (extChartAt (𝓡∂ 3) center).source at hsource
  rw [extChartAt_source] at hsource
  apply (chart_interior_iff center (chart.symm (coordinateMap (chart point))) hsource).mpr
  change chart (chart.symm (coordinateMap (chart point))) ∈ interior (range (𝓡∂ 3))
  rwa [chart.right_inv htarget]

theorem boundaryChartMap_preserves_interior (center : M)
    (coordinateMap : SpatialPoint → SpatialPoint)
    (hmaps : MapsTo coordinateMap (extChartAt (𝓡∂ 3) center).target
      (extChartAt (𝓡∂ 3) center).target)
    (hcoordinates : MapsTo coordinateMap
      ((extChartAt (𝓡∂ 3) center).target ∩ interior (range (𝓡∂ 3)))
      (interior (range (𝓡∂ 3))))
    {point : M} (hpoint : (𝓡∂ 3).IsInteriorPoint point) :
    (𝓡∂ 3).IsInteriorPoint (boundaryChartMap center coordinateMap point) := by
  by_cases hsource : point ∈ (extChartAt (𝓡∂ 3) center).source
  · apply boundaryChartMap_isInterior_of_coordinates center coordinateMap hmaps hsource
    apply hcoordinates
    exact ⟨(extChartAt (𝓡∂ 3) center).map_source hsource,
      (chart_interior_iff center point (by simpa only [extChartAt_source] using hsource)).mp hpoint⟩
  · have houtside : point ∉ (extendedChart center).source := hsource
    rw [boundaryChartMap, ChartLocalization.localize_of_not_mem (extendedChart center) coordinateMap houtside]
    exact hpoint

end

end JSPPenrose
