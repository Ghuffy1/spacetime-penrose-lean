import JSPPenrose.CommonCollarSeamMetric
import JSPPenrose.SurfaceSeamCoefficients

/-!
The original trace-reversed momentum row in the actual compact collar.
It is obtained by pulling back both tensor slots through the same normal
collar differential and using the coordinate trace.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NormalCollarData

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] {left right : ℝ} [Fact (left < right)]

omit [T2Space M] in
theorem compact_original_momentum_row
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (normal : surface.UnitNormalField data)
    (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (hcontained : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source)
    (hzero : ∀ point, collar (0, point) = surface.map point)
    (hvelocity : ∀ point, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun parameter => collar (parameter, point)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normal.value point)))
    (hleft : left < 0) (hright : 0 < right) (center : S) (coordinate : SurfacePoint)
    (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) (index : SpatialIndex) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
      ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    let original := compactInitialData data collar hforward hbackward hcontained
    let chart := ProductCollar.interiorChart (left := left) (right := right) center
    let point := (chartAt SurfacePoint center).symm coordinate
    chart.tensorComponents original.traceReversedData.secondFundamentalForm
      (CollarCoordinates.leafInclusion 0 coordinate) 0 index =
      Fin.cases (-surface.tangentialTrace data point (normal.value point))
        (fun index => data.secondFundamentalForm (surface.map point) (normal.value point)
          (surface.differential point (EmbeddedSurface.surfaceCoordinateVector center index point))) index := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
    ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  let compactChart := ProductCollar.interiorChart (left := left) (right := right) center
  let ambientChart := NormalCollarChart.chart collar hforward hbackward center
  let point : S × Icc left right := ((chartAt SurfacePoint center).symm coordinate, ⟨0, hleft.le, hright.le⟩)
  let location := CollarCoordinates.leafInclusion 0 coordinate
  have hcompactTarget : location ∈ compactChart.chart.target := by
    rw [ProductCollar.interiorChart_target]
    rw [mem_ofPred]
    dsimp only [location]
    rw [CollarCoordinates.leafInclusion_zero]
    simpa only [CollarCoordinates.leafInclusion, zero_smul, add_zero,
      BoundaryModel.projection_inclusion] using And.intro hcoordinate (And.intro hleft hright)
  have hpoint : compactChart.chart.symm location = point := by
    have hvalue := ProductCollar.inclusion_inverseChart_value (S := S)
      (coordinate := location) center
      (by simpa only [location, CollarCoordinates.leafInclusion_zero] using hleft)
      (by simpa only [location, CollarCoordinates.leafInclusion_zero] using hright)
    apply Prod.ext
    · have e := congrArg Prod.fst hvalue
      change _ = (chartAt SurfacePoint center).symm
        (BoundaryModel.projection (CollarCoordinates.leafInclusion 0 coordinate)) at e
      simpa only [point, CollarCoordinates.leafInclusion, zero_smul, add_zero,
        BoundaryModel.projection_inclusion] using! e
    · apply Subtype.ext
      have e := congrArg Prod.snd hvalue
      change _ = (CollarCoordinates.leafInclusion 0 coordinate) 0 at e
      rw [CollarCoordinates.leafInclusion_zero] at e
      exact e
  have hagreement : (compactMap collar ∘ compactChart.chart.symm) =ᶠ[𝓝 location]
      ambientChart.chart.symm := by
    filter_upwards [compactChart.chart.open_target.mem_nhds hcompactTarget] with other hother
    rw [ProductCollar.interiorChart_target] at hother
    exact compactMap_inverse_chart collar hforward hbackward center other hother.2.1 hother.2.2
  have hambientTarget : location ∈ ambientChart.chart.target := by
    have h := NormalCollarChart.chart_at_zero collar hforward hbackward center point.1
      ((chartAt SurfacePoint center).map_target hcoordinate) (hcontained point)
    rw [(chartAt SurfacePoint center).right_inv hcoordinate] at h
    have e : ambientChart.chart (collar (0,point.1)) = location := h.2
    rw [← e]
    exact ambientChart.chart.map_source h.1
  have hmomentum := compactChart.pullback_coordinate_momentum ambientChart data (compactMap collar)
    (compactMap_smooth collar hforward hcontained)
    (compactMap_differential_injective collar hforward hbackward hcontained)
    ProductCollar.compactHalfSpace_boundary_compact location hcompactTarget hambientTarget hagreement
  have hvector (entry : SpatialIndex) :
      ambientChart.inverseDifferential location (spatialDirection entry) =
        Fin.cases (normal.value point.1)
          (fun index => surface.differential point.1
            (EmbeddedSurface.surfaceCoordinateVector center index point.1)) entry := by
    have hderivative := compactChart.pullback_inverseDifferential ambientChart (compactMap collar)
      (compactMap_smooth collar hforward hcontained) location hcompactTarget hagreement
    have happly := congrArg (fun linear => linear (spatialDirection entry)) hderivative
    have hframe := compactMap_coordinateVector collar hforward hbackward hcontained center point
      ((chartAt SurfacePoint center).map_target hcoordinate) hleft hright entry
    have hcoordinateVector : compactChart.coordinateVector entry point =
        compactChart.inverseDifferential location (spatialDirection entry) := by
      rw [← hpoint]
      exact compactChart.coordinateVector_in_chart entry hcompactTarget
    rw [hcoordinateVector] at hframe
    have hformula := differential_zero normal collar hforward hzero hvelocity point.1 (hcontained point)
    erw [hformula] at hframe
    rw [hpoint] at happly
    erw [← happly, hframe]
    refine Fin.cases ?_ (fun entry => ?_) entry
    · simp [ProductCollar.coordinateFrame, ProductCollar.timeField]
    · simp [ProductCollar.coordinateFrame, ProductCollar.leafLift]
      rfl
  dsimp only
  erw [hmomentum]
  change data.traceReversedData.secondFundamentalForm (ambientChart.chart.symm location)
    (ambientChart.inverseDifferential location (spatialDirection 0))
    (ambientChart.inverseDifferential location (spatialDirection index)) = _
  have hvalue : ambientChart.chart.symm location = surface.map point.1 := by
    rw [← hagreement.self_of_nhds, Function.comp_apply, hpoint]
    change collar (0, point.1) = _
    exact hzero point.1
  erw [hvalue, hvector 0, hvector index]
  refine Fin.cases ?_ (fun entry => ?_) index
  · exact normal.traceReversed_normal_normal point.1
  · exact normal.traceReversed_normal_tangent point.1 _

end

end JSPPenrose.NormalCollarData
