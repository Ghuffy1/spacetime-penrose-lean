module

public import JSPPenrose.BoundaryDrift
public import JSPPenrose.LocalCoordinateIntegral
public import JSPPenrose.ChartVolumeComparison

/-!
Bulk volume transport in an original physical boundary chart. The open
interior restriction supplies the determinant formula, and the genuine
manifold boundary and coordinate normal face have zero bulk volume.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryPoint

noncomputable section

open Filter Function Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

theorem extendedChart_target_measurable (center : BoundaryPoint M) :
    MeasurableSet (extChartAt (𝓡∂ 3) center.val).target := by
  rw [extChartAt_target]
  exact ((chartAt (EuclideanHalfSpace 3) center.val).open_target.preimage
    (𝓡∂ 3).continuous_symm).measurableSet.inter (𝓡∂ 3).isClosed_range.measurableSet

theorem interior_source_ae_eq_source (center : BoundaryPoint M)
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M) :
    (interiorSmoothCoordinateChart center.val).chart.source =ᵐ[data.volume]
      (extChartAt (𝓡∂ 3) center.val).source := by
  have hboundary : ∀ᵐ point ∂data.volume, point ∉ (𝓡∂ 3).boundary M :=
    measure_eq_zero_iff_ae_notMem.mp (data.volume_boundary endChart)
  filter_upwards [hboundary] with point hpoint
  change point ∈ (interiorEuclideanChart center.val).source ↔
    point ∈ (extChartAt (𝓡∂ 3) center.val).source
  rw [interiorEuclideanChart_source]
  constructor
  · exact fun h => h.1
  · intro hsource
    have hinterior : (𝓡∂ 3).IsInteriorPoint point := by
      by_contra hnot
      exact hpoint (((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint point).mpr hnot)
    refine ⟨hsource, ?_⟩
    exact ((𝓡∂ 3).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas (EuclideanHalfSpace 3) center.val)
      (by simpa only [extChartAt_source] using hsource)).mp hinterior

theorem target_ae_eq_interior_target (center : BoundaryPoint M) :
    (extChartAt (𝓡∂ 3) center.val).target =ᵐ[volume]
      (interiorSmoothCoordinateChart center.val).chart.target := by
  have hnonzero : ∀ᵐ point : SpatialPoint ∂volume, point (0 : SpatialIndex) ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using SmoothInitialData.coordinateBoundary_volume_zero
  filter_upwards [hnonzero] with point hpoint
  constructor
  · intro htarget
    have hnonnegative : 0 ≤ point (0 : SpatialIndex) := by
      have hmodel := extChartAt_target_subset_range center.val htarget
      simpa only [range_modelWithCornersEuclideanHalfSpace, Set.mem_setOf_eq] using hmodel
    apply mem_interior_target center htarget
    have hpositive := lt_of_le_of_ne hnonnegative (Ne.symm hpoint)
    simpa only [interior_range_modelWithCornersEuclideanHalfSpace, Set.mem_setOf_eq] using hpositive
  · intro htarget
    apply interior_subset
    simpa only [interiorSmoothCoordinateChart, interiorEuclideanChart_target] using htarget

theorem map_volume_restrict_chart (center : BoundaryPoint M)
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M) :
    Measure.map (extChartAt (𝓡∂ 3) center.val)
      (data.volume.restrict (extChartAt (𝓡∂ 3) center.val).source) =
    ((volume : Measure SpatialPoint).withDensity (fun point => ENNReal.ofReal
      (Real.sqrt (metricInBoundaryCoordinates center data point).det))).restrict
        (extChartAt (𝓡∂ 3) center.val).target := by
  let coordinateChart := interiorSmoothCoordinateChart center.val
  rw [← Measure.restrict_congr_set (interior_source_ae_eq_source center data endChart)]
  change coordinateChart.coordinateVolume data = _
  rw [coordinateChart.coordinateVolume_eq data
    (fun point hpoint => interiorEuclideanChart_source_subset_interior center.val hpoint)]
  rw [restrict_withDensity coordinateChart.chart.open_target.measurableSet]
  calc
    _ = ((volume : Measure SpatialPoint).restrict coordinateChart.chart.target).withDensity
        (fun point => ENNReal.ofReal
          (Real.sqrt (metricInBoundaryCoordinates center data point).det)) := by
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem coordinateChart.chart.open_target.measurableSet]
        with point hpoint
      change ENNReal.ofReal (Real.sqrt (coordinateChart.metricInCoordinates data point).det) = _
      rw [metricInBoundaryCoordinates_eq_interior center data hpoint]
    _ = ((volume : Measure SpatialPoint).restrict
        (extChartAt (𝓡∂ 3) center.val).target).withDensity
        (fun point => ENNReal.ofReal
          (Real.sqrt (metricInBoundaryCoordinates center data point).det)) := by
      rw [Measure.restrict_congr_set (target_ae_eq_interior_target center).symm]
    _ = _ := (restrict_withDensity (extendedChart_target_measurable center) _).symm

theorem integrable_boundaryChart_volume_iff (center : BoundaryPoint M)
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (function : M → ℝ)
    (hfunction : ContinuousOn function (extChartAt (𝓡∂ 3) center.val).source) :
    IntegrableOn function (extChartAt (𝓡∂ 3) center.val).source data.volume ↔
      IntegrableOn (fun point => Real.sqrt (metricInBoundaryCoordinates center data point).det *
        function ((extChartAt (𝓡∂ 3) center.val).symm point))
        (extChartAt (𝓡∂ 3) center.val).target volume := by
  let coordinateChart := extChartAt (𝓡∂ 3) center.val
  have hsource := (isOpen_extChartAt_source (I := 𝓡∂ 3) center.val).measurableSet
  have htarget := extendedChart_target_measurable center
  have hcoordinate : AEMeasurable coordinateChart (data.volume.restrict coordinateChart.source) :=
    (continuousOn_extChartAt center.val).aemeasurable hsource
  have hpullback : ContinuousOn (function ∘ coordinateChart.symm) coordinateChart.target :=
    hfunction.comp (continuousOn_extChartAt_symm center.val)
      (fun _ hpoint => coordinateChart.map_target hpoint)
  have hmeasurable : AEStronglyMeasurable (function ∘ coordinateChart.symm)
      (Measure.map coordinateChart (data.volume.restrict coordinateChart.source)) := by
    rw [map_volume_restrict_chart center data endChart]
    exact hpullback.aestronglyMeasurable htarget
  have hround : function =ᵐ[data.volume.restrict coordinateChart.source]
      (function ∘ coordinateChart.symm) ∘ coordinateChart := by
    filter_upwards [ae_restrict_mem hsource] with point hpoint
    simp only [Function.comp_apply, coordinateChart.left_inv hpoint]
  have hmap := (integrable_congr hround).trans
    (integrable_map_measure hmeasurable hcoordinate).symm
  change Integrable function (data.volume.restrict coordinateChart.source) ↔
    Integrable (fun point => Real.sqrt (metricInBoundaryCoordinates center data point).det *
      function (coordinateChart.symm point))
        ((volume : Measure SpatialPoint).restrict coordinateChart.target)
  rw [hmap, map_volume_restrict_chart center data endChart,
    restrict_withDensity htarget]
  have hdensity : ContinuousOn (fun point =>
      Real.sqrt (metricInBoundaryCoordinates center data point).det) coordinateChart.target :=
    Real.continuous_sqrt.comp_continuousOn
      ((continuous_id.matrix_det : Continuous fun matrix : CovariantTensor => matrix.det).comp_continuousOn
        (metricInBoundaryCoordinates_continuousOn center data))
  have h := integrable_withDensity_iff_integrable_smul₀'
    (μ := (volume : Measure SpatialPoint).restrict coordinateChart.target)
    (g := function ∘ coordinateChart.symm) (hdensity.aemeasurable htarget).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
  simpa only [Function.comp_apply, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul] using h

theorem integral_boundaryChart_volume (center : BoundaryPoint M)
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (function : M → ℝ)
    (hfunction : ContinuousOn function (extChartAt (𝓡∂ 3) center.val).source) :
    (∫ point in (extChartAt (𝓡∂ 3) center.val).source, function point ∂data.volume) =
      ∫ point in (extChartAt (𝓡∂ 3) center.val).target,
        Real.sqrt (metricInBoundaryCoordinates center data point).det *
          function ((extChartAt (𝓡∂ 3) center.val).symm point) := by
  let coordinateChart := extChartAt (𝓡∂ 3) center.val
  have hsource := (isOpen_extChartAt_source (I := 𝓡∂ 3) center.val).measurableSet
  have htarget := extendedChart_target_measurable center
  have hcoordinate : AEMeasurable coordinateChart (data.volume.restrict coordinateChart.source) :=
    (continuousOn_extChartAt center.val).aemeasurable hsource
  have hpullback : ContinuousOn (function ∘ coordinateChart.symm) coordinateChart.target :=
    hfunction.comp (continuousOn_extChartAt_symm center.val)
      (fun _ hpoint => coordinateChart.map_target hpoint)
  have hmeasurable : AEStronglyMeasurable (function ∘ coordinateChart.symm)
      (Measure.map coordinateChart (data.volume.restrict coordinateChart.source)) := by
    rw [map_volume_restrict_chart center data endChart]
    exact hpullback.aestronglyMeasurable htarget
  calc
    _ = ∫ point in coordinateChart.source,
        (function ∘ coordinateChart.symm) (coordinateChart point) ∂data.volume := by
      apply setIntegral_congr_fun hsource
      intro point hpoint
      simp only [Function.comp_apply, coordinateChart.left_inv hpoint]
    _ = ∫ point, (function ∘ coordinateChart.symm) point
        ∂Measure.map coordinateChart (data.volume.restrict coordinateChart.source) :=
      (integral_map hcoordinate hmeasurable).symm
    _ = _ := by
      rw [map_volume_restrict_chart center data endChart]
      have hdensity : ContinuousOn (fun point =>
          Real.sqrt (metricInBoundaryCoordinates center data point).det) coordinateChart.target :=
        Real.continuous_sqrt.comp_continuousOn
          ((continuous_id.matrix_det : Continuous fun matrix : CovariantTensor => matrix.det).comp_continuousOn
            (metricInBoundaryCoordinates_continuousOn center data))
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
        (hdensity.aemeasurable htarget).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
        (function ∘ coordinateChart.symm) htarget]
      apply integral_congr_ae
      exact Eventually.of_forall fun point => by
        simp only [Function.comp_apply, coordinateChart, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul]

end

end JSPPenrose.BoundaryPoint
