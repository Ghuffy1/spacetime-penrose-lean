module

public import JSPPenrose.BoundaryChartArea
public import JSPPenrose.ManifoldSurfaceIntegral
public import JSPPenrose.HalfSpaceBoundaryFlux

/-!
Physical boundary surface integration in the actual boundary chart.
The final formula uses the flat Fin 2 face coordinates of the local Green
identity and the tangential metric density proved by the area formula.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryPoint

noncomputable section

open Filter Function Manifold MeasureTheory Set WithLp
open scoped Topology ContDiff Manifold ENNReal NNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

local instance boundaryChartIntegralMeasurableSpace : MeasurableSpace M := borel M
local instance boundaryChartIntegralBorelSpace : BorelSpace M := ⟨rfl⟩

theorem boundaryParametrization_measurableEmbedding (center : BoundaryPoint M) :
    MeasurableEmbedding (fun point : (chart center).target =>
      boundaryParametrization center point.val) := by
  letI : LocallyCompactSpace (chart center).target := (chart center).open_target.locallyCompactSpace
  have hcontinuous : Continuous (fun point : (chart center).target =>
      boundaryParametrization center point.val) :=
    continuousOn_iff_continuous_restrict.mp (boundaryParametrization_smooth center).continuousOn
  obtain ⟨compactSets, hcompactSets, hcover⟩ := isSigmaCompact_range hcontinuous
  have hrange : MeasurableSet (range (fun point : (chart center).target =>
      boundaryParametrization center point.val)) := by
    rw [← hcover]
    exact MeasurableSet.iUnion (fun index => (hcompactSets index).isClosed.measurableSet)
  exact (boundaryParametrization_isEmbedding center).measurableEmbedding hrange

theorem chartInversePoint_image_target (center : BoundaryPoint M) :
    chartInversePoint center '' (chart center).target =
      (𝓡∂ 3).boundary M ∩ (extChartAt (𝓡∂ 3) center.val).source := by
  ext point
  constructor
  · rintro ⟨coordinate, hcoordinate, rfl⟩
    refine ⟨chartInversePoint_mem center hcoordinate, ?_⟩
    rw [← boundaryParametrization_eq_chartInversePoint center hcoordinate]
    exact boundaryParametrization_mem_source center hcoordinate
  · rintro ⟨hboundary, hsource⟩
    let boundaryPoint : BoundaryPoint M := ⟨point, hboundary⟩
    have hchartSource : boundaryPoint ∈ (chart center).source := by
      simpa only [chart_source, mem_preimage, extChartAt_source] using hsource
    have htarget := (chart center).map_source hchartSource
    refine ⟨(chart center) boundaryPoint, htarget, ?_⟩
    rw [← boundaryParametrization_eq_chartInversePoint center htarget]
    exact congrArg Subtype.val ((chart center).left_inv hchartSource)

theorem integrable_boundaryChart_iff (center : BoundaryPoint M) (data : SmoothInitialData M)
    (function : M → ℝ) :
    IntegrableOn function ((𝓡∂ 3).boundary M ∩ (extChartAt (𝓡∂ 3) center.val).source)
        data.surfaceAreaMeasure ↔
      IntegrableOn (fun coordinate =>
        Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data
          (BoundaryModel.inclusion coordinate))).det * function (chartInversePoint center coordinate))
        (chart center).target volume := by
  have htransport := data.integrable_parametricSurfaceMeasure_iff (boundaryParametrization center)
    (chart center).target (chart center).open_target
    ((boundaryParametrization_smooth center).of_le (by simp))
    (fun _ hpoint => boundaryParametrization_differential_injective center hpoint)
    (boundaryParametrization_measurableEmbedding center) function
  have himage := image_congr (fun coordinate hcoordinate =>
    boundaryParametrization_eq_chartInversePoint center hcoordinate)
  rw [himage, chartInversePoint_image_target center] at htransport
  exact htransport.trans (integrableOn_congr_fun (fun coordinate hcoordinate => by
    rw [boundaryParametrization_areaDensity center data hcoordinate,
      boundaryParametrization_eq_chartInversePoint center hcoordinate])
    (chart center).open_target.measurableSet)

theorem integral_boundaryChart (center : BoundaryPoint M) (data : SmoothInitialData M)
    (function : M → ℝ) :
    (∫ point in (𝓡∂ 3).boundary M ∩ (extChartAt (𝓡∂ 3) center.val).source,
      function point ∂data.surfaceAreaMeasure) =
      ∫ coordinate in (chart center).target,
        Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data
          (BoundaryModel.inclusion coordinate))).det * function (chartInversePoint center coordinate) := by
  have htransport := data.integral_parametricSurfaceMeasure (boundaryParametrization center)
    (chart center).target (chart center).open_target
    ((boundaryParametrization_smooth center).of_le (by simp))
    (fun _ hpoint => boundaryParametrization_differential_injective center hpoint)
    (boundaryParametrization_measurableEmbedding center) function
  have himage := image_congr (fun coordinate hcoordinate =>
    boundaryParametrization_eq_chartInversePoint center hcoordinate)
  rw [himage, chartInversePoint_image_target center] at htransport
  refine htransport.trans (setIntegral_congr_fun (chart center).open_target.measurableSet ?_)
  intro coordinate hcoordinate
  dsimp only
  rw [boundaryParametrization_areaDensity center data hcoordinate,
    boundaryParametrization_eq_chartInversePoint center hcoordinate]

theorem spatialBoundaryPoint_eq_inclusion (coordinate : Fin 2 → ℝ) :
    HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate =
      BoundaryModel.inclusion (toLp 2 coordinate) := by
  ext index
  change (Fin.insertNth (α := fun _ : SpatialIndex => ℝ) 0 0 coordinate) index = _
  rw [Fin.insertNth_zero']
  exact Fin.cases rfl (fun _ => rfl) index

theorem boundaryChart_test_integrand (center : BoundaryPoint M) (data : SmoothInitialData M)
    (function : M → ℝ) (test : SpatialPoint → ℝ) {coordinate : SurfacePoint}
    (hcoordinate : coordinate ∈ (chart center).target) :
    Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data
      (BoundaryModel.inclusion coordinate))).det *
      (test ((extChartAt (𝓡∂ 3) center.val) (chartInversePoint center coordinate)) *
        function (chartInversePoint center coordinate)) =
    test (BoundaryModel.inclusion coordinate) *
      (Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data
        (BoundaryModel.inclusion coordinate))).det *
          function ((extChartAt (𝓡∂ 3) center.val).symm (BoundaryModel.inclusion coordinate))) := by
  have hsource := boundaryParametrization_mem_source center hcoordinate
  have hround := boundaryParametrization_coordinate center hcoordinate
  have hinverse : (extChartAt (𝓡∂ 3) center.val).symm (BoundaryModel.inclusion coordinate) =
      boundaryParametrization center coordinate := by
    rw [← hround]
    exact (extChartAt (𝓡∂ 3) center.val).left_inv hsource
  rw [← boundaryParametrization_eq_chartInversePoint center hcoordinate, hround, hinverse]
  ring

theorem integrable_boundaryChart_test_iff (center : BoundaryPoint M) (data : SmoothInitialData M)
    (function : M → ℝ) (test : SpatialPoint → ℝ)
    (htarget : ∀ coordinate, test (BoundaryModel.inclusion coordinate) ≠ 0 →
      coordinate ∈ (chart center).target) :
    IntegrableOn (fun point => test ((extChartAt (𝓡∂ 3) center.val) point) * function point)
      ((𝓡∂ 3).boundary M ∩ (extChartAt (𝓡∂ 3) center.val).source) data.surfaceAreaMeasure ↔
    Integrable (fun coordinate : Fin 2 → ℝ =>
      test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
        (Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data
          (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))).det *
            function ((extChartAt (𝓡∂ 3) center.val).symm
              (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate)))) volume := by
  let integrand : SurfacePoint → ℝ := fun coordinate =>
    test (BoundaryModel.inclusion coordinate) *
      (Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data
        (BoundaryModel.inclusion coordinate))).det *
          function ((extChartAt (𝓡∂ 3) center.val).symm (BoundaryModel.inclusion coordinate)))
  have hchart := integrable_boundaryChart_iff center data
    (fun point => test ((extChartAt (𝓡∂ 3) center.val) point) * function point)
  have hcoordinate := integrableOn_congr_fun (μ := (volume : Measure SurfacePoint))
    (fun coordinate hcoordinate => boundaryChart_test_integrand center data function test hcoordinate)
    (chart center).open_target.measurableSet
  have hsupport : support integrand ⊆ (chart center).target := by
    intro coordinate hcoordinate
    apply htarget coordinate
    intro hzero
    exact (mem_support.mp hcoordinate) (by simp only [integrand, hzero, zero_mul])
  have hfull := integrableOn_iff_integrable_of_support_subset (μ := volume) hsupport
  have hflat := (PiLp.volume_preserving_toLp (Fin 2)).integrable_comp_emb
    (g := integrand) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
  have hface : Integrable integrand volume ↔
      Integrable (fun coordinate : Fin 2 → ℝ =>
        test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
          (Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data
            (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))).det *
              function ((extChartAt (𝓡∂ 3) center.val).symm
                (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate)))) volume := by
    simpa only [Function.comp_def, integrand, spatialBoundaryPoint_eq_inclusion] using hflat.symm
  exact hchart.trans (hcoordinate.trans (hfull.trans hface))

theorem integral_boundaryChart_test (center : BoundaryPoint M) (data : SmoothInitialData M)
    (function : M → ℝ) (test : SpatialPoint → ℝ)
    (htarget : ∀ coordinate, test (BoundaryModel.inclusion coordinate) ≠ 0 →
      coordinate ∈ (chart center).target) :
    (∫ point in (𝓡∂ 3).boundary M ∩ (extChartAt (𝓡∂ 3) center.val).source,
      test ((extChartAt (𝓡∂ 3) center.val) point) * function point ∂data.surfaceAreaMeasure) =
      ∫ coordinate : Fin 2 → ℝ,
        test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
          (Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data
            (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))).det *
              function ((extChartAt (𝓡∂ 3) center.val).symm
                (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))) := by
  let integrand : SurfacePoint → ℝ := fun coordinate =>
    test (BoundaryModel.inclusion coordinate) *
      (Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data
        (BoundaryModel.inclusion coordinate))).det *
          function ((extChartAt (𝓡∂ 3) center.val).symm (BoundaryModel.inclusion coordinate)))
  have hchart := integral_boundaryChart center data
    (fun point => test ((extChartAt (𝓡∂ 3) center.val) point) * function point)
  have hcoordinateIntegral :
      (∫ coordinate in (chart center).target,
        Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data
          (BoundaryModel.inclusion coordinate))).det *
          (test ((extChartAt (𝓡∂ 3) center.val) (chartInversePoint center coordinate)) *
            function (chartInversePoint center coordinate))) =
        ∫ coordinate in (chart center).target, integrand coordinate := by
    apply setIntegral_congr_fun (chart center).open_target.measurableSet
    intro coordinate hcoordinate
    exact boundaryChart_test_integrand center data function test hcoordinate
  have hfull : (∫ coordinate in (chart center).target, integrand coordinate) =
      ∫ coordinate, integrand coordinate :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun coordinate hcoordinate => by
      have hzero : test (BoundaryModel.inclusion coordinate) = 0 := by
        by_contra hne
        exact hcoordinate (htarget coordinate hne)
      simp only [integrand, hzero, zero_mul])
  have hflat := (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding integrand
  refine hchart.trans (hcoordinateIntegral.trans (hfull.trans ?_))
  rw [← hflat]
  apply integral_congr_ae
  exact Eventually.of_forall fun coordinate => by
    simp only [integrand, spatialBoundaryPoint_eq_inclusion]

end

end JSPPenrose.BoundaryPoint
