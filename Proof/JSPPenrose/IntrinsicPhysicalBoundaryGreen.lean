module

public import JSPPenrose.BoundaryZeroExtension
public import JSPPenrose.PhysicalBoundaryGreen
public import JSPPenrose.HalfSpaceWithinTestFlux
public import JSPPenrose.InteriorGreen

/-!
The original physical boundary satisfies the intrinsic scalar Green
identity for every smooth compact test supported in one boundary chart.
Both bulk volume and boundary area use the original initial-data metric.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryPoint

noncomputable section

open Bundle Filter Function Manifold Matrix MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold ENNReal

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

theorem integral_scalar_laplacian_within_test_with_face
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (function : M → ℝ) (test : SpatialPoint → ℝ)
    (htest : ContDiffOn ℝ 1 test (range (𝓡∂ 3))) (hsupport : HasCompactSupport test)
    (htarget : tsupport test ⊆ (extChartAt (𝓡∂ 3) center.val).target)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function) :
    Integrable (fun coordinate : Fin 2 → ℝ =>
      test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
        (Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data
          (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))).det *
          data.originalBoundaryOutwardFluxDensity function
            ((extChartAt (𝓡∂ 3) center.val).symm
              (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate)))) volume ∧
    IntegrableOn (fun point =>
      (∑ index, partialDerivative index test point * scalarFlux center data function point index) +
        test point * (Real.sqrt (metricInBoundaryCoordinates center data point).det *
          data.laplacian function ((extChartAt (𝓡∂ 3) center.val).symm point)))
      {point : SpatialPoint | 0 < point 0} volume ∧
    (∫ point in {point : SpatialPoint | 0 < point 0},
      (∑ index, partialDerivative index test point * scalarFlux center data function point index) +
        test point * (Real.sqrt (metricInBoundaryCoordinates center data point).det *
          data.laplacian function ((extChartAt (𝓡∂ 3) center.val).symm point))) =
      ∫ coordinate : Fin 2 → ℝ,
        test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
          (Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data
            (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))).det *
            data.originalBoundaryOutwardFluxDensity function
              ((extChartAt (𝓡∂ 3) center.val).symm
                (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))) := by
  let source : SpatialPoint → ℝ := fun point =>
    -(Real.sqrt (metricInBoundaryCoordinates center data point).det *
      data.laplacian function ((extChartAt (𝓡∂ 3) center.val).symm point))
  have htestClosed : ContDiffOn ℝ 1 test {point : SpatialPoint | 0 ≤ point 0} := by
    simpa only [range_modelWithCornersEuclideanHalfSpace] using htest
  obtain ⟨hface, hbulk, hidentity⟩ :=
    HalfSpaceClassicalWeakForm.spatial_within_test_defect_eq_boundary_flux 0
      (scalarFlux center data function) source test htestClosed hsupport
      (fun point hpoint _ => by
        simpa only [range_modelWithCornersEuclideanHalfSpace] using
          scalarFlux_contDiffWithinAt_one center data function (htarget hpoint) (hfunction _))
      (fun point hpoint hpositive => by
        rw [spatialDivergence_scalarFlux center data function
          (htarget hpoint) hpositive (hfunction _)]
        simp only [source, neg_neg])
  have hfaceEq (coordinate : Fin 2 → ℝ) :
      test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
        (Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data
          (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))).det *
          data.originalBoundaryOutwardFluxDensity function
            ((extChartAt (𝓡∂ 3) center.val).symm
              (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))) =
        -(test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
          scalarFlux center data function (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) 0) := by
    by_cases hpoint : HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate ∈ tsupport test
    · have hzero := HalfSpaceClassicalWeakForm.spatialBoundaryPoint_normal 0 coordinate
      have hnormal := scalarFlux_outward_face center data function (htarget hpoint) hzero
        ((hfunction _).mdifferentiableAt (by simp))
      rw [← hnormal]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hpoint, zero_mul, zero_mul, neg_zero]
  have hfaceIntegrable := hface.neg.congr
    (Filter.Eventually.of_forall fun coordinate => (hfaceEq coordinate).symm)
  have hfaceIntegral :
      (∫ coordinate : Fin 2 → ℝ,
        test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
          (Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data
            (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))).det *
            data.originalBoundaryOutwardFluxDensity function
              ((extChartAt (𝓡∂ 3) center.val).symm
                (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate)))) =
      -(∫ coordinate : Fin 2 → ℝ,
        test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
          scalarFlux center data function (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) 0) := by
    simpa only [integral_neg] using integral_congr_ae (Filter.Eventually.of_forall hfaceEq)
  refine ⟨hfaceIntegrable, ?_, ?_⟩
  · simpa only [source, mul_neg, sub_neg_eq_add] using hbulk
  · rw [hfaceIntegral]
    simpa only [source, mul_neg, sub_neg_eq_add] using hidentity

theorem integral_scalarGreenIntegrand_boundary
    (center : BoundaryPoint M) (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (function test : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (htest : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ test)
    (hsupport : HasCompactSupport test)
    (hsource : tsupport test ⊆ (extChartAt (𝓡∂ 3) center.val).source) :
    Integrable (data.scalarGreenIntegrand function test) data.volume ∧
      IntegrableOn (fun point => test point * data.originalBoundaryOutwardFluxDensity function point)
        ((𝓡∂ 3).boundary M) data.surfaceAreaMeasure ∧
      (∫ point, data.scalarGreenIntegrand function test point ∂data.volume) =
        ∫ point in (𝓡∂ 3).boundary M,
          test point * data.originalBoundaryOutwardFluxDensity function point ∂data.surfaceAreaMeasure := by
  let coordinate := boundaryZeroExtension center test
  let coordinateChart := interiorSmoothCoordinateChart center.val
  let bulk : SpatialPoint → ℝ := fun point =>
    (∑ index, partialDerivative index coordinate point * scalarFlux center data function point index) +
      coordinate point * (Real.sqrt (metricInBoundaryCoordinates center data point).det *
        data.laplacian function ((extChartAt (𝓡∂ 3) center.val).symm point))
  have hcoordinate : ContDiffOn ℝ ∞ coordinate (range (𝓡∂ 3)) :=
    boundaryZeroExtension_contDiffOn center test htest hsupport hsource
  have hcoordinateSupport : HasCompactSupport coordinate :=
    boundaryZeroExtension_hasCompactSupport center test hsupport hsource
  have hcoordinateTarget : tsupport coordinate ⊆ (extChartAt (𝓡∂ 3) center.val).target :=
    boundaryZeroExtension_tsupport_target center test hsupport hsource
  obtain ⟨hface, _hbulk, hidentity⟩ := integral_scalar_laplacian_within_test_with_face
    center data function coordinate (hcoordinate.of_le (by simp)) hcoordinateSupport
    hcoordinateTarget (hfunction.of_le (by simp))
  have hsourceZero (point : M) (hpoint : point ∉ (extChartAt (𝓡∂ 3) center.val).source) :
      data.scalarGreenIntegrand function test point = 0 :=
    data.scalarGreenIntegrand_eq_zero_of_notMem_tsupport function test
      (fun h => hpoint (hsource h))
  have hintegrable : Integrable (data.scalarGreenIntegrand function test) data.volume :=
    (data.continuous_integrableOn_compact (data.scalarGreenIntegrand_continuous hfunction htest)
      hsupport).integrable_of_forall_notMem_eq_zero
        (fun point hpoint => data.scalarGreenIntegrand_eq_zero_of_notMem_tsupport function test hpoint)
  have hbulkPoint (point : SpatialPoint) (hpoint : point ∈ coordinateChart.chart.target) :
      Real.sqrt (metricInBoundaryCoordinates center data point).det *
        data.scalarGreenIntegrand function test ((extChartAt (𝓡∂ 3) center.val).symm point) = bulk point := by
    have htarget : point ∈ (extChartAt (𝓡∂ 3) center.val).target := by
      apply interior_subset
      simpa only [coordinateChart, interiorSmoothCoordinateChart, interiorEuclideanChart_target] using hpoint
    have hmodelNeighborhood : range (𝓡∂ 3) ∈ 𝓝 point := by
      apply mem_of_superset (coordinateChart.chart.open_target.mem_nhds hpoint)
      intro other hother
      apply extChartAt_target_subset_range center.val
      apply interior_subset
      simpa only [coordinateChart, interiorSmoothCoordinateChart, interiorEuclideanChart_target] using hother
    have hdifferentiable : DifferentiableAt ℝ coordinate point :=
      ((hcoordinate point (extChartAt_target_subset_range center.val htarget)).contDiffAt
        hmodelNeighborhood).differentiableAt (by simp)
    have hpairing := coordinate_test_flux_pairing_intrinsic center data function coordinate htarget
      (hfunction.mdifferentiableAt (by simp)) hdifferentiable
    have hgerm := boundaryZeroExtension_eventuallyEq_on_source center test
      ((extChartAt (𝓡∂ 3) center.val).map_target htarget)
    rw [mvfderiv_eq_of_eventuallyEq hgerm] at hpairing
    have hvalue : coordinate point = test ((extChartAt (𝓡∂ 3) center.val).symm point) :=
      boundaryZeroExtension_on_target center test htarget
    dsimp only [bulk]
    rw [hpairing, hvalue]
    change Real.sqrt (metricInBoundaryCoordinates center data point).det *
        (mvfderiv (I := 𝓡∂ 3) test ((extChartAt (𝓡∂ 3) center.val).symm point)
            (data.gradient function ((extChartAt (𝓡∂ 3) center.val).symm point)) +
          test ((extChartAt (𝓡∂ 3) center.val).symm point) *
            data.laplacian function ((extChartAt (𝓡∂ 3) center.val).symm point)) = _
    ring
  have hsubsetUpper : coordinateChart.chart.target ⊆ {point : SpatialPoint | 0 < point 0} := by
    intro point hpoint
    have hinterior : point ∈ interior (range (𝓡∂ 3)) :=
      (chartAt (EuclideanHalfSpace 3) center.val).interior_extend_target_subset_interior_range
        (by simpa only [coordinateChart, interiorSmoothCoordinateChart, interiorEuclideanChart_target,
              extChartAt] using hpoint)
    simpa only [interior_range_modelWithCornersEuclideanHalfSpace] using hinterior
  have hbulkZero (point : SpatialPoint)
      (hpoint : point ∈ {point : SpatialPoint | 0 < point 0} \ coordinateChart.chart.target) :
      bulk point = 0 := by
    have hnotTarget : point ∉ (extChartAt (𝓡∂ 3) center.val).target := by
      intro htarget
      apply hpoint.2
      apply mem_interior_target center htarget
      simpa only [interior_range_modelWithCornersEuclideanHalfSpace] using hpoint.1
    have houtside : point ∉ tsupport coordinate := fun h => hnotTarget (hcoordinateTarget h)
    simp only [bulk, partialDerivative, fderiv_of_notMem_tsupport ℝ houtside,
      zero_apply, zero_mul, Finset.sum_const_zero,
      image_eq_zero_of_notMem_tsupport houtside, zero_add]
  have hbulkIntegral : (∫ point, data.scalarGreenIntegrand function test point ∂data.volume) =
      ∫ point in {point : SpatialPoint | 0 < point 0}, bulk point := by
    calc
      _ = ∫ point in (extChartAt (𝓡∂ 3) center.val).source,
          data.scalarGreenIntegrand function test point ∂data.volume :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hsourceZero).symm
      _ = ∫ point in (extChartAt (𝓡∂ 3) center.val).target,
          Real.sqrt (metricInBoundaryCoordinates center data point).det *
            data.scalarGreenIntegrand function test ((extChartAt (𝓡∂ 3) center.val).symm point) :=
        integral_boundaryChart_volume center data endChart _
          (data.scalarGreenIntegrand_continuous hfunction htest).continuousOn
      _ = ∫ point in coordinateChart.chart.target,
          Real.sqrt (metricInBoundaryCoordinates center data point).det *
            data.scalarGreenIntegrand function test ((extChartAt (𝓡∂ 3) center.val).symm point) :=
        setIntegral_congr_set (target_ae_eq_interior_target center)
      _ = ∫ point in coordinateChart.chart.target, bulk point :=
        setIntegral_congr_fun coordinateChart.chart.open_target.measurableSet hbulkPoint
      _ = _ := (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous).measurableSet
        hsubsetUpper hbulkZero).symm
  have hfaceTarget (point : SurfacePoint) (hpoint : coordinate (BoundaryModel.inclusion point) ≠ 0) :
      point ∈ (chart center).target := by
    have htarget := hcoordinateTarget (subset_tsupport coordinate hpoint)
    change BoundaryModel.halfSpaceInclusion point ∈ (chartAt (EuclideanHalfSpace 3) center.val).target
    rw [extChartAt_target] at htarget
    have hmodel : (𝓡∂ 3).symm (BoundaryModel.inclusion point) =
        BoundaryModel.halfSpaceInclusion point := by
      have hinc : (𝓡∂ 3) (BoundaryModel.halfSpaceInclusion point) = BoundaryModel.inclusion point := by
        rfl
      rw [← hinc]
      exact (𝓡∂ 3).left_inv _
    simpa only [mem_inter_iff, mem_preimage, hmodel] using htarget.1
  let boundaryRegion := (𝓡∂ 3).boundary M ∩ (extChartAt (𝓡∂ 3) center.val).source
  let boundaryIntegrand : M → ℝ := fun point =>
    test point * data.originalBoundaryOutwardFluxDensity function point
  have hfacePullback := (integrable_boundaryChart_test_iff center data
    (data.originalBoundaryOutwardFluxDensity function) coordinate hfaceTarget).mpr hface
  have hfaceIntegrable : IntegrableOn boundaryIntegrand boundaryRegion data.surfaceAreaMeasure := by
    apply hfacePullback.congr_fun
    · intro point hpoint
      exact congrArg (fun z : ℝ => z * data.originalBoundaryOutwardFluxDensity function point)
        (boundaryZeroExtension_on_source center test hpoint.2)
    · exact data.compact_boundary.isClosed.measurableSet.inter
        (isOpen_extChartAt_source center.val).measurableSet
  have hfaceZero (point : M) (hpoint : point ∈ (𝓡∂ 3).boundary M \ boundaryRegion) :
      boundaryIntegrand point = 0 := by
    have hnotSource : point ∉ (extChartAt (𝓡∂ 3) center.val).source :=
      fun h => hpoint.2 ⟨hpoint.1, h⟩
    have houtside : point ∉ tsupport test := fun h => hnotSource (hsource h)
    simp only [boundaryIntegrand, image_eq_zero_of_notMem_tsupport houtside, zero_mul]
  have hboundaryIntegrable : IntegrableOn boundaryIntegrand ((𝓡∂ 3).boundary M)
      data.surfaceAreaMeasure :=
    hfaceIntegrable.of_forall_sdiff_eq_zero data.compact_boundary.isClosed.measurableSet hfaceZero
  refine ⟨hintegrable, hboundaryIntegrable, ?_⟩
  rw [hbulkIntegral]
  calc
    _ = _ := hidentity
    _ = ∫ point in boundaryRegion, boundaryIntegrand point ∂data.surfaceAreaMeasure := by
      rw [← integral_boundaryChart_test center data
        (data.originalBoundaryOutwardFluxDensity function) coordinate hfaceTarget]
      apply setIntegral_congr_fun
        (data.compact_boundary.isClosed.measurableSet.inter
          (isOpen_extChartAt_source center.val).measurableSet)
      intro point hpoint
      exact congrArg (fun z : ℝ => z * data.originalBoundaryOutwardFluxDensity function point)
        (boundaryZeroExtension_on_source center test hpoint.2)
    _ = _ := (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      data.compact_boundary.isClosed.measurableSet inter_subset_left hfaceZero).symm

theorem integral_scalarGreenIntegrand_boundary_on_compact
    (center : BoundaryPoint M) (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (function test : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (htest : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ test)
    (hsupport : HasCompactSupport test)
    (hsource : tsupport test ⊆ (extChartAt (𝓡∂ 3) center.val).source)
    {region : Set M} (hcompact : IsCompact region) (hregion : tsupport test ⊆ region) :
    IntegrableOn (data.scalarGreenIntegrand function test) region data.volume ∧
      IntegrableOn (fun point => test point * data.originalBoundaryOutwardFluxDensity function point)
        ((𝓡∂ 3).boundary M) data.surfaceAreaMeasure ∧
      (∫ point in region, data.scalarGreenIntegrand function test point ∂data.volume) =
        ∫ point in (𝓡∂ 3).boundary M,
          test point * data.originalBoundaryOutwardFluxDensity function point ∂data.surfaceAreaMeasure := by
  obtain ⟨hintegrable, hboundary, hidentity⟩ :=
    integral_scalarGreenIntegrand_boundary center data endChart function test hfunction htest hsupport hsource
  refine ⟨hintegrable.integrableOn, hboundary, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint =>
    data.scalarGreenIntegrand_eq_zero_of_notMem_tsupport function test
      (fun h => hpoint (hregion h)))]
  exact hidentity

end

end JSPPenrose.BoundaryPoint
