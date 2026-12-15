import JSPPenrose.CompactCollarShape
import JSPPenrose.UmbilicSurfaceMeanCurvature
import JSPPenrose.CollarTensorDerivative

/-!
The actual mean curvature, tangential tensor trace and future expansion
of every strictly interior slice of the compact collar.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
  {left right : ℝ} [Fact (left < right)]

local instance compactCollarMeanCurvatureInstance0 : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
local instance compactCollarMeanCurvatureInstance1 : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold

variable [CompactSpace S]
  (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
  (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
  (field : (point : S × ℝ) → SurfaceTangent point.1)
  (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
  (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
  (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
  (hnormalCorrection : ContMDiff model 𝓘(ℝ, ℝ) ∞ normalCorrection)
  (hfield : ContMDiff model (𝓡 2).tangent ∞
    (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
  (hpositive : ∀ point, lapse point ≠ 0)

theorem interiorSlice_meanCurvature (time : Set.Icc left right)
    (hleft : left < time.val) (hright : time.val < right) (point : S)
    (hevolution : deriv (fun other => factor (point, other)) time.val =
      -lapse (point, time.val) * coefficient (point, time.val)) :
    let actual := compactInitialData (left := left) (right := right) surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
    (interiorSliceSurface time hleft hright).meanCurvature actual (compactNormal lapse) point =
      -2 * coefficient (point, time.val) := by
  let actual := compactInitialData (left := left) (right := right) surface data lapse factor coefficient normalCorrection field
    hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
  have hnormal : (interiorSliceSurface time hleft hright).IsUnitNormalField actual (compactNormal lapse) :=
    ⟨compactNormal_smooth lapse hlapse hpositive, fun other =>
      ⟨compactNormal_metric_unit surface data lapse factor coefficient normalCorrection field
        hlapse hfactor hcoefficient hnormalCorrection hfield hpositive (other, time),
        fun vector => compactNormal_metric_slice surface data lapse factor coefficient normalCorrection field
          hlapse hfactor hcoefficient hnormalCorrection hfield hpositive time other vector⟩⟩
  have hshape (first second : SurfaceTangent point) :
      actual.metric.inner (point, time)
        (actual.connection (compactNormal lapse) (point, time)
          ((interiorSliceSurface time hleft hright).differential point first))
        ((interiorSliceSurface time hleft hright).differential point second) =
      (-coefficient (point, time.val)) * (interiorSliceSurface time hleft hright).inducedMetric
        actual point first second := by
    change compactSliceSecondFundamentalForm surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive (point, time) first second = _
    rw [compactSliceSecondFundamentalForm_apply surface data lapse factor coefficient normalCorrection field
        hlapse hfactor hcoefficient hnormalCorrection hfield hpositive _ hleft hright hevolution,
      interiorSlice_inducedMetric surface data lapse factor coefficient normalCorrection field
        hlapse hfactor hcoefficient hnormalCorrection hfield hpositive time hleft hright point]
    ring
  have htrace := (interiorSliceSurface time hleft hright).meanCurvature_eq_twice_umbilic actual
    (compactNormal lapse) point hnormal (-coefficient (point, time.val)) hshape
  simpa only [mul_neg, neg_mul] using htrace

theorem interiorSlice_tensorTrace (time : Set.Icc left right)
    (hleft : left < time.val) (hright : time.val < right) (point : S) :
    let actual := compactInitialData (left := left) (right := right) surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
    (interiorSliceSurface time hleft hright).tangentialTrace actual point
      (compactNormal lapse (point, time)) = 2 * coefficient (point, time.val) := by
  let actual := compactInitialData (left := left) (right := right) surface data lapse factor coefficient normalCorrection field
    hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
  let chart := interiorChart (left := left) (right := right) point
  let coordinate := chart.chart (point, time)
  have hsource : (point, time) ∈ chart.chart.source := by
    change (point, time) ∈ (interiorChart (left := left) (right := right) point).chart.source
    rw [interiorChart_source]
    exact ⟨mem_chart_source SurfacePoint point, hleft, hright⟩
  have hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint point).target := by
    change (chartAt SurfacePoint point) point ∈ (chartAt SurfacePoint point).target
    exact (chartAt SurfacePoint point).map_source (mem_chart_source SurfacePoint point)
  have htime : coordinate 0 = time.val := rfl
  have hnative : coordinatePoint point coordinate = (point, time.val) := by
    apply Prod.ext
    · change (chartAt SurfacePoint point).symm ((chartAt SurfacePoint point) point) = point
      exact (chartAt SurfacePoint point).left_inv (mem_chart_source SurfacePoint point)
    · rfl
  have hgerms := compact_constraint_coordinate_germs surface data lapse factor coefficient normalCorrection field
    hlapse hfactor hcoefficient hnormalCorrection hfield hpositive point hcoordinate
    (by simpa only [htime] using hleft) (by simpa only [htime] using hright)
  have htrace := chart.intrinsicTrace_eq_coordinates actual actual.secondFundamentalForm (chart.chart.map_source hsource)
  rw [chart.chart.left_inv hsource, chart.tensorComponents_secondFundamentalForm] at htrace
  rw [tensorTrace_congr hgerms.1.eq_of_nhds hgerms.2.eq_of_nhds] at htrace
  have hdet := (surface.surfaceChartMetric_posDef data point hcoordinate).det_pos
  have hleafDet : (leafMetricCoordinates surface data point factor coordinate).det ≠ 0 := by
    change (Real.exp (2 * scalarCoordinates point factor coordinate) •
      surface.surfaceChartMetric data point (BoundaryModel.projection coordinate)).det ≠ 0
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Real.exp_ne_zero _)) hdet.ne'
  have htraceBlock := CollarCoordinates.collarTensor_trace
    (scalarCoordinates point lapse) (scalarCoordinates point coefficient)
    (scalarCoordinates point normalCorrection) (mixedCoordinates surface data point field)
    (leafMetricCoordinates surface data point factor) coordinate (hpositive _) hleafDet
    (fun first second => by
      change Real.exp (2 * scalarCoordinates point factor coordinate) *
          surface.surfaceChartMetric data point (BoundaryModel.projection coordinate) first second =
        Real.exp (2 * scalarCoordinates point factor coordinate) *
          surface.surfaceChartMetric data point (BoundaryModel.projection coordinate) second first
      rw [surface.surfaceChartMetric_symmetric])
  rw [htraceBlock] at htrace
  have hnormal := compactNormal_tensor_normal surface data lapse factor coefficient normalCorrection field
    hlapse hfactor hcoefficient hnormalCorrection hfield hpositive (point, time)
  dsimp only
  rw [(interiorSliceSurface time hleft hright).tangentialTrace_eq]
  change actual.intrinsicTrace actual.secondFundamentalForm (point, time) -
    actual.secondFundamentalForm (point, time) (compactNormal lapse (point, time)) (compactNormal lapse (point, time)) = _
  rw [htrace, hnormal]
  change 3 * coefficient (coordinatePoint point coordinate) +
    normalCorrection (coordinatePoint point coordinate) / lapse (coordinatePoint point coordinate) -
    (coefficient (point, time.val) + normalCorrection (point, time.val) / lapse (point, time.val)) = _
  rw [hnative]
  ring

theorem interiorSlice_futureExpansion_zero (time : Set.Icc left right)
    (hleft : left < time.val) (hright : time.val < right) (point : S)
    (hevolution : deriv (fun other => factor (point, other)) time.val =
      -lapse (point, time.val) * coefficient (point, time.val)) :
    let actual := compactInitialData (left := left) (right := right) surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
    (interiorSliceSurface time hleft hright).nullExpansion actual .future (compactNormal lapse) point = 0 := by
  dsimp only
  rw [EmbeddedSurface.nullExpansion,
    interiorSlice_meanCurvature surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive time hleft hright point hevolution]
  erw [interiorSlice_tensorTrace surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive time hleft hright point]
  simp [JSPPenrose.nullExpansion, HorizonSign.factor]

end

end JSPPenrose.ProductCollar
