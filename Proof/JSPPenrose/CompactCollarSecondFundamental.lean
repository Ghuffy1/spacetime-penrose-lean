import JSPPenrose.CompactCollarSlices
import JSPPenrose.ProfileConstraintDensities
import JSPPenrose.ProductCollarMixedCoordinates

/-!
The second fundamental form of the actual compact collar slices is
computed with the Levi-Civita connection of the constructed initial
data and the actual reciprocal-lapse unit normal.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section
set_option maxHeartbeats 660000

open Bundle Filter Manifold Matrix Set
open scoped BigOperators ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
  {left right : ℝ} [Fact (left < right)]

local instance compactCollarSecondFundamentalInstance0 : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
local instance compactCollarSecondFundamentalInstance1 : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold

theorem compactNormal_coordinateVector (lapse : S × ℝ → ℝ) (center : S)
    (point : S × Set.Icc left right) (hpoint : point.1 ∈ (chartAt SurfacePoint center).source)
    (hleft : left < point.2.val) (hright : point.2.val < right) :
    compactNormal lapse point = (lapse (rechartedInclusion point))⁻¹ •
      (interiorChart center).coordinateVector 0 point := by
  apply (rechartedInclusion_differential_isInvertible point).injective
  rw [inclusion_compactNormal, map_smul,
    inclusion_coordinateVector center point hpoint hleft hright]
  change normal lapse (rechartedInclusion point) =
    (lapse (rechartedInclusion point))⁻¹ • timeField (rechartedInclusion point)
  apply Prod.ext
  · exact (smul_zero (lapse (rechartedInclusion point))⁻¹).symm
  · exact (mul_one (lapse (rechartedInclusion point))⁻¹).symm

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

def compactSliceSecondFundamentalForm (point : S × Set.Icc left right) :
    SurfaceTangent point.1 →L[ℝ] SurfaceTangent point.1 →L[ℝ] ℝ :=
  let actual := compactInitialData (left:=left) (right:=right) surface data lapse factor coefficient normalCorrection field
    hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
  (actual.metric.inner point).bilinearComp
    ((actual.connection (compactNormal lapse) point).comp
      (mfderiv (𝓡 2) (𝓡∂ 3) (compactSlice point.2) point.1))
    (mfderiv (𝓡 2) (𝓡∂ 3) (compactSlice point.2) point.1)

theorem compactSliceSecondFundamentalForm_coordinate (center : S)
    {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target)
    (hleft : left < coordinate 0) (hright : coordinate 0 < right)
    (hevolution : deriv (fun time => factor
      (((chartAt SurfacePoint center).symm (BoundaryModel.projection coordinate)), time)) (coordinate 0) =
        -lapse (coordinatePoint center coordinate) * coefficient (coordinatePoint center coordinate))
    (first second : Fin 2) :
    let point := (interiorChart (left := left) (right := right) center).chart.symm coordinate
    compactSliceSecondFundamentalForm surface data lapse factor coefficient normalCorrection field
        hlapse hfactor hcoefficient hnormalCorrection hfield hpositive point
        (EmbeddedSurface.surfaceCoordinateVector center first point.1)
        (EmbeddedSurface.surfaceCoordinateVector center second point.1) =
      -coefficient (coordinatePoint center coordinate) * Real.exp (2 * factor (coordinatePoint center coordinate)) *
        surface.inducedMetric data point.1
          (EmbeddedSurface.surfaceCoordinateVector center first point.1)
          (EmbeddedSurface.surfaceCoordinateVector center second point.1) := by
  let actual := compactInitialData (left:=left) (right:=right) surface data lapse factor coefficient normalCorrection field
    hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
  let chart := interiorChart (left := left) (right := right) center
  let point := chart.chart.symm coordinate
  let scalar := fun other : S × Set.Icc left right => (lapse (rechartedInclusion other))⁻¹
  let normalField := fun other => scalar other • chart.coordinateVector 0 other
  have htarget : coordinate ∈ chart.chart.target := by
    rw [interiorChart_target]
    exact ⟨hcoordinate, hleft, hright⟩
  have hsource := chart.chart.map_target htarget
  have hsourceParts : point.1 ∈ (chartAt SurfacePoint center).source ∧
      left < point.2.val ∧ point.2.val < right := by
    change point ∈ (interiorChart (left := left) (right := right) center).chart.source at hsource
    rwa [interiorChart_source] at hsource
  have hvalue := inclusion_inverseChart_value center hleft hright
  have hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar :=
    (hlapse.comp rechartedInclusion_smooth).inv₀ (fun other => hpositive _)
  have hvector (index : SpatialIndex) := chart.coordinateVector_smoothAt index hsource
  have hnormal := (compactNormal_smooth lapse hlapse hpositive).contMDiffAt (x := point)
  have hnormalField := hscalar.contMDiffAt.smul_section (hvector 0)
  have hagrees : compactNormal lapse =ᶠ[𝓝 point] normalField := by
    filter_upwards [chart.chart.open_source.mem_nhds hsource] with other hother
    change other ∈ (interiorChart (left := left) (right := right) center).chart.source at hother
    rw [interiorChart_source] at hother
    exact compactNormal_coordinateVector lapse center other hother.1 hother.2.1 hother.2.2
  have hconnection := actual.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hnormal.mdifferentiableAt (by simp)) (hnormalField.mdifferentiableAt (by simp)) (by simp) hagrees
  have hleibniz := actual.connection.isCovariantDerivativeOnUniv.leibniz
    ((hvector 0).mdifferentiableAt (by simp)) (hscalar.mdifferentiableAt (by simp))
  have hleafVector (index : Fin 2) :
      mfderiv (𝓡 2) (𝓡∂ 3) (compactSlice point.2) point.1
        (EmbeddedSurface.surfaceCoordinateVector center index point.1) =
      chart.coordinateVector index.succ point := by
    rw [compactSlice_differential]
    apply (rechartedInclusion_differential_isInvertible point).injective
    rw [inclusion_compactLeafVector,
      inclusion_coordinateVector center point hsourceParts.1 hsourceParts.2.1 hsourceParts.2.2]
    rfl
  have hgerms := compact_constraint_coordinate_germs surface data lapse factor coefficient normalCorrection field
    hlapse hfactor hcoefficient hnormalCorrection hfield hpositive center hcoordinate hleft hright
  have hpartial (direction row column : SpatialIndex) :
      partialDerivative direction (fun other => chart.metricInCoordinates actual other row column) coordinate =
      partialDerivative direction (fun other => CollarCoordinates.blockMetric (scalarCoordinates center lapse)
        (leafMetricCoordinates surface data center factor) other row column) coordinate := by
    apply partialDerivative_congr _ direction
    filter_upwards [hgerms.1] with other hother
    exact congrArg (fun matrix => matrix row column) hother
  have hcoordinatePair := chart.connection_coordinate_pairing actual first.succ 0 second.succ htarget
  simp only [hpartial, CollarCoordinates.blockMetric,
    CollarCoordinates.blockTensor_succ_zero,
    CollarCoordinates.blockTensor_succ_succ, Pi.zero_apply, partialDerivative_const,
    zero_add, sub_zero] at hcoordinatePair
  have htime : CollarCoordinates.leafPartial 0 (leafMetricCoordinates surface data center factor) coordinate =
      (-2 * scalarCoordinates center lapse coordinate * scalarCoordinates center coefficient coordinate) •
        leafMetricCoordinates surface data center factor coordinate := by
    apply CollarCoordinates.conformalLeaf_timeDerivative
      (reference := CollarCoordinates.referenceLeaf (surface.surfaceChartMetric data center))
      (factor := scalarCoordinates center factor)
    · exact (CollarCoordinates.referenceLeaf_contDiffAt
        (surface.surfaceChartMetric_contDiffAt data center hcoordinate)).differentiableAt (by simp)
    · exact (scalarCoordinates_contDiffAt center hfactor hcoordinate).differentiableAt (by simp)
    · exact CollarCoordinates.referenceLeaf_timeDerivative
        ((surface.surfaceChartMetric_contDiffAt data center hcoordinate).differentiableAt (by simp))
    · rw [scalarCoordinates_partial_time center hfactor hcoordinate]
      exact hevolution
  have htimeEntry := congrArg (fun matrix : CollarCoordinates.LeafMatrix => matrix first second) htime
  have hpair : actual.metric.inner point
      (actual.connection (chart.coordinateVector 0) point (chart.coordinateVector first.succ point))
      (chart.coordinateVector second.succ point) =
      -scalarCoordinates center lapse coordinate * scalarCoordinates center coefficient coordinate *
        leafMetricCoordinates surface data center factor coordinate first second := by
    change actual.metric.inner point
      (actual.connection (chart.coordinateVector 0) point (chart.coordinateVector first.succ point))
      (chart.coordinateVector second.succ point) = _ at hcoordinatePair
    change partialDerivative 0 (fun other => leafMetricCoordinates surface data center factor other first second)
      coordinate = (-2 * scalarCoordinates center lapse coordinate * scalarCoordinates center coefficient coordinate) *
        leafMetricCoordinates surface data center factor coordinate first second at htimeEntry
    rw [htimeEntry] at hcoordinatePair
    linarith only [hcoordinatePair]
  have horthogonal : actual.metric.inner point (chart.coordinateVector 0 point)
      (chart.coordinateVector second.succ point) = 0 := by
    rw [chart.coordinateVector_in_chart 0 htarget, chart.coordinateVector_in_chart second.succ htarget]
    change chart.metricInCoordinates actual coordinate 0 second.succ = 0
    rw [hgerms.1.eq_of_nhds]
    rfl
  change actual.metric.inner point
    (actual.connection (compactNormal lapse) point
      (mfderiv (𝓡 2) (𝓡∂ 3) (compactSlice point.2) point.1
        (EmbeddedSurface.surfaceCoordinateVector center first point.1)))
    (mfderiv (𝓡 2) (𝓡∂ 3) (compactSlice point.2) point.1
      (EmbeddedSurface.surfaceCoordinateVector center second point.1)) = _
  rw [hleafVector first, hleafVector second, hconnection, hleibniz]
  have horth (a:ℝ) :
      actual.metric.inner point (a • chart.coordinateVector 0 point)
        (chart.coordinateVector second.succ point) = 0 := by
    rw [map_smul]
    change a * actual.metric.inner point _ _ = 0
    rw [horthogonal,mul_zero]
  simp only [_root_.add_apply, _root_.smul_apply, map_add, map_smul, smul_eq_mul]
  let a : ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) scalar point (chart.coordinateVector first.succ point)
  refine Eq.trans (congrArg₂ (fun x y : ℝ => x + y)
    (congrArg (fun x : ℝ => scalar point * x) hpair) (horth a)) ?_
  rw [add_zero]
  have hnativePoint : point.1 = (coordinatePoint center coordinate).1 := congrArg Prod.fst hvalue
  have hleafEntry : leafMetricCoordinates surface data center factor coordinate first second =
    Real.exp (2 * factor (coordinatePoint center coordinate)) *
      surface.inducedMetric data (coordinatePoint center coordinate).1
        (EmbeddedSurface.surfaceCoordinateVector center first (coordinatePoint center coordinate).1)
        (EmbeddedSurface.surfaceCoordinateVector center second (coordinatePoint center coordinate).1) := by
    exact congrArg (fun value : ℝ => Real.exp (2 * factor (coordinatePoint center coordinate)) * value)
      (surface.surfaceChartMetric_apply data center hcoordinate first second)
  rw [hleafEntry, hnativePoint]
  change (lapse (rechartedInclusion point))⁻¹ *
    (-(lapse (coordinatePoint center coordinate)) * coefficient (coordinatePoint center coordinate) * _) = _
  rw [hvalue]
  field_simp [hpositive (coordinatePoint center coordinate)]

end

end JSPPenrose.ProductCollar
