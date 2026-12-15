import JSPPenrose.CompactCollarCoordinateForms
import JSPPenrose.LocalConstraintDensities

/-!
The actual compact collar constraint densities equal those of its
time-first block metric and tensor at every interior coordinate point.
-/


set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
  {left right : ℝ} [Fact (left < right)]

local instance profileConstraintDensitiesInstance0 : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
local instance profileConstraintDensitiesInstance1 : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold

variable (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
  (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
  (field : (point : S × ℝ) → SurfaceTangent point.1)
  (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
  (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
  (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
  (hnormalCorrection : ContMDiff model 𝓘(ℝ, ℝ) ∞ normalCorrection)
  (hfield : ContMDiff model (𝓡 2).tangent ∞
    (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
  (hpositive : ∀ point, lapse point ≠ 0) [CompactSpace S]

theorem compact_constraint_coordinate_germs (center : S) {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target)
    (hleft : left < coordinate 0) (hright : coordinate 0 < right) :
    let actual := compactInitialData (left := left) (right := right) surface data lapse factor
      coefficient normalCorrection field hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
    let chart := interiorChart (left := left) (right := right) center
    (chart.metricInCoordinates actual =ᶠ[𝓝 coordinate]
      CollarCoordinates.blockMetric (scalarCoordinates center lapse)
        (leafMetricCoordinates surface data center factor)) ∧
    (chart.tensorInCoordinates actual =ᶠ[𝓝 coordinate]
      CollarCoordinates.collarTensor (scalarCoordinates center lapse) (scalarCoordinates center coefficient)
        (scalarCoordinates center normalCorrection) (mixedCoordinates surface data center field)
        (leafMetricCoordinates surface data center factor)) := by
  let actual := compactInitialData (left := left) (right := right) surface data lapse factor
    coefficient normalCorrection field hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
  let chart := interiorChart (left := left) (right := right) center
  have htarget : coordinate ∈ chart.chart.target := by
    rw [interiorChart_target]
    exact ⟨hcoordinate, hleft, hright⟩
  constructor
  · filter_upwards [chart.chart.open_target.mem_nhds htarget] with other hother
    change other ∈ (interiorChart (left := left) (right := right) center).chart.target at hother
    rw [interiorChart_target] at hother
    exact compact_metricInCoordinates surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive center
      hother.1 hother.2.1 hother.2.2
  · filter_upwards [chart.chart.open_target.mem_nhds htarget] with other hother
    change other ∈ (interiorChart (left := left) (right := right) center).chart.target at hother
    rw [interiorChart_target] at hother
    exact compact_tensorInCoordinates surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive center
      hother.1 hother.2.1 hother.2.2

theorem compact_constraint_densities (center : S) {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target)
    (hleft : left < coordinate 0) (hright : coordinate 0 < right) :
    let actual := compactInitialData (left := left) (right := right) surface data lapse factor
      coefficient normalCorrection field hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
    let chart := interiorChart (left := left) (right := right) center
    let metric := CollarCoordinates.blockMetric (scalarCoordinates center lapse)
      (leafMetricCoordinates surface data center factor)
    let tensor := CollarCoordinates.collarTensor (scalarCoordinates center lapse) (scalarCoordinates center coefficient)
      (scalarCoordinates center normalCorrection) (mixedCoordinates surface data center field)
      (leafMetricCoordinates surface data center factor)
    actual.scalarCurvature (chart.chart.symm coordinate) = coordinateScalarCurvature metric coordinate ∧
      actual.intrinsicEnergyDensity (chart.chart.symm coordinate) = energyDensity metric tensor coordinate ∧
      (∀ vector : SpatialPoint,
        actual.momentumCovector (chart.chart.symm coordinate) (chart.inverseDifferential coordinate vector) =
          ∑ index, momentumDensity metric tensor coordinate index * vector index) ∧
      actual.intrinsicMomentumNormSq (chart.chart.symm coordinate) = momentumNormSq metric tensor coordinate ∧
      (actual.intrinsicDominantEnergyAt (chart.chart.symm coordinate) ↔ dominantEnergyAt metric tensor coordinate) := by
  let actual := compactInitialData (left := left) (right := right) surface data lapse factor
    coefficient normalCorrection field hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
  let chart := interiorChart (left := left) (right := right) center
  have htarget : coordinate ∈ chart.chart.target := by
    rw [interiorChart_target]
    exact ⟨hcoordinate, hleft, hright⟩
  have hgerms := compact_constraint_coordinate_germs surface data lapse factor coefficient normalCorrection field
    hlapse hfactor hcoefficient hnormalCorrection hfield hpositive center hcoordinate hleft hright
  exact chart.constraint_densities_of_germs actual htarget hgerms.1 hgerms.2

end

end JSPPenrose.ProductCollar
