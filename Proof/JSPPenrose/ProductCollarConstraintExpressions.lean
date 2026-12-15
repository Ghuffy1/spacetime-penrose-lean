import JSPPenrose.ProductCollarMixedCoordinates
import JSPPenrose.SurfaceCovectorIntrinsic

/-!
The native collar constraint expressions in the fixed reference surface
metric. They follow from the actual coordinate block curvature and
momentum identities and the intrinsic surface coordinate formulas.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 690000

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

def nullConstraintExpression (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor : S × ℝ → ℝ) (field : (point : S × ℝ) → SurfaceTangent point.1)
    (point : S × ℝ) : ℝ :=
  Real.exp (-(2 * factor point)) *
    (surface.surfaceDriftOperator data (surface.gaussCurvature data)
        (fun other => field (other, point.2)) (fun other => lapse (other, point.2)) point.1 / lapse point -
      surface.surfaceLaplacian data (fun other => factor (other, point.2)) point.1)

def normalConstraintExpression (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient : S × ℝ → ℝ) (normalCorrection : ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1) (point : S × ℝ) : ℝ :=
  Real.exp (-(2 * factor point)) *
    (surface.surfaceDivergence data (fun other => field (other, point.2)) point.1 +
      2 * surface.inducedMetric data point.1 (field point)
        (surface.surfaceGradient data (fun other => lapse (other, point.2)) point.1) / lapse point) -
    2 * (deriv (fun time => coefficient (point.1, time)) point.2 +
      normalCorrection point.2 * coefficient point) / lapse point

variable (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
  (lapse factor coefficient : S × ℝ → ℝ) (normalCorrection : ℝ → ℝ)
  (field : (point : S × ℝ) → SurfaceTangent point.1)
  (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
  (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
  (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
  (hnormal : ContDiff ℝ ∞ normalCorrection)
  (hfield : ContMDiff model (𝓡 2).tangent ∞
    (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
  (hpositive : ∀ point, 0 < lapse point)
  (hevolution : ∀ point : S × ℝ,
    deriv (fun time => factor (point.1, time)) point.2 = -lapse point * coefficient point)

include hfactor hevolution in
private theorem coordinate_factor_evolution (center : S) {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target) :
    ∀ᶠ other in 𝓝 coordinate, partialDerivative 0 (scalarCoordinates center factor) other =
      -scalarCoordinates center lapse other * scalarCoordinates center coefficient other := by
  filter_upwards [BoundaryModel.projection.continuous.continuousAt.preimage_mem_nhds
    ((chartAt SurfacePoint center).open_target.mem_nhds hcoordinate)] with other hother
  rw [scalarCoordinates_partial_time center hfactor hother]
  exact hevolution (coordinatePoint center other)

include hlapse hfactor hcoefficient hnormal hfield hpositive hevolution

theorem coordinate_nullConstraint_eq_expression (center : S) {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target) :
    let metric := CollarCoordinates.blockMetric (scalarCoordinates center lapse)
      (leafMetricCoordinates surface data center factor)
    let tensor := CollarCoordinates.collarTensor (scalarCoordinates center lapse) (scalarCoordinates center coefficient)
      (CollarCoordinates.timeFunction normalCorrection) (mixedCoordinates surface data center field)
      (leafMetricCoordinates surface data center factor)
    energyDensity metric tensor coordinate +
      (∑ index, momentumDensity metric tensor coordinate index *
        CollarCoordinates.unitNormal (scalarCoordinates center lapse) coordinate index) =
      nullConstraintExpression surface data lapse factor field (coordinatePoint center coordinate) := by
  let time := coordinate 0
  let spatial := BoundaryModel.projection coordinate
  have hsplit : CollarCoordinates.leafInclusion time spatial = coordinate := by
    ext index
    exact Fin.cases (CollarCoordinates.leafInclusion_zero time spatial)
      (fun j => CollarCoordinates.leafInclusion_succ time spatial j) index
  have hformula := CollarCoordinates.collar_constraint_null_energy
    (reference := surface.surfaceChartMetric data center)
    (lapse := scalarCoordinates center lapse) (coefficient := scalarCoordinates center coefficient)
    (factor := scalarCoordinates center factor) (normalCorrection := normalCorrection)
    (mixed := mixedCoordinates surface data center field) (time := time) (point := spatial)
    (surface.surfaceChartMetric_contDiffAt data center hcoordinate)
    (by simpa only [hsplit] using scalarCoordinates_contDiffAt center hlapse hcoordinate)
    (by simpa only [hsplit] using scalarCoordinates_contDiffAt center hcoefficient hcoordinate)
    (by simpa only [hsplit] using scalarCoordinates_contDiffAt center hfactor hcoordinate)
    (hnormal.differentiable (by simp) time)
    (by simpa only [hsplit] using mixedCoordinates_contDiffAt surface data center hfield hcoordinate)
    (by simpa only [hsplit] using! hpositive (coordinatePoint center coordinate))
    (surface.surfaceChartMetric_posDef data center hcoordinate).det_pos
    (surface.surfaceChartMetric_symmetric data center)
    (by simpa only [hsplit] using coordinate_factor_evolution lapse factor coefficient hfactor hevolution center hcoordinate)
  change energyDensity
      (CollarCoordinates.blockMetric (scalarCoordinates center lapse)
        (leafMetricCoordinates surface data center factor))
      (CollarCoordinates.collarTensor (scalarCoordinates center lapse) (scalarCoordinates center coefficient)
        (CollarCoordinates.timeFunction normalCorrection) (mixedCoordinates surface data center field)
        (leafMetricCoordinates surface data center factor)) (CollarCoordinates.leafInclusion time spatial) +
      (∑ index, momentumDensity
        (CollarCoordinates.blockMetric (scalarCoordinates center lapse)
          (leafMetricCoordinates surface data center factor))
        (CollarCoordinates.collarTensor (scalarCoordinates center lapse) (scalarCoordinates center coefficient)
          (CollarCoordinates.timeFunction normalCorrection) (mixedCoordinates surface data center field)
          (leafMetricCoordinates surface data center factor)) (CollarCoordinates.leafInclusion time spatial) index *
        CollarCoordinates.unitNormal (scalarCoordinates center lapse)
          (CollarCoordinates.leafInclusion time spatial) index) =
      Real.exp (-(2 * scalarCoordinates center factor (CollarCoordinates.leafInclusion time spatial))) *
        (SurfaceCalculus.covectorOperator (surface.surfaceChartMetric data center)
          (CollarCoordinates.leafRestriction time (mixedCoordinates surface data center field))
          (CollarCoordinates.leafRestriction time (scalarCoordinates center lapse)) spatial /
            scalarCoordinates center lapse (CollarCoordinates.leafInclusion time spatial) -
          SurfaceCalculus.coordinateLaplacian (surface.surfaceChartMetric data center)
            (CollarCoordinates.leafRestriction time (scalarCoordinates center factor)) spatial) at hformula
  have hfieldSlice := field_slice_smooth hfield time
  have hlapseSlice := scalar_slice_smooth hlapse time
  have hfactorSlice := scalar_slice_smooth hfactor time
  have hoperator := surface.surfaceDriftOperator_eq_covectorOperator data center
    (fun other => field (other, time)) (fun other => lapse (other, time))
    hfieldSlice hlapseSlice hcoordinate
  have hext : spatial ∈ (extChartAt (𝓡 2) center).target := by
    rwa [EmbeddedSurface.surfaceChart_target_eq center]
  have hlaplacian := surface.surfaceLaplacian_eq_coordinates data center
    (fun other => factor (other, time)) hfactorSlice hext
  erw [scalarCoordinates_leafRestriction, scalarCoordinates_leafRestriction,
    mixedCoordinates_leafRestriction, ← hoperator, ← hlaplacian] at hformula
  simpa only [hsplit, leafMetricCoordinates, CollarCoordinates.conformalLeaf,
    CollarCoordinates.referenceLeaf, scalarCoordinates, nullConstraintExpression,
    coordinatePoint, time, spatial, Function.comp_apply] using! hformula

theorem coordinate_normalConstraint_eq_expression (center : S) {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target) :
    let metric := CollarCoordinates.blockMetric (scalarCoordinates center lapse)
      (leafMetricCoordinates surface data center factor)
    let tensor := CollarCoordinates.collarTensor (scalarCoordinates center lapse) (scalarCoordinates center coefficient)
      (CollarCoordinates.timeFunction normalCorrection) (mixedCoordinates surface data center field)
      (leafMetricCoordinates surface data center factor)
    (∑ index, momentumDensity metric tensor coordinate index *
      CollarCoordinates.unitNormal (scalarCoordinates center lapse) coordinate index) =
      normalConstraintExpression surface data lapse factor coefficient normalCorrection field
        (coordinatePoint center coordinate) := by
  let time := coordinate 0
  let spatial := BoundaryModel.projection coordinate
  have hsplit : CollarCoordinates.leafInclusion time spatial = coordinate := by
    ext index
    exact Fin.cases (CollarCoordinates.leafInclusion_zero time spatial)
      (fun j => CollarCoordinates.leafInclusion_succ time spatial j) index
  have hevolutionPoint : partialDerivative 0 (scalarCoordinates center factor) coordinate =
      -scalarCoordinates center lapse coordinate * scalarCoordinates center coefficient coordinate := by
    rw [scalarCoordinates_partial_time center hfactor hcoordinate]
    exact hevolution (coordinatePoint center coordinate)
  have hformula := CollarCoordinates.collar_constraint_normal_momentum
    (reference := surface.surfaceChartMetric data center)
    (lapse := scalarCoordinates center lapse) (coefficient := scalarCoordinates center coefficient)
    (factor := scalarCoordinates center factor) (normalCorrection := normalCorrection)
    (mixed := mixedCoordinates surface data center field) (time := time) (point := spatial)
    (surface.surfaceChartMetric_contDiffAt data center hcoordinate)
    (by simpa only [hsplit] using scalarCoordinates_contDiffAt center hlapse hcoordinate)
    (by simpa only [hsplit] using scalarCoordinates_contDiffAt center hcoefficient hcoordinate)
    (by simpa only [hsplit] using scalarCoordinates_contDiffAt center hfactor hcoordinate)
    (hnormal.differentiable (by simp) time)
    (by simpa only [hsplit] using mixedCoordinates_contDiffAt surface data center hfield hcoordinate)
    (by simpa only [hsplit] using! hpositive (coordinatePoint center coordinate))
    (surface.surfaceChartMetric_posDef data center hcoordinate).det_pos
    (surface.surfaceChartMetric_symmetric data center)
    (by simpa only [hsplit] using hevolutionPoint)
  change (∑ index, momentumDensity
      (CollarCoordinates.blockMetric (scalarCoordinates center lapse)
        (leafMetricCoordinates surface data center factor))
      (CollarCoordinates.collarTensor (scalarCoordinates center lapse) (scalarCoordinates center coefficient)
        (CollarCoordinates.timeFunction normalCorrection) (mixedCoordinates surface data center field)
        (leafMetricCoordinates surface data center factor)) (CollarCoordinates.leafInclusion time spatial) index *
      CollarCoordinates.unitNormal (scalarCoordinates center lapse)
        (CollarCoordinates.leafInclusion time spatial) index) =
      Real.exp (-(2 * scalarCoordinates center factor (CollarCoordinates.leafInclusion time spatial))) *
        (SurfaceCalculus.covectorDivergence (surface.surfaceChartMetric data center)
          (CollarCoordinates.leafRestriction time (mixedCoordinates surface data center field)) spatial +
          2 * SurfaceCalculus.covectorDerivativePairing (surface.surfaceChartMetric data center)
            (CollarCoordinates.leafRestriction time (mixedCoordinates surface data center field))
            (CollarCoordinates.leafRestriction time (scalarCoordinates center lapse)) spatial /
              scalarCoordinates center lapse (CollarCoordinates.leafInclusion time spatial)) -
      2 * (partialDerivative 0 (scalarCoordinates center coefficient) (CollarCoordinates.leafInclusion time spatial) +
        normalCorrection time * scalarCoordinates center coefficient (CollarCoordinates.leafInclusion time spatial)) /
          scalarCoordinates center lapse (CollarCoordinates.leafInclusion time spatial) at hformula
  have hfieldSlice := field_slice_smooth hfield time
  have hlapseSlice := scalar_slice_smooth hlapse time
  have hdivergence := surface.surfaceDivergence_eq_covectorDivergence data center
    (fun other => field (other, time)) hfieldSlice hcoordinate
  have hpairing := surface.surfaceVectorCovector_derivativePairing data center
    (fun other => field (other, time)) (fun other => lapse (other, time)) hcoordinate
    (hlapseSlice.mdifferentiableAt (by simp))
  rw [scalarCoordinates_leafRestriction, mixedCoordinates_leafRestriction,
    ← hdivergence, hpairing] at hformula
  simp only [hsplit] at hformula
  rw [scalarCoordinates_partial_time center hcoefficient hcoordinate] at hformula
  simpa only [leafMetricCoordinates, CollarCoordinates.conformalLeaf,
    CollarCoordinates.referenceLeaf, scalarCoordinates, normalConstraintExpression,
    coordinatePoint, time, spatial, Function.comp_apply] using! hformula

end

end JSPPenrose.ProductCollar
