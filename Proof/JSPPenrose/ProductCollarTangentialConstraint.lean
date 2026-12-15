import JSPPenrose.ProductCollarMixedCoordinates
import JSPPenrose.SurfaceCovectorIntrinsic

/-!
For a separated reference drift, the actual coordinate tangential
momentum is the covector dual of an explicitly defined surface field.
The inverse block metric splits its full squared norm into normal and
tangential parts.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 690000

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Matrix
open scoped BigOperators ContDiff Topology

theorem block_momentumNormSq (lapse : SpatialPoint → ℝ) (leaf : LeafMetricField)
    (tensor : TensorField) (point : SpatialPoint) (hlapse : lapse point ≠ 0)
    (hleaf : (leaf point).det ≠ 0) :
    momentumNormSq (blockMetric lapse leaf) tensor point =
      (∑ index, momentumDensity (blockMetric lapse leaf) tensor point index * unitNormal lapse point index) ^ 2 +
      ∑ first : Fin 2, ∑ second : Fin 2, (leaf point)⁻¹ first second *
        momentumDensity (blockMetric lapse leaf) tensor point first.succ *
        momentumDensity (blockMetric lapse leaf) tensor point second.succ := by
  rw [momentumNormSq, blockMetric_inverse lapse leaf point hlapse hleaf]
  simp only [blockInverse, Fin.sum_univ_succ, blockTensor_zero_zero,
    blockTensor_zero_succ, blockTensor_succ_zero, blockTensor_succ_succ,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    unitNormal, PiLp.toLp_apply, Fin.cons_zero, Fin.cons_succ, mul_zero]
  ring

end

end JSPPenrose.CollarCoordinates

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

def tangentialConstraintVector (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse coefficient : S × ℝ → ℝ) (field : SurfaceVectorField S) (amplitude : ℝ → ℝ)
    (point : S × ℝ) : SurfaceTangent point.1 :=
  (deriv amplitude point.2 / lapse point) • field point.1 -
    (2 * coefficient point) • (amplitude point.2 • field point.1) -
    (2 : ℝ) • surface.surfaceGradient data (fun other => coefficient (other, point.2)) point.1

theorem coordinate_tangentialConstraint_eq_covector (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (lapse factor coefficient : S × ℝ → ℝ)
    (normalCorrection amplitude : ℝ → ℝ) (field : SurfaceVectorField S)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
    (hnormal : ContDiff ℝ ∞ normalCorrection) (hamplitude : ContDiff ℝ ∞ amplitude)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (hpositive : ∀ point, 0 < lapse point)
    (hevolution : ∀ point : S × ℝ,
      deriv (fun time => factor (point.1, time)) point.2 = -lapse point * coefficient point)
    (center : S) {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target)
    (index : Fin 2) :
    let mixed := mixedCoordinates surface data center (fun point => amplitude point.2 • field point.1)
    let leaf := leafMetricCoordinates surface data center factor
    momentumDensity (CollarCoordinates.blockMetric (scalarCoordinates center lapse) leaf)
      (CollarCoordinates.collarTensor (scalarCoordinates center lapse) (scalarCoordinates center coefficient)
        (CollarCoordinates.timeFunction normalCorrection) mixed leaf) coordinate index.succ =
      surface.inducedMetric data (coordinatePoint center coordinate).1
        (tangentialConstraintVector surface data lapse coefficient field amplitude (coordinatePoint center coordinate))
        (EmbeddedSurface.surfaceCoordinateVector center index (coordinatePoint center coordinate).1) := by
  let time := coordinate 0
  let spatial := BoundaryModel.projection coordinate
  have hsplit : CollarCoordinates.leafInclusion time spatial = coordinate := by
    ext direction
    exact Fin.cases (CollarCoordinates.leafInclusion_zero time spatial)
      (fun j => CollarCoordinates.leafInclusion_succ time spatial j) direction
  have hfieldJoint : ContMDiff model (𝓡 2).tangent ∞
      (fun point : S × ℝ => TotalSpace.mk' SurfacePoint point.1 (amplitude point.2 • field point.1)) :=
    separatedField_joint_smooth amplitude field hamplitude hfield
  have hevolutionPoint : partialDerivative 0 (scalarCoordinates center factor) coordinate =
      -scalarCoordinates center lapse coordinate * scalarCoordinates center coefficient coordinate := by
    rw [scalarCoordinates_partial_time center hfactor hcoordinate]
    exact hevolution (coordinatePoint center coordinate)
  have hformula := CollarCoordinates.collar_constraint_tangential_momentum
    (reference := surface.surfaceChartMetric data center)
    (lapse := scalarCoordinates center lapse) (coefficient := scalarCoordinates center coefficient)
    (factor := scalarCoordinates center factor) (normalCorrection := normalCorrection)
    (mixed := mixedCoordinates surface data center (fun point => amplitude point.2 • field point.1))
    (time := time) (point := spatial)
    (surface.surfaceChartMetric_contDiffAt data center hcoordinate)
    (by simpa only [hsplit] using scalarCoordinates_contDiffAt center hlapse hcoordinate)
    (by simpa only [hsplit] using scalarCoordinates_contDiffAt center hcoefficient hcoordinate)
    (by simpa only [hsplit] using scalarCoordinates_contDiffAt center hfactor hcoordinate)
    (hnormal.differentiable (by simp) time)
    (by simpa only [hsplit] using mixedCoordinates_contDiffAt surface data center hfieldJoint hcoordinate)
    (by simpa only [hsplit] using! hpositive (coordinatePoint center coordinate))
    (surface.surfaceChartMetric_posDef data center hcoordinate).det_pos
    (surface.surfaceChartMetric_symmetric data center)
    (by simpa only [hsplit] using hevolutionPoint) index
  change momentumDensity
      (CollarCoordinates.blockMetric (scalarCoordinates center lapse) (leafMetricCoordinates surface data center factor))
      (CollarCoordinates.collarTensor (scalarCoordinates center lapse) (scalarCoordinates center coefficient)
        (CollarCoordinates.timeFunction normalCorrection)
        (mixedCoordinates surface data center (fun point => amplitude point.2 • field point.1))
        (leafMetricCoordinates surface data center factor)) (CollarCoordinates.leafInclusion time spatial) index.succ =
      partialDerivative 0 (fun other => mixedCoordinates surface data center
        (fun point => amplitude point.2 • field point.1) other index)
        (CollarCoordinates.leafInclusion time spatial) /
          scalarCoordinates center lapse (CollarCoordinates.leafInclusion time spatial) -
        2 * scalarCoordinates center coefficient (CollarCoordinates.leafInclusion time spatial) *
          mixedCoordinates surface data center (fun point => amplitude point.2 • field point.1)
            (CollarCoordinates.leafInclusion time spatial) index -
        2 * partialDerivative index.succ (scalarCoordinates center coefficient)
          (CollarCoordinates.leafInclusion time spatial) at hformula
  simp only [hsplit] at hformula
  rw [mixedCoordinates_separated_time_derivative surface data center field hfield
    (hamplitude.differentiable (by simp) (coordinate 0)) hcoordinate index,
    scalarCoordinates_partial_tangent center hcoefficient hcoordinate index] at hformula
  have hcoefficientDerivative := EmbeddedSurface.surfaceCoordinateVector_derivative center index hcoordinate
    ((scalar_slice_smooth hcoefficient time).mdifferentiableAt (by simp))
  rw [← hcoefficientDerivative] at hformula
  calc
    _ = _ := hformula
    _ = _ := by
      have hs (z:S) (a:ℝ) (v w : SurfaceTangent z) :
          surface.inducedMetric data z (a • v) w = a * surface.inducedMetric data z v w := by
        rw [map_smul]; rfl
      have hd (z:S) (v w u : SurfaceTangent z) :
          surface.inducedMetric data z (v - w) u =
            surface.inducedMetric data z v u - surface.inducedMetric data z w u := by
        rw [map_sub (surface.inducedMetric data z)]; rfl
      simp only [tangentialConstraintVector, hd, hs,
        surface.surfaceGradient_pairing, mixedCoordinates, scalarCoordinates,
        coordinatePoint, EmbeddedSurface.surfaceVectorCovector, time, Function.comp_apply]
      ring

theorem coordinate_momentumNormSq_eq_split (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (lapse factor : S × ℝ → ℝ)
    (tensor : TensorField) (field : SurfaceVectorField S) {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target)
    (hlapse : lapse (coordinatePoint center coordinate) ≠ 0)
    (htangent : ∀ index : Fin 2,
      momentumDensity (CollarCoordinates.blockMetric (scalarCoordinates center lapse)
        (leafMetricCoordinates surface data center factor)) tensor coordinate index.succ =
        surface.surfaceVectorCovector data center field (BoundaryModel.projection coordinate) index) :
    momentumNormSq (CollarCoordinates.blockMetric (scalarCoordinates center lapse)
      (leafMetricCoordinates surface data center factor)) tensor coordinate =
      (∑ index, momentumDensity (CollarCoordinates.blockMetric (scalarCoordinates center lapse)
        (leafMetricCoordinates surface data center factor)) tensor coordinate index *
        CollarCoordinates.unitNormal (scalarCoordinates center lapse) coordinate index) ^ 2 +
      Real.exp (-(2 * factor (coordinatePoint center coordinate))) *
        surface.inducedMetric data (coordinatePoint center coordinate).1
          (field (coordinatePoint center coordinate).1) (field (coordinatePoint center coordinate).1) := by
  have hdet := (surface.surfaceChartMetric_posDef data center hcoordinate).det_pos
  have hleafDet : 0 < (leafMetricCoordinates surface data center factor coordinate).det := by
    change 0 < (Real.exp (2 * scalarCoordinates center factor coordinate) •
      surface.surfaceChartMetric data center (BoundaryModel.projection coordinate)).det
    rw [Matrix.det_smul]
    exact mul_pos (pow_pos (Real.exp_pos _) _) hdet
  rw [CollarCoordinates.block_momentumNormSq (scalarCoordinates center lapse)
    (leafMetricCoordinates surface data center factor) tensor coordinate hlapse hleafDet.ne']
  apply congrArg (fun value =>
    (∑ index, momentumDensity (CollarCoordinates.blockMetric (scalarCoordinates center lapse)
      (leafMetricCoordinates surface data center factor)) tensor coordinate index *
      CollarCoordinates.unitNormal (scalarCoordinates center lapse) coordinate index) ^ 2 + value)
  simp_rw [htangent]
  change SurfaceCalculus.covectorNormSq
    (SurfaceCalculus.conformalMetric (surface.surfaceChartMetric data center)
      (fun point => factor ((chartAt SurfacePoint center).symm point, coordinate 0)))
    (surface.surfaceVectorCovector data center field) (BoundaryModel.projection coordinate) = _
  rw [SurfaceCalculus.covectorNormSq_conformal _ _ _ _ hdet.ne',
    surface.surfaceVectorCovector_normSq data center field hcoordinate]
  rfl

end

end JSPPenrose.ProductCollar
