import JSPPenrose.CollarNullEnergyConformal
import JSPPenrose.CollarReferenceLeaf

/-!
The three collar constraint identities for the actual reference-leaf
construction, with a normal correction depending only on time.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Filter Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

def timeFunction (function : ℝ → ℝ) : SpatialPoint → ℝ := fun point => function (point 0)

theorem timeFunction_differentiableAt {function : ℝ → ℝ} {point : SpatialPoint}
    (hfunction : DifferentiableAt ℝ function (point 0)) :
    DifferentiableAt ℝ (timeFunction function) point :=
  hfunction.comp point (EuclideanSpace.proj (0 : SpatialIndex) : SpatialPoint →L[ℝ] ℝ).differentiableAt

theorem timeFunction_tangentialDerivative {function : ℝ → ℝ} {point : SpatialPoint}
    (hfunction : DifferentiableAt ℝ function (point 0)) (index : Fin 2) :
    partialDerivative index.succ (timeFunction function) point = 0 := by
  have hderivative := hfunction.hasFDerivAt.comp point (EuclideanSpace.proj (0 : SpatialIndex) : SpatialPoint →L[ℝ] ℝ).hasFDerivAt
  unfold partialDerivative
  erw [hderivative.fderiv, ContinuousLinearMap.comp_apply]
  have hnormal : (EuclideanSpace.proj (0 : SpatialIndex) : SpatialPoint →L[ℝ] ℝ) (spatialDirection index.succ) = 0 := by
    simp [spatialDirection]
  rw [hnormal, map_zero]

theorem leafLapsePairing_eq_surface {leaf : LeafMetricField} {mixed : LeafCovectorField}
    {function : SpatialPoint → ℝ} {time : ℝ} {point : SurfacePoint}
    (hfunction : DifferentiableAt ℝ function (leafInclusion time point)) :
    leafLapsePairing function leaf mixed (leafInclusion time point) =
      SurfaceCalculus.covectorDerivativePairing (leafRestriction time leaf) (leafRestriction time mixed)
        (leafRestriction time function) point := by
  unfold leafLapsePairing SurfaceCalculus.covectorDerivativePairing
  simp_rw [partialDerivative_leafRestriction hfunction]
  rfl

theorem collar_constraint_null_energy
    {reference : SurfaceCalculus.MetricField} {lapse coefficient factor : SpatialPoint → ℝ}
    {normalCorrection : ℝ → ℝ} {mixed : LeafCovectorField} {time : ℝ} {point : SurfacePoint}
    (hreference : ContDiffAt ℝ ∞ reference point)
    (hlapse : ContDiffAt ℝ ∞ lapse (leafInclusion time point))
    (hcoefficient : ContDiffAt ℝ ∞ coefficient (leafInclusion time point))
    (hfactor : ContDiffAt ℝ ∞ factor (leafInclusion time point))
    (hnormal : DifferentiableAt ℝ normalCorrection time)
    (hmixed : ContDiffAt ℝ ∞ mixed (leafInclusion time point))
    (hlapsePositive : 0 < lapse (leafInclusion time point)) (hreferencePositive : 0 < (reference point).det)
    (hsymmetric : ∀ other first second, reference other first second = reference other second first)
    (hevolution : ∀ᶠ other in 𝓝 (leafInclusion time point),
      partialDerivative 0 factor other = -lapse other * coefficient other) :
    let leaf := conformalLeaf (referenceLeaf reference) factor
    let metric := blockMetric lapse leaf
    let tensor := collarTensor lapse coefficient (timeFunction normalCorrection) mixed leaf
    energyDensity metric tensor (leafInclusion time point) +
      (∑ index, momentumDensity metric tensor (leafInclusion time point) index *
        unitNormal lapse (leafInclusion time point) index) =
      Real.exp (-(2 * factor (leafInclusion time point))) *
        (SurfaceCalculus.covectorOperator reference (leafRestriction time mixed)
            (leafRestriction time lapse) point / lapse (leafInclusion time point) -
          SurfaceCalculus.coordinateLaplacian reference (leafRestriction time factor) point) := by
  have hprojection : BoundaryModel.projection (leafInclusion time point) = point := by
    ext index
    exact leafInclusion_succ time point index
  have hreferenceLift : ContDiffAt ℝ ∞ (referenceLeaf reference) (leafInclusion time point) :=
    referenceLeaf_contDiffAt (by simpa only [hprojection] using hreference)
  have hreferenceDet : 0 < (referenceLeaf reference (leafInclusion time point)).det := by
    simpa only [referenceLeaf, Function.comp_apply, hprojection] using hreferencePositive
  have hnormalLift : DifferentiableAt ℝ (timeFunction normalCorrection) (leafInclusion time point) :=
    timeFunction_differentiableAt (by simpa only [leafInclusion_zero] using hnormal)
  have hleafEvolution := referenceLeaf_conformal_evolution
    (by simpa only [hprojection] using hreference) hfactor hevolution
  have hidentity := collar_null_energy_conformal hlapse hcoefficient hnormalLift hmixed hreferenceLift hfactor
    hlapsePositive.ne' hreferenceDet (fun other => hsymmetric (BoundaryModel.projection other)) hleafEvolution
  simpa only [referenceLeaf_restriction] using hidentity

theorem collar_constraint_normal_momentum
    {reference : SurfaceCalculus.MetricField} {lapse coefficient factor : SpatialPoint → ℝ}
    {normalCorrection : ℝ → ℝ} {mixed : LeafCovectorField} {time : ℝ} {point : SurfacePoint}
    (hreference : ContDiffAt ℝ ∞ reference point)
    (hlapse : ContDiffAt ℝ ∞ lapse (leafInclusion time point))
    (hcoefficient : ContDiffAt ℝ ∞ coefficient (leafInclusion time point))
    (hfactor : ContDiffAt ℝ ∞ factor (leafInclusion time point))
    (hnormal : DifferentiableAt ℝ normalCorrection time)
    (hmixed : ContDiffAt ℝ ∞ mixed (leafInclusion time point))
    (hlapsePositive : 0 < lapse (leafInclusion time point)) (hreferencePositive : 0 < (reference point).det)
    (hsymmetric : ∀ other first second, reference other first second = reference other second first)
    (hevolution : partialDerivative 0 factor (leafInclusion time point) =
      -lapse (leafInclusion time point) * coefficient (leafInclusion time point)) :
    let leaf := conformalLeaf (referenceLeaf reference) factor
    let metric := blockMetric lapse leaf
    let tensor := collarTensor lapse coefficient (timeFunction normalCorrection) mixed leaf
    (∑ index, momentumDensity metric tensor (leafInclusion time point) index *
      unitNormal lapse (leafInclusion time point) index) =
      Real.exp (-(2 * factor (leafInclusion time point))) *
        (SurfaceCalculus.covectorDivergence reference (leafRestriction time mixed) point +
          2 * SurfaceCalculus.covectorDerivativePairing reference (leafRestriction time mixed)
            (leafRestriction time lapse) point / lapse (leafInclusion time point)) -
      2 * (partialDerivative 0 coefficient (leafInclusion time point) +
        normalCorrection time * coefficient (leafInclusion time point)) / lapse (leafInclusion time point) := by
  let actual := leafInclusion time point
  let leaf := conformalLeaf (referenceLeaf reference) factor
  have hprojection : BoundaryModel.projection actual = point := by
    ext index
    exact leafInclusion_succ time point index
  have hreferenceLift : ContDiffAt ℝ ∞ (referenceLeaf reference) actual :=
    referenceLeaf_contDiffAt (by simpa only [hprojection] using hreference)
  have hleaf : ContDiffAt ℝ ∞ leaf actual := (contDiffAt_const.mul hfactor).exp.smul hreferenceLift
  have hleafPositive : 0 < (leaf actual).det := conformalLeaf_det_pos _ _ _
    (by simpa only [referenceLeaf, Function.comp_apply, hprojection] using hreferencePositive)
  have hleafSymmetric := fun other => conformalLeaf_symmetric (referenceLeaf reference) factor other
    (hsymmetric (BoundaryModel.projection other))
  have hleafEvolution := conformalLeaf_timeDerivative
    (hreferenceLift.differentiableAt (by simp)) (hfactor.differentiableAt (by simp))
    (referenceLeaf_timeDerivative (by simpa only [hprojection] using hreference.differentiableAt (by simp))) hevolution
  have hnormalLift : DifferentiableAt ℝ (timeFunction normalCorrection) actual :=
    timeFunction_differentiableAt (by simpa only [actual, leafInclusion_zero] using hnormal)
  have hidentity := momentumDensity_collar_unitNormal (hlapse.differentiableAt (by simp))
    (hcoefficient.differentiableAt (by simp)) hnormalLift (hmixed.differentiableAt (by simp))
    (hleaf.differentiableAt (by simp)) hlapsePositive.ne' hleafPositive.ne' hleafSymmetric hleafEvolution
  rw [leafCovectorDivergence_eq_surface (hleaf.differentiableAt (by simp))
      (hmixed.differentiableAt (by simp)), leafLapsePairing_eq_surface (hlapse.differentiableAt (by simp))] at hidentity
  have hleafRestricted : leafRestriction time leaf =
      SurfaceCalculus.conformalMetric reference (leafRestriction time factor) := by
    change SurfaceCalculus.conformalMetric (leafRestriction time (referenceLeaf reference))
      (leafRestriction time factor) = _
    rw [referenceLeaf_restriction]
  erw [hleafRestricted, SurfaceCalculus.conformalMetric_covectorDivergence hreference
      (hfactor.comp point (leafInclusion_contDiff time).contDiffAt)
      ((hmixed.comp point (leafInclusion_contDiff time).contDiffAt).of_le (by simp)) hreferencePositive hsymmetric,
    SurfaceCalculus.covectorDerivativePairing_conformal reference (leafRestriction time factor)
      (leafRestriction time mixed) (leafRestriction time lapse) point hreferencePositive.ne'] at hidentity
  dsimp only [leaf, actual, leafRestriction, Function.comp_apply, timeFunction] at hidentity
  rw [leafInclusion_zero] at hidentity
  calc
    _ = _ := hidentity
    _ = _ := by unfold leafRestriction; ring

theorem collar_constraint_tangential_momentum
    {reference : SurfaceCalculus.MetricField} {lapse coefficient factor : SpatialPoint → ℝ}
    {normalCorrection : ℝ → ℝ} {mixed : LeafCovectorField} {time : ℝ} {point : SurfacePoint}
    (hreference : ContDiffAt ℝ ∞ reference point)
    (hlapse : ContDiffAt ℝ ∞ lapse (leafInclusion time point))
    (hcoefficient : ContDiffAt ℝ ∞ coefficient (leafInclusion time point))
    (hfactor : ContDiffAt ℝ ∞ factor (leafInclusion time point))
    (hnormal : DifferentiableAt ℝ normalCorrection time)
    (hmixed : ContDiffAt ℝ ∞ mixed (leafInclusion time point))
    (hlapsePositive : 0 < lapse (leafInclusion time point)) (hreferencePositive : 0 < (reference point).det)
    (hsymmetric : ∀ other first second, reference other first second = reference other second first)
    (hevolution : partialDerivative 0 factor (leafInclusion time point) =
      -lapse (leafInclusion time point) * coefficient (leafInclusion time point)) (index : Fin 2) :
    let leaf := conformalLeaf (referenceLeaf reference) factor
    momentumDensity (blockMetric lapse leaf) (collarTensor lapse coefficient (timeFunction normalCorrection) mixed leaf)
        (leafInclusion time point) index.succ =
      partialDerivative 0 (fun other => mixed other index) (leafInclusion time point) / lapse (leafInclusion time point) -
        2 * coefficient (leafInclusion time point) * mixed (leafInclusion time point) index -
        2 * partialDerivative index.succ coefficient (leafInclusion time point) := by
  have hprojection : BoundaryModel.projection (leafInclusion time point) = point := by
    ext index
    exact leafInclusion_succ time point index
  have hreferenceLift : ContDiffAt ℝ ∞ (referenceLeaf reference) (leafInclusion time point) :=
    referenceLeaf_contDiffAt (by simpa only [hprojection] using hreference)
  have hleaf : ContDiffAt ℝ ∞ (conformalLeaf (referenceLeaf reference) factor) (leafInclusion time point) :=
    ((contDiffAt_const (c:=(2:ℝ))).mul hfactor).exp.smul hreferenceLift
  have hleafPositive := conformalLeaf_det_pos (referenceLeaf reference) factor (leafInclusion time point)
    (by simpa only [referenceLeaf, Function.comp_apply, hprojection] using hreferencePositive)
  have hnormalLift : DifferentiableAt ℝ (timeFunction normalCorrection) (leafInclusion time point) :=
    timeFunction_differentiableAt (by simpa only [leafInclusion_zero] using hnormal)
  apply momentumDensity_collar_tangent_timeOnlyCorrection (hlapse.differentiableAt (by simp))
    (hcoefficient.differentiableAt (by simp)) hnormalLift (hmixed.differentiableAt (by simp))
    (hleaf.differentiableAt (by simp)) hlapsePositive.ne' hleafPositive.ne'
    (fun other => conformalLeaf_symmetric (referenceLeaf reference) factor other
      (hsymmetric (BoundaryModel.projection other)))
    (conformalLeaf_timeDerivative (hreferenceLift.differentiableAt (by simp))
      (hfactor.differentiableAt (by simp))
      (referenceLeaf_timeDerivative (by simpa only [hprojection] using hreference.differentiableAt (by simp))) hevolution)
    (fun direction => timeFunction_tangentialDerivative
      (by simpa only [leafInclusion_zero] using hnormal) direction) index

end

end JSPPenrose.CollarCoordinates
