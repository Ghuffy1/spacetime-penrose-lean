import JSPPenrose.CollarNullEnergy
import JSPPenrose.CollarLeafRestriction
import JSPPenrose.CollarConformalLeaf
import JSPPenrose.SurfaceCovectorOperator

/-!
The actual collar null-energy density in the original leaf metric,
including precisely the conformal factor Laplacian correction.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Filter Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

theorem leafDriftOperator_eq_surface {leaf : LeafMetricField} {mixed : LeafCovectorField}
    {function : SpatialPoint → ℝ} {time : ℝ} {point : SurfacePoint}
    (hleaf : ContDiffAt ℝ ∞ leaf (leafInclusion time point))
    (hmixed : DifferentiableAt ℝ mixed (leafInclusion time point))
    (hfunction : ContDiffAt ℝ ∞ function (leafInclusion time point))
    (hdet : (leaf (leafInclusion time point)).det ≠ 0)
    (hsymmetric : ∀ other first second, leaf other first second = leaf other second first) :
    leafDriftOperator leaf mixed function (leafInclusion time point) =
      SurfaceCalculus.covectorOperator (leafRestriction time leaf) (leafRestriction time mixed)
        (leafRestriction time function) point := by
  unfold leafDriftOperator SurfaceCalculus.covectorOperator
  rw [leafLaplacian_eq_surface (hleaf.differentiableAt (by simp)) hfunction,
    leafScalarCurvature_eq_surface hleaf hdet hsymmetric,
    leafCovectorDivergence_eq_surface (hleaf.differentiableAt (by simp)) hmixed]
  unfold leafLapsePairing leafCovectorNormSq SurfaceCalculus.covectorDerivativePairing
    SurfaceCalculus.covectorNormSq
  simp_rw [partialDerivative_leafRestriction (hfunction.differentiableAt (by simp))]
  rfl

theorem collar_null_energy_conformal
    {lapse coefficient normalCorrection factor : SpatialPoint → ℝ}
    {mixed : LeafCovectorField} {reference : LeafMetricField} {time : ℝ} {point : SurfacePoint}
    (hlapse : ContDiffAt ℝ ∞ lapse (leafInclusion time point))
    (hcoefficient : ContDiffAt ℝ ∞ coefficient (leafInclusion time point))
    (hnormal : DifferentiableAt ℝ normalCorrection (leafInclusion time point))
    (hmixed : ContDiffAt ℝ ∞ mixed (leafInclusion time point))
    (hreference : ContDiffAt ℝ ∞ reference (leafInclusion time point))
    (hfactor : ContDiffAt ℝ ∞ factor (leafInclusion time point))
    (hlapseNonzero : lapse (leafInclusion time point) ≠ 0)
    (hreferencePositive : 0 < (reference (leafInclusion time point)).det)
    (hsymmetric : ∀ other first second, reference other first second = reference other second first)
    (hevolution : ∀ᶠ other in 𝓝 (leafInclusion time point),
      leafPartial 0 (conformalLeaf reference factor) other =
        (-2 * lapse other * coefficient other) • conformalLeaf reference factor other) :
    let metric := blockMetric lapse (conformalLeaf reference factor)
    let tensor := collarTensor lapse coefficient normalCorrection mixed (conformalLeaf reference factor)
    energyDensity metric tensor (leafInclusion time point) +
      (∑ index, momentumDensity metric tensor (leafInclusion time point) index *
        unitNormal lapse (leafInclusion time point) index) =
      Real.exp (-(2 * factor (leafInclusion time point))) *
        (SurfaceCalculus.covectorOperator (leafRestriction time reference) (leafRestriction time mixed)
            (leafRestriction time lapse) point / lapse (leafInclusion time point) -
          SurfaceCalculus.coordinateLaplacian (leafRestriction time reference) (leafRestriction time factor) point) := by
  dsimp only
  have hleaf : ContDiffAt ℝ ∞ (conformalLeaf reference factor) (leafInclusion time point) :=
    (contDiffAt_const.mul hfactor).exp.smul hreference
  have hleafPositive := conformalLeaf_det_pos reference factor (leafInclusion time point) hreferencePositive
  have hleafSymmetric := fun other => conformalLeaf_symmetric reference factor other (hsymmetric other)
  rw [collar_null_energy hlapse hcoefficient hnormal (hmixed.differentiableAt (by simp)) hleaf
    hlapseNonzero hleafPositive.ne' hleafSymmetric hevolution,
    leafDriftOperator_eq_surface hleaf (hmixed.differentiableAt (by simp)) hlapse hleafPositive.ne' hleafSymmetric]
  have hreferenceRestricted : ContDiffAt ℝ ∞ (leafRestriction time reference) point :=
    hreference.comp point (leafInclusion_contDiff time).contDiffAt
  have hfactorRestricted : ContDiffAt ℝ ∞ (leafRestriction time factor) point :=
    hfactor.comp point (leafInclusion_contDiff time).contDiffAt
  have hlapseRestricted : ContDiffAt ℝ ∞ (leafRestriction time lapse) point :=
    hlapse.comp point (leafInclusion_contDiff time).contDiffAt
  have hmixedRestricted : ContDiffAt ℝ ∞ (leafRestriction time mixed) point :=
    hmixed.comp point (leafInclusion_contDiff time).contDiffAt
  have hmetric : leafRestriction time (conformalLeaf reference factor) =
      SurfaceCalculus.conformalMetric (leafRestriction time reference) (leafRestriction time factor) := rfl
  rw [hmetric, SurfaceCalculus.covectorOperator_conformal hreferenceRestricted hfactorRestricted
    (hlapseRestricted.of_le (by simp)) (hmixedRestricted.of_le (by simp)) hreferencePositive
    (fun other => hsymmetric (leafInclusion time other))]
  change (Real.exp (-(2 * factor (leafInclusion time point))) *
      (SurfaceCalculus.covectorOperator (leafRestriction time reference) (leafRestriction time mixed)
          (leafRestriction time lapse) point - lapse (leafInclusion time point) *
        SurfaceCalculus.coordinateLaplacian (leafRestriction time reference) (leafRestriction time factor) point)) /
      lapse (leafInclusion time point) = _
  field_simp [hlapseNonzero]

end

end JSPPenrose.CollarCoordinates
