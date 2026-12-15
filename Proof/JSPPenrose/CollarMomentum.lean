module

public import JSPPenrose.CollarTensorDerivative

/-!
The actual normal and tangential momentum components of the collar
metric and tensor, obtained from the coordinate constraint definition.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

def leafCovectorDivergence (leaf : LeafMetricField) (mixed : LeafCovectorField) (point : SpatialPoint) : ℝ :=
  ∑ first, ∑ second, (leaf point)⁻¹ first second *
    (partialDerivative first.succ (fun other => mixed other second) point -
      ∑ upper, leafChristoffel leaf point upper first second * mixed point upper)

def leafLapsePairing (lapse : SpatialPoint → ℝ) (leaf : LeafMetricField)
    (mixed : LeafCovectorField) (point : SpatialPoint) : ℝ :=
  ∑ first, ∑ second, (leaf point)⁻¹ first second *
    partialDerivative first.succ lapse point * mixed point second

theorem momentumDensity_collar_eq_jet
    {lapse coefficient normalCorrection : SpatialPoint → ℝ} {mixed : LeafCovectorField}
    {leaf : LeafMetricField} {point : SpatialPoint}
    (hlapse : DifferentiableAt ℝ lapse point) (hcoefficient : DifferentiableAt ℝ coefficient point)
    (hnormal : DifferentiableAt ℝ normalCorrection point) (hmixed : DifferentiableAt ℝ mixed point)
    (hleaf : DifferentiableAt ℝ leaf point)
    (hlapseNonzero : lapse point ≠ 0) (hleafNonzero : (leaf point).det ≠ 0)
    (hsymmetric : ∀ other first second, leaf other first second = leaf other second first)
    (index : SpatialIndex) :
    momentumDensity (blockMetric lapse leaf) (collarTensor lapse coefficient normalCorrection mixed leaf) point index =
      collarMomentumJet (lapse point) (coefficient point) (normalCorrection point) (mixed point) (leaf point)
        (fun direction => partialDerivative direction lapse point)
        (fun direction => partialDerivative direction coefficient point)
        (fun direction => partialDerivative direction normalCorrection point)
        (fun direction leafIndex => partialDerivative direction (fun other => mixed other leafIndex) point)
        (fun direction => leafPartial direction leaf point) index := by
  unfold momentumDensity tensorDivergence collarMomentumJet
  rw [partialDerivative_collarTensor_trace hlapse hcoefficient hnormal hleaf
    hlapseNonzero hleafNonzero hsymmetric, blockMetric_inverse lapse leaf point hlapseNonzero hleafNonzero]
  simp_rw [partialDerivative_collarTensor hlapse hcoefficient hnormal hmixed hleaf,
    coordinateChristoffel_blockMetric hlapse hleaf hlapseNonzero hleafNonzero]
  rfl

theorem momentumDensity_collar_normal
    {lapse coefficient normalCorrection : SpatialPoint → ℝ} {mixed : LeafCovectorField}
    {leaf : LeafMetricField} {point : SpatialPoint}
    (hlapse : DifferentiableAt ℝ lapse point) (hcoefficient : DifferentiableAt ℝ coefficient point)
    (hnormal : DifferentiableAt ℝ normalCorrection point) (hmixed : DifferentiableAt ℝ mixed point)
    (hleaf : DifferentiableAt ℝ leaf point)
    (hlapseNonzero : lapse point ≠ 0) (hleafNonzero : (leaf point).det ≠ 0)
    (hsymmetric : ∀ other first second, leaf other first second = leaf other second first)
    (hevolution : leafPartial 0 leaf point = (-2 * lapse point * coefficient point) • leaf point) :
    momentumDensity (blockMetric lapse leaf) (collarTensor lapse coefficient normalCorrection mixed leaf) point 0 =
      lapse point * leafCovectorDivergence leaf mixed point + 2 * leafLapsePairing lapse leaf mixed point -
        2 * (partialDerivative 0 coefficient point + normalCorrection point * coefficient point) := by
  rw [momentumDensity_collar_eq_jet hlapse hcoefficient hnormal hmixed hleaf
    hlapseNonzero hleafNonzero hsymmetric]
  have hderivative (direction : SpatialIndex) (first second : Fin 2) :
      leafPartial direction leaf point first second = leafPartial direction leaf point second first := by
    unfold leafPartial
    rw [show (fun other => leaf other first second) = (fun other => leaf other second first) from
      funext (fun other => hsymmetric other first second)]
  exact collarMomentumJet_normal _ _ _ _ _ _ _ _ _ _ hlapseNonzero hleafNonzero
    (hsymmetric point) hderivative hevolution

theorem momentumDensity_collar_unitNormal
    {lapse coefficient normalCorrection : SpatialPoint → ℝ} {mixed : LeafCovectorField}
    {leaf : LeafMetricField} {point : SpatialPoint}
    (hlapse : DifferentiableAt ℝ lapse point) (hcoefficient : DifferentiableAt ℝ coefficient point)
    (hnormal : DifferentiableAt ℝ normalCorrection point) (hmixed : DifferentiableAt ℝ mixed point)
    (hleaf : DifferentiableAt ℝ leaf point)
    (hlapseNonzero : lapse point ≠ 0) (hleafNonzero : (leaf point).det ≠ 0)
    (hsymmetric : ∀ other first second, leaf other first second = leaf other second first)
    (hevolution : leafPartial 0 leaf point = (-2 * lapse point * coefficient point) • leaf point) :
    (∑ index, momentumDensity (blockMetric lapse leaf)
      (collarTensor lapse coefficient normalCorrection mixed leaf) point index * unitNormal lapse point index) =
      leafCovectorDivergence leaf mixed point + 2 * leafLapsePairing lapse leaf mixed point / lapse point -
        2 * (partialDerivative 0 coefficient point + normalCorrection point * coefficient point) / lapse point := by
  simp only [unitNormal, PiLp.toLp_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    mul_zero, Finset.sum_const_zero, add_zero]
  rw [momentumDensity_collar_normal hlapse hcoefficient hnormal hmixed hleaf
    hlapseNonzero hleafNonzero hsymmetric hevolution]
  field_simp [hlapseNonzero] <;> ring

theorem momentumDensity_collar_tangent
    {lapse coefficient normalCorrection : SpatialPoint → ℝ} {mixed : LeafCovectorField}
    {leaf : LeafMetricField} {point : SpatialPoint}
    (hlapse : DifferentiableAt ℝ lapse point) (hcoefficient : DifferentiableAt ℝ coefficient point)
    (hnormal : DifferentiableAt ℝ normalCorrection point) (hmixed : DifferentiableAt ℝ mixed point)
    (hleaf : DifferentiableAt ℝ leaf point)
    (hlapseNonzero : lapse point ≠ 0) (hleafNonzero : (leaf point).det ≠ 0)
    (hsymmetric : ∀ other first second, leaf other first second = leaf other second first)
    (hevolution : leafPartial 0 leaf point = (-2 * lapse point * coefficient point) • leaf point)
    (index : Fin 2) :
    momentumDensity (blockMetric lapse leaf) (collarTensor lapse coefficient normalCorrection mixed leaf) point index.succ =
      partialDerivative 0 (fun other => mixed other index) point / lapse point -
        2 * coefficient point * mixed point index - 2 * partialDerivative index.succ coefficient point -
        partialDerivative index.succ normalCorrection point / lapse point := by
  rw [momentumDensity_collar_eq_jet hlapse hcoefficient hnormal hmixed hleaf
    hlapseNonzero hleafNonzero hsymmetric]
  have hderivative (direction : SpatialIndex) (first second : Fin 2) :
      leafPartial direction leaf point first second = leafPartial direction leaf point second first := by
    unfold leafPartial
    rw [show (fun other => leaf other first second) = (fun other => leaf other second first) from
      funext (fun other => hsymmetric other first second)]
  exact collarMomentumJet_tangent _ _ _ _ _ _ _ _ _ _ hlapseNonzero hleafNonzero
    (hsymmetric point) hderivative hevolution index

theorem momentumDensity_collar_tangent_timeOnlyCorrection
    {lapse coefficient normalCorrection : SpatialPoint → ℝ} {mixed : LeafCovectorField}
    {leaf : LeafMetricField} {point : SpatialPoint}
    (hlapse : DifferentiableAt ℝ lapse point) (hcoefficient : DifferentiableAt ℝ coefficient point)
    (hnormal : DifferentiableAt ℝ normalCorrection point) (hmixed : DifferentiableAt ℝ mixed point)
    (hleaf : DifferentiableAt ℝ leaf point)
    (hlapseNonzero : lapse point ≠ 0) (hleafNonzero : (leaf point).det ≠ 0)
    (hsymmetric : ∀ other first second, leaf other first second = leaf other second first)
    (hevolution : leafPartial 0 leaf point = (-2 * lapse point * coefficient point) • leaf point)
    (hnormalTangential : ∀ index : Fin 2, partialDerivative index.succ normalCorrection point = 0)
    (index : Fin 2) :
    momentumDensity (blockMetric lapse leaf) (collarTensor lapse coefficient normalCorrection mixed leaf) point index.succ =
      partialDerivative 0 (fun other => mixed other index) point / lapse point -
        2 * coefficient point * mixed point index - 2 * partialDerivative index.succ coefficient point := by
  rw [momentumDensity_collar_tangent hlapse hcoefficient hnormal hmixed hleaf
    hlapseNonzero hleafNonzero hsymmetric hevolution index, hnormalTangential, zero_div, sub_zero]

end

end JSPPenrose.CollarCoordinates
