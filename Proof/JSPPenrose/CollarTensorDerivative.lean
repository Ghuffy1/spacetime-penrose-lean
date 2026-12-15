module

public import JSPPenrose.CollarMomentumAlgebra
public import JSPPenrose.CurvatureDivergence
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
Actual derivatives of the collar tensor and its trace. These identify
the first jets used in the finite momentum contraction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Filter Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

theorem collar_partialDerivative_add {first second : SpatialPoint → ℝ}
    {point : SpatialPoint} (hfirst : DifferentiableAt ℝ first point)
    (hsecond : DifferentiableAt ℝ second point) (index : SpatialIndex) :
    partialDerivative index (fun other => first other + second other) point =
      partialDerivative index first point + partialDerivative index second point :=
  congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection index))
    (fderiv_fun_add hfirst hsecond)

theorem partialDerivative_collarTensor {lapse coefficient normalCorrection : SpatialPoint → ℝ}
    {mixed : LeafCovectorField} {leaf : LeafMetricField} {point : SpatialPoint}
    (hlapse : DifferentiableAt ℝ lapse point) (hcoefficient : DifferentiableAt ℝ coefficient point)
    (hnormal : DifferentiableAt ℝ normalCorrection point) (hmixed : DifferentiableAt ℝ mixed point)
    (hleaf : DifferentiableAt ℝ leaf point) (direction first second : SpatialIndex) :
    partialDerivative direction
      (fun other => collarTensor lapse coefficient normalCorrection mixed leaf other first second) point =
      collarTensorDerivativeJet (lapse point) (coefficient point) (normalCorrection point) (mixed point)
        (leaf point) (fun index => partialDerivative index lapse point)
        (fun index => partialDerivative index coefficient point)
        (fun index => partialDerivative index normalCorrection point)
        (fun index leafIndex => partialDerivative index (fun other => mixed other leafIndex) point)
        (fun index => leafPartial index leaf point) direction first second := by
  have hleafEntry (row column : Fin 2) : DifferentiableAt ℝ (fun other => leaf other row column) point :=
    (SurfaceCalculus.entryMap row column).differentiableAt.comp point hleaf
  have hmixedEntry (index : Fin 2) : DifferentiableAt ℝ (fun other => mixed other index) point :=
    (ContinuousLinearMap.proj index : (Fin 2 → ℝ) →L[ℝ] ℝ).differentiableAt.comp point hmixed
  have hsquare : DifferentiableAt ℝ (fun other => lapse other ^ 2) point := hlapse.pow 2
  have hsquareDerivative : partialDerivative direction (fun other => lapse other ^ 2) point =
      2 * lapse point * partialDerivative direction lapse point := by
    simp only [pow_two]
    rw [partialDerivative_mul hlapse hlapse]
    ring
  refine Fin.cases ?_ (fun first => ?_) first
  · refine Fin.cases ?_ (fun second => ?_) second
    · change partialDerivative direction (fun other => lapse other ^ 2 * coefficient other +
          lapse other * normalCorrection other) point = _
      have hnormalEntry := collar_partialDerivative_add (hsquare.mul hcoefficient) (hlapse.mul hnormal) direction
      change partialDerivative direction
          (fun other => lapse other ^ 2 * coefficient other + lapse other * normalCorrection other) point =
        partialDerivative direction (fun other => lapse other ^ 2 * coefficient other) point +
          partialDerivative direction (fun other => lapse other * normalCorrection other) point
        at hnormalEntry
      rw [partialDerivative_mul hsquare hcoefficient, partialDerivative_mul hlapse hnormal,
        hsquareDerivative] at hnormalEntry
      change partialDerivative direction
          (fun other => lapse other ^ 2 * coefficient other + lapse other * normalCorrection other) point =
        2 * lapse point * partialDerivative direction lapse point * coefficient point +
          lapse point ^ 2 * partialDerivative direction coefficient point +
          partialDerivative direction lapse point * normalCorrection point +
          lapse point * partialDerivative direction normalCorrection point
      simpa only [add_assoc] using hnormalEntry
    · change partialDerivative direction (fun other => lapse other * mixed other second) point = _
      exact partialDerivative_mul hlapse (hmixedEntry second) direction
  · refine Fin.cases ?_ (fun second => ?_) second
    · change partialDerivative direction (fun other => lapse other * mixed other first) point = _
      exact partialDerivative_mul hlapse (hmixedEntry first) direction
    · change partialDerivative direction (fun other => coefficient other * leaf other first second) point = _
      exact partialDerivative_mul hcoefficient (hleafEntry first second) direction

theorem collarTensor_trace_eventuallyEq
    {lapse coefficient normalCorrection : SpatialPoint → ℝ} {mixed : LeafCovectorField}
    {leaf : LeafMetricField} {point : SpatialPoint}
    (hlapse : ContinuousAt lapse point) (hleaf : ContinuousAt leaf point)
    (hlapseNonzero : lapse point ≠ 0) (hleafNonzero : (leaf point).det ≠ 0)
    (hsymmetric : ∀ other first second, leaf other first second = leaf other second first) :
    tensorTrace (blockMetric lapse leaf) (collarTensor lapse coefficient normalCorrection mixed leaf)
      =ᶠ[𝓝 point] (fun other => 3 * coefficient other + normalCorrection other / lapse other) := by
  have hdet : ContinuousAt (fun other => (leaf other).det) point := by
    have hentry (row column : Fin 2) :
        ContinuousAt (fun other => leaf other row column) point := by
      simpa +instances only [SurfaceCalculus.entryMap, Function.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] using!
        (SurfaceCalculus.entryMap row column).continuous.continuousAt.comp hleaf
    simpa only [Matrix.det_fin_two, Pi.mul_apply, Pi.sub_apply] using!
      ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
  filter_upwards [hlapse.eventually_ne hlapseNonzero, hdet.eventually_ne hleafNonzero]
    with other hlapseOther hleafOther
  exact collarTensor_trace lapse coefficient normalCorrection mixed leaf other
    hlapseOther hleafOther (hsymmetric other)

theorem partialDerivative_collarTensor_trace
    {lapse coefficient normalCorrection : SpatialPoint → ℝ} {mixed : LeafCovectorField}
    {leaf : LeafMetricField} {point : SpatialPoint}
    (hlapse : DifferentiableAt ℝ lapse point) (hcoefficient : DifferentiableAt ℝ coefficient point)
    (hnormal : DifferentiableAt ℝ normalCorrection point) (hleaf : DifferentiableAt ℝ leaf point)
    (hlapseNonzero : lapse point ≠ 0) (hleafNonzero : (leaf point).det ≠ 0)
    (hsymmetric : ∀ other first second, leaf other first second = leaf other second first)
    (direction : SpatialIndex) :
    partialDerivative direction
      (tensorTrace (blockMetric lapse leaf) (collarTensor lapse coefficient normalCorrection mixed leaf)) point =
      collarTraceDerivativeJet (lapse point) (normalCorrection point)
        (fun index => partialDerivative index lapse point)
        (fun index => partialDerivative index coefficient point)
        (fun index => partialDerivative index normalCorrection point) direction := by
  have hequal := collarTensor_trace_eventuallyEq hlapse.continuousAt hleaf.continuousAt
    hlapseNonzero hleafNonzero hsymmetric (coefficient := coefficient)
    (normalCorrection := normalCorrection) (mixed := mixed)
  have hderivative := congrArg
    (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection direction))
    (hequal.fderiv_eq (𝕜 := ℝ))
  change partialDerivative direction
      (tensorTrace (blockMetric lapse leaf) (collarTensor lapse coefficient normalCorrection mixed leaf)) point =
    partialDerivative direction (fun other => 3 * coefficient other + normalCorrection other / lapse other)
      point at hderivative
  have hinverse := ((hasDerivAt_inv hlapseNonzero).comp_hasFDerivAt point hlapse.hasFDerivAt).fderiv
  have hinverseValue := congrArg
    (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection direction)) hinverse
  change partialDerivative direction (fun other => (lapse other)⁻¹) point =
    -((lapse point) ^ 2)⁻¹ * partialDerivative direction lapse point at hinverseValue
  have hinverseDifferentiable : DifferentiableAt ℝ (fun other => (lapse other)⁻¹) point := by
    simpa only [Pi.inv_apply] using! hlapse.inv hlapseNonzero
  have hquotientValue : partialDerivative direction (fun other => normalCorrection other / lapse other) point =
      partialDerivative direction normalCorrection point * (lapse point)⁻¹ +
        normalCorrection point * (-((lapse point) ^ 2)⁻¹ * partialDerivative direction lapse point) := by
    simp only [div_eq_mul_inv]
    rw [partialDerivative_mul (f := normalCorrection)
      (g := fun other => (lapse other)⁻¹) hnormal hinverseDifferentiable, hinverseValue]
  rw [collar_partialDerivative_add
    (first := fun other => 3 * coefficient other)
    (second := fun other => normalCorrection other / lapse other)
    (hcoefficient.const_mul 3)
    (by simpa only [div_eq_mul_inv, Pi.mul_apply] using!
      hnormal.mul hinverseDifferentiable) direction] at hderivative
  have hconstant : partialDerivative direction (fun other => 3 * coefficient other) point =
      3 * partialDerivative direction coefficient point := by
    exact congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection direction))
      (fderiv_const_mul hcoefficient 3)
  rw [hconstant, hquotientValue] at hderivative
  rw [hderivative]
  unfold collarTraceDerivativeJet
  field_simp [hlapseNonzero] <;> ring

end

end JSPPenrose.CollarCoordinates
