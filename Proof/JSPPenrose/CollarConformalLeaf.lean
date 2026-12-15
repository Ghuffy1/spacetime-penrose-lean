module

public import JSPPenrose.CollarBlockConnection
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
The prescribed first leaf derivative follows from the conformal collar
ansatz and f_t = -eta*a, with a time-independent reference leaf metric.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

def conformalLeaf (reference : LeafMetricField) (factor : SpatialPoint → ℝ) : LeafMetricField :=
  fun point => Real.exp (2 * factor point) • reference point

theorem leafPartial_conformalLeaf {reference : LeafMetricField} {factor : SpatialPoint → ℝ}
    {point : SpatialPoint} (hreference : DifferentiableAt ℝ reference point)
    (hfactor : DifferentiableAt ℝ factor point) (index : SpatialIndex) :
    leafPartial index (conformalLeaf reference factor) point =
      Real.exp (2 * factor point) •
        (leafPartial index reference point +
          (2 * partialDerivative index factor point) • reference point) := by
  have hentry (first second : Fin 2) :
      DifferentiableAt ℝ (fun other => reference other first second) point :=
    (SurfaceCalculus.entryMap first second).differentiableAt.comp point hreference
  have hscale : DifferentiableAt ℝ (fun other => Real.exp (2 * factor other)) point :=
    (hfactor.const_mul 2).exp
  have hscaleDerivative : partialDerivative index (fun other => Real.exp (2 * factor other)) point =
      Real.exp (2 * factor point) * (2 * partialDerivative index factor point) := by
    unfold partialDerivative
    rw [fderiv_exp (hfactor.const_mul 2), fderiv_const_mul hfactor]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ext first second
  change partialDerivative index
    (fun other => Real.exp (2 * factor other) * reference other first second) point = _
  rw [partialDerivative_mul hscale (hentry first second), hscaleDerivative]
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, leafPartial]
  ring

theorem conformalLeaf_timeDerivative {reference : LeafMetricField}
    {lapse coefficient factor : SpatialPoint → ℝ} {point : SpatialPoint}
    (hreference : DifferentiableAt ℝ reference point) (hfactor : DifferentiableAt ℝ factor point)
    (hstationary : leafPartial 0 reference point = 0)
    (hevolution : partialDerivative 0 factor point = -lapse point * coefficient point) :
    leafPartial 0 (conformalLeaf reference factor) point =
      (-2 * lapse point * coefficient point) • conformalLeaf reference factor point := by
  rw [leafPartial_conformalLeaf hreference hfactor, hstationary, zero_add, hevolution]
  unfold conformalLeaf
  rw [smul_smul, smul_smul]
  congr 1
  ring

theorem conformalLeaf_det_pos (reference : LeafMetricField) (factor : SpatialPoint → ℝ)
    (point : SpatialPoint) (hreference : 0 < (reference point).det) :
    0 < (conformalLeaf reference factor point).det := by
  rw [conformalLeaf, Matrix.det_smul]
  exact mul_pos (pow_pos (Real.exp_pos _) _) hreference

theorem conformalLeaf_symmetric (reference : LeafMetricField) (factor : SpatialPoint → ℝ)
    (point : SpatialPoint)
    (hreference : ∀ first second, reference point first second = reference point second first) :
    ∀ first second,
      conformalLeaf reference factor point first second = conformalLeaf reference factor point second first := by
  intro first second
  change Real.exp (2 * factor point) * reference point first second =
    Real.exp (2 * factor point) * reference point second first
  rw [hreference]

theorem conformalLeaf_connection_shape {reference : LeafMetricField}
    {lapse coefficient factor : SpatialPoint → ℝ} {point : SpatialPoint}
    (hreference : DifferentiableAt ℝ reference point) (hfactor : DifferentiableAt ℝ factor point)
    (hlapseSmooth : DifferentiableAt ℝ lapse point) (hlapse : lapse point ≠ 0)
    (hleaf : (reference point).det ≠ 0)
    (hreferenceSymmetric : ∀ first second, reference point first second = reference point second first)
    (hstationary : leafPartial 0 reference point = 0)
    (hevolution : partialDerivative 0 factor point = -lapse point * coefficient point)
    (upper index : Fin 2) :
    coordinateChristoffel (blockMetric lapse (conformalLeaf reference factor)) point upper.succ 0 index.succ =
      -lapse point * coefficient point * (if upper = index then 1 else 0) := by
  have hconformal : DifferentiableAt ℝ (conformalLeaf reference factor) point :=
    (hfactor.const_mul 2).exp.smul hreference
  have hdet : (conformalLeaf reference factor point).det ≠ 0 := by
    rw [conformalLeaf, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Real.exp_ne_zero _)) hleaf
  exact coordinateChristoffel_blockMetric_tangent_mixed hlapseSmooth hconformal hlapse hdet
    (conformalLeaf_symmetric reference factor point hreferenceSymmetric)
    (conformalLeaf_timeDerivative hreference hfactor hstationary hevolution) upper index

end

end JSPPenrose.CollarCoordinates
