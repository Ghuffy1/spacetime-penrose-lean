import JSPPenrose.FullMetricProfileExtension

/-!
Matching smooth full metrics have an actual smooth normal divided difference.
It is symmetric, and its seam value is the difference of normal derivatives.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Matrix Set
open scoped ContDiff Topology Matrix.Norms.Elementwise

def fullMetricQuotient (reference joined : TensorField) : TensorField :=
  gaussianSpatialDividedDifference (fun point => joined point - reference point)

theorem fullMetricQuotient_contDiff (reference joined : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hjoined : ContDiff ℝ ∞ joined) :
    ContDiff ℝ ∞ (fullMetricQuotient reference joined) :=
  gaussianSpatialDividedDifference_contDiff _ (hjoined.sub hreference)

theorem fullMetricQuotient_identity (reference joined : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hjoined : ContDiff ℝ ∞ joined)
    (hmatch : ∀ point, joined (leafInclusion 0 point) = reference (leafInclusion 0 point))
    (point : SpatialPoint) :
    joined point = reference point + (point 0) • fullMetricQuotient reference joined point := by
  have hzero : ∀ point, joined (leafInclusion 0 point) - reference (leafInclusion 0 point) = 0 := by
    intro point
    rw [hmatch point, sub_self]
  have hidentity := gaussianSpatialDividedDifference_identity
    (fun point => joined point - reference point) (hjoined.sub hreference) hzero point
  change (point 0) • fullMetricQuotient reference joined point = joined point - reference point at hidentity
  rw [hidentity]
  abel

theorem full_metric_normal_deriv (leaf : TensorField) (hleaf : ContDiff ℝ ∞ leaf)
    (point : SurfacePoint) :
    deriv (fun time => leaf (leafInclusion time point)) 0 = tensorPartialDerivative 0 leaf (leafInclusion 0 point) := by
  have hpath : HasDerivAt (fun time => leafInclusion time point) (spatialDirection 0) 0 := by
    simpa only [leafInclusion, one_smul] using!
      ((hasDerivAt_id (0 : ℝ)).smul_const (spatialDirection 0)).const_add (BoundaryModel.inclusion point)
  have hchain := (hleaf.differentiable (by simp) (leafInclusion 0 point)).hasFDerivAt.comp_hasDerivAt 0 hpath
  erw [hchain.deriv]
  ext row column
  unfold tensorPartialDerivative partialDerivative
  rw [fderiv_apply (differentiableAt_pi.mp (hleaf.differentiable (by simp) _) row) column,
    fderiv_apply (hleaf.differentiable (by simp) _) row]
  rfl

theorem fullMetricQuotient_seam (reference joined : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hjoined : ContDiff ℝ ∞ joined)
    (point : SurfacePoint) :
    fullMetricQuotient reference joined (leafInclusion 0 point) =
      tensorPartialDerivative 0 joined (leafInclusion 0 point) - tensorPartialDerivative 0 reference (leafInclusion 0 point) := by
  rw [fullMetricQuotient, gaussianSpatialDividedDifference_seam]
  have hreferenceTime : ContDiff ℝ ∞ (fun time => reference (leafInclusion time point)) :=
    hreference.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hjoinedTime : ContDiff ℝ ∞ (fun time => joined (leafInclusion time point)) :=
    hjoined.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  erw [deriv_sub (hjoinedTime.differentiable (by simp) 0) (hreferenceTime.differentiable (by simp) 0),
    full_metric_normal_deriv joined hjoined point, full_metric_normal_deriv reference hreference point]

theorem fullMetricQuotient_symmetric (reference joined : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hjoined : ContDiff ℝ ∞ joined)
    (hmatch : ∀ point, joined (leafInclusion 0 point) = reference (leafInclusion 0 point))
    (hreferenceSymmetric : ∀ point first second, reference point first second = reference point second first)
    (hjoinedSymmetric : ∀ point first second, joined point first second = joined point second first)
    (point : SpatialPoint) (first second : SpatialIndex) :
    fullMetricQuotient reference joined point first second =
      fullMetricQuotient reference joined point second first := by
  by_cases hzero : point 0 = 0
  · have hpoint : point = leafInclusion 0 (BoundaryModel.projection point) := by
      have h := gaussianCoordinates_inverse point
      rw [hzero] at h
      exact h.symm
    rw [hpoint, fullMetricQuotient_seam reference joined hreference hjoined]
    simp only [Matrix.sub_apply, tensorPartialDerivative]
    rw [show (fun other => joined other first second) = (fun other => joined other second first)
      from funext (fun other => hjoinedSymmetric other first second)]
    rw [show (fun other => reference other first second) = (fun other => reference other second first)
      from funext (fun other => hreferenceSymmetric other first second)]
  · have hidentity := fullMetricQuotient_identity reference joined hreference hjoined hmatch point
    have hfirst := congrArg (fun matrix : CovariantTensor => matrix first second) hidentity
    have hsecond := congrArg (fun matrix : CovariantTensor => matrix second first) hidentity
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hfirst hsecond
    rw [hreferenceSymmetric point first second, hjoinedSymmetric point first second] at hfirst
    exact mul_left_cancel₀ hzero (by linarith only [hfirst, hsecond])

end

end JSPPenrose.CollarCoordinates
