module

public import JSPPenrose.CovariantHessianCommutation
public import JSPPenrose.WarpedGraphMomentum

/-!
Contraction of the actual covariant derivative of a tensor commutes with
the metric trace. This identifies the remaining Hessian momentum term
with the corresponding contraction of coordinate curvature.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

def coordinateConnectionMatrix (metric : TensorField) (point : SpatialPoint)
    (direction : SpatialIndex) : CovariantTensor :=
  fun output index => coordinateChristoffel metric point output direction index

theorem tensorPartialDerivative_metric_compatibility
    (metric : TensorField) {point : SpatialPoint} (hpositive : (metric point).PosDef)
    (hsymmetric : ∀ first second, (fun other => metric other first second) =
      (fun other => metric other second first)) (direction : SpatialIndex) :
    tensorPartialDerivative direction metric point =
      (coordinateConnectionMatrix metric point direction)ᵀ * metric point +
        metric point * coordinateConnectionMatrix metric point direction := by
  have hfirst (index : SpatialIndex) : (tensorPartialDerivative index metric point).IsSymm := by
    apply Matrix.IsSymm.ext
    intro row column
    exact congrArg (fun field : SpatialPoint → ℝ => partialDerivative index field point)
      (hsymmetric column row)
  ext first second
  have h := CollarCoordinates.metricChristoffelJet_compatibility (metric point)
    (fun index => tensorPartialDerivative index metric point) hpositive.isHermitian.isSymm
    hpositive.det_pos.ne' hfirst direction first second
  change partialDerivative direction (fun other => metric other first second) point -
      (∑ output, coordinateChristoffel metric point output direction first * metric point output second) -
      (∑ output, coordinateChristoffel metric point output direction second * metric point first output) = 0 at h
  have hvalue : partialDerivative direction (fun other => metric other first second) point =
      (∑ output, coordinateChristoffel metric point output direction first * metric point output second) +
      ∑ output, coordinateChristoffel metric point output direction second * metric point first output := by
    linarith only [h]
  simpa only [tensorPartialDerivative, coordinateConnectionMatrix, Matrix.add_apply,
    Matrix.mul_apply, Matrix.transpose_apply, mul_comm] using! hvalue

theorem tensorPartialDerivative_inverse_compatibility
    (metric : TensorField) {point : SpatialPoint}
    (hmetric : ContDiffAt ℝ 1 metric point) (hpositive : (metric point).PosDef)
    (hsymmetric : ∀ first second, (fun other => metric other first second) =
      (fun other => metric other second first)) (direction : SpatialIndex) :
    tensorPartialDerivative direction (fun other => (metric other)⁻¹) point =
      -(coordinateConnectionMatrix metric point direction * (metric point)⁻¹ +
        (metric point)⁻¹ * (coordinateConnectionMatrix metric point direction)ᵀ) := by
  rw [tensorPartialDerivative_inverse_order hmetric hpositive.det_pos.ne' direction,
    tensorPartialDerivative_metric_compatibility metric hpositive hsymmetric direction]
  have hleft := Matrix.nonsing_inv_mul (metric point) (isUnit_iff_ne_zero.mpr hpositive.det_pos.ne')
  have hright := Matrix.mul_nonsing_inv (metric point) (isUnit_iff_ne_zero.mpr hpositive.det_pos.ne')
  rw [mul_add, add_mul]
  have hfirst : (metric point)⁻¹ *
      ((coordinateConnectionMatrix metric point direction)ᵀ * metric point) *
        (metric point)⁻¹ = (metric point)⁻¹ * (coordinateConnectionMatrix metric point direction)ᵀ := by
    simp only [Matrix.mul_assoc, hright, mul_one]
  have hsecond : (metric point)⁻¹ *
      (metric point * coordinateConnectionMatrix metric point direction) *
        (metric point)⁻¹ = coordinateConnectionMatrix metric point direction * (metric point)⁻¹ := by
    rw [← Matrix.mul_assoc (metric point)⁻¹ (metric point), hleft, one_mul]
  rw [hfirst, hsecond, add_comm]

theorem partialDerivative_tensorTrace_covariant
    (metric tensor : TensorField) {point : SpatialPoint}
    (hmetric : ContDiffAt ℝ 1 metric point) (htensor : ContDiffAt ℝ 1 tensor point)
    (hpositive : (metric point).PosDef)
    (hsymmetric : ∀ first second, (fun other => metric other first second) =
      (fun other => metric other second first)) (direction : SpatialIndex) :
    partialDerivative direction (tensorTrace metric tensor) point =
      ∑ first, ∑ second, (metric point)⁻¹ first second *
        coordinateTensorDerivative metric tensor point direction first second := by
  have hinverse := contDiffAt_tensor_inverse_order 1 hmetric hpositive.det_pos.ne'
  have hinverseEntry (first second : SpatialIndex) : DifferentiableAt ℝ (fun y => (metric y)⁻¹ first second) point :=
    ((tensorEntryMap first second).contDiff.contDiffAt.comp point hinverse).differentiableAt one_ne_zero
  have htensorEntry (first second : SpatialIndex) : DifferentiableAt ℝ (fun y => tensor y first second) point :=
    ((tensorEntryMap first second).contDiff.contDiffAt.comp point htensor).differentiableAt one_ne_zero
  have hentry (first second : SpatialIndex) :
      partialDerivative direction (fun other => (metric other)⁻¹ first second) point =
        -((∑ output, coordinateChristoffel metric point first direction output *
              (metric point)⁻¹ output second) +
          ∑ output, (metric point)⁻¹ first output *
            coordinateChristoffel metric point second direction output) := by
    have h := congrArg (fun matrix : CovariantTensor => matrix first second)
      (tensorPartialDerivative_inverse_compatibility metric hmetric hpositive hsymmetric direction)
    simpa only [tensorPartialDerivative, coordinateConnectionMatrix, Matrix.neg_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply] using! h
  unfold tensorTrace
  rw [partialDerivative_doubleSum_mul hinverseEntry htensorEntry direction]
  simp_rw [hentry]
  have hfirst :
      (∑ first, ∑ second, ∑ output, coordinateChristoffel metric point first direction output *
        (metric point)⁻¹ output second * tensor point first second) =
      ∑ first, ∑ second, ∑ output, (metric point)⁻¹ first second *
        coordinateChristoffel metric point output direction first * tensor point output second := by
    calc
      _ = ∑ second, ∑ output, ∑ first,
          coordinateChristoffel metric point first direction output *
            (metric point)⁻¹ output second * tensor point first second := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro second _
        rw [Finset.sum_comm]
      _ = ∑ second, ∑ first, ∑ output, (metric point)⁻¹ first second *
          coordinateChristoffel metric point output direction first * tensor point output second := by
        apply Finset.sum_congr rfl
        intro second _
        apply Finset.sum_congr rfl
        intro first _
        apply Finset.sum_congr rfl
        intro output _
        ring
      _ = _ := Finset.sum_comm
  have hsecond :
      (∑ first, ∑ second, ∑ output, (metric point)⁻¹ first output *
        coordinateChristoffel metric point second direction output * tensor point first second) =
      ∑ first, ∑ second, ∑ output, (metric point)⁻¹ first second *
        coordinateChristoffel metric point output direction second * tensor point first output := by
    apply Finset.sum_congr rfl
    intro first _
    rw [Finset.sum_comm]
  simp only [coordinateTensorDerivative, neg_add_rev, neg_mul, add_mul,
    mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  simp only [mul_assoc] at hfirst hsecond
  rw [hfirst, hsecond]
  ring

theorem momentumDensity_hessian_eq_curvature_contraction
    (metric : TensorField) (scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hmetric : ContDiffAt ℝ 2 metric point) (hscalar : ContDiffAt ℝ 3 scalar point)
    (hpositive : (metric point).PosDef)
    (hsymmetric : ∀ first second, (fun other => metric other first second) =
      (fun other => metric other second first)) (direction : SpatialIndex) :
    momentumDensity metric (coordinateHessian metric scalar) point direction =
      -(∑ first, ∑ second, ∑ output, (metric point)⁻¹ first second *
        coordinateRiemannComponent metric point output first direction second *
          partialDerivative output scalar point) := by
  have hpartial (index : SpatialIndex) : ContDiffAt ℝ 2 (partialDerivative index scalar) point := by
    simpa only [partialDerivative] using!
      (hscalar.fderiv_right (m := 2) (by norm_num)).clm_apply
        (contDiffAt_const (c := spatialDirection index))
  have hconnection (output first second : SpatialIndex) : ContDiffAt ℝ 1
      (fun other => coordinateChristoffel metric other output first second) point :=
    contDiffAt_coordinateChristoffel_order 1 hmetric hpositive.det_pos.ne' output first second
  have hhessian : ContDiffAt ℝ 1 (coordinateHessian metric scalar) point := by
    apply contDiffAt_pi.mpr
    intro first
    apply contDiffAt_pi.mpr
    intro second
    have hsecond : ContDiffAt ℝ 1 (partialDerivative first (partialDerivative second scalar)) point := by
      simpa only [partialDerivative] using!
        ((hpartial second).fderiv_right (m := 1) (by norm_num)).clm_apply
          (contDiffAt_const (c := spatialDirection first))
    apply hsecond.sub
    apply ContDiffAt.sum
    intro output _
    exact (hconnection output first second).mul ((hpartial output).of_le (by norm_num))
  have hsymmetricHessian : ∀ first second,
      (fun other => coordinateHessian metric scalar other first second) =ᶠ[𝓝 point]
        (fun other => coordinateHessian metric scalar other second first) := by
    have hnear := (hscalar.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by norm_num)
    intro first second
    filter_upwards [hnear] with other hother
    have hswap : partialDerivative first (partialDerivative second scalar) other =
        partialDerivative second (partialDerivative first scalar) other := by
      rw [Elliptic.secondPartial_eq_fderiv_fderiv hother,
        Elliptic.secondPartial_eq_fderiv_fderiv hother]
      exact hother.isSymmSndFDerivAt (by norm_num) _ _
    have hgamma (output : SpatialIndex) : coordinateChristoffel metric other output first second =
        coordinateChristoffel metric other output second first := by
      unfold coordinateChristoffel
      congr 1
      apply Finset.sum_congr rfl
      intro contracted _
      rw [hsymmetric contracted second, hsymmetric first contracted, hsymmetric first second]
      ring
    simp only [coordinateHessian, hswap, hgamma]
  have hcovariantSwap (first second : SpatialIndex) :
      coordinateTensorDerivative metric (coordinateHessian metric scalar)
          point first second direction =
        coordinateTensorDerivative metric (coordinateHessian metric scalar)
          point first direction second := by
    have hderivative := congrArg
      (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection first))
      (hsymmetricHessian second direction).fderiv_eq
    have hfirstSum :
        (∑ output, coordinateChristoffel metric point output first second *
          coordinateHessian metric scalar point output direction) =
        ∑ output, coordinateChristoffel metric point output first second *
          coordinateHessian metric scalar point direction output := by
      apply Finset.sum_congr rfl
      intro output _
      rw [(hsymmetricHessian output direction).eq_of_nhds]
    have hsecondSum :
        (∑ output, coordinateChristoffel metric point output first direction *
          coordinateHessian metric scalar point second output) =
        ∑ output, coordinateChristoffel metric point output first direction *
          coordinateHessian metric scalar point output second := by
      apply Finset.sum_congr rfl
      intro output _
      rw [(hsymmetricHessian second output).eq_of_nhds]
    unfold coordinateTensorDerivative
    change partialDerivative first (fun other => coordinateHessian metric scalar other second direction) point =
      partialDerivative first (fun other => coordinateHessian metric scalar other direction second) point at hderivative
    rw [hderivative]
    rw [hfirstSum, hsecondSum]
    ring
  unfold momentumDensity
  rw [partialDerivative_tensorTrace_covariant metric (coordinateHessian metric scalar)
    (hmetric.of_le (by norm_num)) hhessian hpositive hsymmetric direction]
  change (∑ first, ∑ second, (metric point)⁻¹ first second *
    coordinateTensorDerivative metric (coordinateHessian metric scalar) point first second direction) - _ = _
  simp_rw [hcovariantSwap]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  simp_rw [coordinateTensorDerivative_hessian_commute metric scalar hsymmetric
    (fun output first second => (hconnection output first second).differentiableAt one_ne_zero)
    hscalar]
  simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, mul_assoc]

end

end JSPPenrose
