module

public import JSPPenrose.CoordinateLaplacian
public import JSPPenrose.ConnectionDecay

/-!
Finite-order regularity of actual coordinate metric inverses, Christoffel
symbols and raised gradients. These results retain the specified order.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

theorem contDiffAt_tensor_det_order (order : ℕ) {field : TensorField} {point : SpatialPoint}
    (hfield : ∀ row column, ContDiffAt ℝ order (fun other => field other row column) point) :
    ContDiffAt ℝ order (fun other => (field other).det) point := by
  classical
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun permutation _ =>
    contDiffAt_const.mul (contDiffAt_prod fun index _ => hfield (permutation index) index)

theorem contDiffAt_tensor_adjugate_entry_order (order : ℕ)
    {field : TensorField} {point : SpatialPoint}
    (hfield : ∀ row column, ContDiffAt ℝ order (fun other => field other row column) point)
    (row column : SpatialIndex) :
    ContDiffAt ℝ order (fun other => (field other).adjugate row column) point := by
  simp only [Matrix.adjugate_apply]
  apply contDiffAt_tensor_det_order order
    (field := fun other => (field other).updateRow column (Pi.single row (1 : ℝ)))
  intro first second
  by_cases hrow : first = column
  · subst first
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simpa only [Matrix.updateRow_ne hrow] using hfield first second

theorem contDiffAt_tensor_inverse_order (order : ℕ) {field : TensorField} {point : SpatialPoint}
    (hfield : ContDiffAt ℝ order field point) (hdet : (field point).det ≠ 0) :
    ContDiffAt ℝ order (fun other => (field other)⁻¹) point := by
  have hentry (row column : SpatialIndex) :
      ContDiffAt ℝ order (fun other => field other row column) point :=
    (tensorEntryMap row column).contDiff.contDiffAt.comp point hfield
  apply contDiffAt_pi.mpr
  intro row
  apply contDiffAt_pi.mpr
  intro column
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact ((contDiffAt_tensor_det_order order hentry).inv hdet).mul
    (contDiffAt_tensor_adjugate_entry_order order hentry row column)

theorem tensorPartialDerivative_inverse_of_differentiable
    {field : TensorField} {point : SpatialPoint}
    (hfield : DifferentiableAt ℝ field point)
    (hinverse : DifferentiableAt ℝ (fun other => (field other)⁻¹) point)
    (hdetContinuous : ContinuousAt (fun other => (field other).det) point)
    (hdet : (field point).det ≠ 0) (direction : SpatialIndex) :
    tensorPartialDerivative direction (fun other => (field other)⁻¹) point =
      -((field point)⁻¹ * tensorPartialDerivative direction field point * (field point)⁻¹) := by
  have hnonzero : ∀ᶠ other in 𝓝 point, (field other).det ≠ 0 :=
    hdetContinuous.eventually (isOpen_compl_singleton.mem_nhds hdet)
  have hzero : tensorPartialDerivative direction (fun other => (field other)⁻¹ * field other) point = 0 := by
    ext row column
    have hequal : (fun other => ((field other)⁻¹ * field other) row column) =ᶠ[𝓝 point]
        (fun _ => (1 : CovariantTensor) row column) :=
      hnonzero.mono fun other hother =>
        congrArg (fun matrix : CovariantTensor => matrix row column)
          (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hother))
    have hderivative := congrArg
      (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection direction)) hequal.fderiv_eq
    simpa [tensorPartialDerivative, partialDerivative] using hderivative
  rw [tensorPartialDerivative_mul hinverse hfield] at hzero
  have hproduct := congrArg (fun matrix : CovariantTensor => matrix * (field point)⁻¹) hzero
  rw [add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
    mul_one, zero_mul] at hproduct
  exact eq_neg_of_add_eq_zero_left hproduct

theorem tensorPartialDerivative_inverse_order {field : TensorField} {point : SpatialPoint}
    (hfield : ContDiffAt ℝ 1 field point) (hdet : (field point).det ≠ 0)
    (direction : SpatialIndex) :
    tensorPartialDerivative direction (fun other => (field other)⁻¹) point =
      -((field point)⁻¹ * tensorPartialDerivative direction field point * (field point)⁻¹) := by
  apply tensorPartialDerivative_inverse_of_differentiable
    (hfield.differentiableAt one_ne_zero)
    ((contDiffAt_tensor_inverse_order 1 hfield hdet).differentiableAt one_ne_zero)
  · exact (contDiffAt_tensor_det_order 1 (fun row column =>
      (tensorEntryMap row column).contDiff.contDiffAt.comp point hfield)).continuousAt
  · exact hdet

theorem contDiffAt_coordinateChristoffel_order (order : ℕ) {metric : TensorField} {point : SpatialPoint}
    (hmetric : ContDiffAt ℝ (order + 1 : ℕ) metric point)
    (hdet : (metric point).det ≠ 0) (output first second : SpatialIndex) :
    ContDiffAt ℝ order (fun other => coordinateChristoffel metric other output first second) point := by
  have hinverse := contDiffAt_tensor_inverse_order order
    (hmetric.of_le (by exact_mod_cast Nat.le_succ order)) hdet
  have hentry (row column : SpatialIndex) :
      ContDiffAt ℝ (order + 1 : ℕ) (fun other => metric other row column) point :=
    (tensorEntryMap row column).contDiff.contDiffAt.comp point hmetric
  have hpartial (direction row column : SpatialIndex) :
      ContDiffAt ℝ order (partialDerivative direction (fun other => metric other row column)) point :=
    ((hentry row column).fderiv_right (m := order) (by simp)).clm_apply contDiffAt_const
  unfold coordinateChristoffel
  apply ContDiffAt.div_const
  apply ContDiffAt.sum
  intro contracted _
  exact ((tensorEntryMap output contracted).contDiff.contDiffAt.comp point hinverse).mul
    (((hpartial first contracted second).add (hpartial second first contracted)).sub
      (hpartial contracted first second))

theorem contDiffAt_coordinateGradient_order (order : ℕ)
    {metric : TensorField} {scalar : SpatialPoint → ℝ} {point : SpatialPoint}
    (hmetric : ContDiffAt ℝ order metric point)
    (hscalar : ContDiffAt ℝ (order + 1 : ℕ) scalar point)
    (hdet : (metric point).det ≠ 0) :
    ContDiffAt ℝ order (coordinateGradient metric scalar) point := by
  have hinverse := contDiffAt_tensor_inverse_order order hmetric hdet
  apply contDiffAt_pi.mpr
  intro row
  apply ContDiffAt.sum
  intro column _
  exact ((tensorEntryMap row column).contDiff.contDiffAt.comp point hinverse).mul
    ((hscalar.fderiv_right (m := order) (by simp)).clm_apply contDiffAt_const)

end

end JSPPenrose
