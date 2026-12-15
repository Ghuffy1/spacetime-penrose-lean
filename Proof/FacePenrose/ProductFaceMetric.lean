module

public import JSPPenrose.ReflectedTangentialCoefficient
public import JSPPenrose.BoundaryCoordinateOperator

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.ClosedFloorEstimates

open Filter Metric Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise
open NeumannReflection

theorem inverseMetric_normal_row_column
    (normal : SpatialIndex) {metric : CovariantTensor}
    (hdet : metric.det ≠ 0)
    (hrow : ∀ index, metric normal index = if index = normal then 1 else 0)
    (hcolumn : ∀ index, metric index normal = if index = normal then 1 else 0)
    (index : SpatialIndex) :
    metric⁻¹ normal index = (if index = normal then 1 else 0) ∧
      metric⁻¹ index normal = (if index = normal then 1 else 0) := by
  have hleft := congrArg (fun m : CovariantTensor => m normal index)
    (Matrix.mul_nonsing_inv metric (isUnit_iff_ne_zero.mpr hdet))
  have hright := congrArg (fun m : CovariantTensor => m index normal)
    (Matrix.nonsing_inv_mul metric (isUnit_iff_ne_zero.mpr hdet))
  simp only [Matrix.mul_apply, hrow, hcolumn, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply] at hleft hright
  exact ⟨by simpa only [eq_comm] using hleft, hright⟩

private theorem partialDerivativeWithin_eq_zero_of_locally_constant
    (normal index : SpatialIndex) {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hpoint : point ∈ closedUpperHalfSpace normal)
    {value : ℝ} (hequal : function =ᶠ[𝓝[closedUpperHalfSpace normal] point] fun _ => value) :
    partialDerivativeWithin (closedUpperHalfSpace normal) index function point = 0 := by
  have hvalue := hequal.eq_of_nhdsWithin hpoint
  unfold partialDerivativeWithin
  rw [hequal.fderivWithin_eq hvalue, fderivWithin_const_apply, _root_.zero_apply]

theorem coordinateChristoffelWithin_normal_eq_zero
    (normal : SpatialIndex) (metric : TensorField) {point : SpatialPoint}
    (hpoint : point ∈ closedUpperHalfSpace normal)
    (hdet : (metric point).det ≠ 0)
    (hrow : ∀ index, (fun other => metric other normal index) =ᶠ[𝓝[closedUpperHalfSpace normal] point]
      (fun _ => if index = normal then 1 else 0))
    (hcolumn : ∀ index, (fun other => metric other index normal) =ᶠ[𝓝[closedUpperHalfSpace normal] point]
      (fun _ => if index = normal then 1 else 0))
    (hstationary : ∀ row column, partialDerivativeWithin (closedUpperHalfSpace normal) normal
      (fun other => metric other row column) point = 0)
    (row column : SpatialIndex) :
    coordinateChristoffelWithin metric (closedUpperHalfSpace normal) point normal row column = 0 := by
  have hinverse (index : SpatialIndex) := (inverseMetric_normal_row_column normal hdet
    (fun j => (hrow j).eq_of_nhdsWithin hpoint) (fun j => (hcolumn j).eq_of_nhdsWithin hpoint) index).1
  unfold coordinateChristoffelWithin
  simp_rw [hinverse, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ normal),
    partialDerivativeWithin_eq_zero_of_locally_constant normal row hpoint (hrow column),
    partialDerivativeWithin_eq_zero_of_locally_constant normal column hpoint (hcolumn row),
    hstationary]
  norm_num

end JSPPenrose.ClosedFloorEstimates
