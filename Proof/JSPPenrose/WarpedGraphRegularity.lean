module

public import JSPPenrose.WarpedGraphShift
public import JSPPenrose.FiniteCoordinateMetricRegularity

/-!
Finite regularity of the actual graph metric, its inverse and connection,
and the positive graph weight. Each assertion retains the stated order.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.WarpedGraph

noncomputable section

open Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

theorem metric_contDiffAt_order (order : ℕ)
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ order base point)
    (hlapse : ContDiffAt ℝ order lapse point)
    (hfunction : ContDiffAt ℝ (order + 1 : ℕ) function point) :
    ContDiffAt ℝ order (metric base lapse function) point := by
  have hpartial (index : SpatialIndex) :
      ContDiffAt ℝ order (partialDerivative index function) point :=
    (hfunction.fderiv_right (m := order) (by simp)).clm_apply contDiffAt_const
  apply contDiffAt_pi.mpr
  intro row
  apply contDiffAt_pi.mpr
  intro column
  exact ((contDiffAt_pi.mp (contDiffAt_pi.mp hbase row)) column).add
    ((hlapse.pow 2).mul ((hpartial row).mul (hpartial column)))

theorem inverse_contDiffAt_order (order : ℕ)
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hbase : ContDiffAt ℝ order base point)
    (hlapse : ContDiffAt ℝ order lapse point)
    (hfunction : ContDiffAt ℝ (order + 1 : ℕ) function point) :
    ContDiffAt ℝ order (fun other => (metric base lapse function other)⁻¹) point :=
  contDiffAt_tensor_inverse_order order
    (metric_contDiffAt_order order base lapse function hbase hlapse hfunction)
    (metric_posDef base lapse function hpositive).det_pos.ne'

theorem denominator_contDiffAt_order (order : ℕ)
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hbase : ContDiffAt ℝ order base point)
    (hlapse : ContDiffAt ℝ order lapse point)
    (hfunction : ContDiffAt ℝ (order + 1 : ℕ) function point) :
    ContDiffAt ℝ order (denominator base lapse function) point := by
  have hraised := contDiffAt_coordinateGradient_order order hbase hfunction hpositive.det_pos.ne'
  have hpartial (index : SpatialIndex) :
      ContDiffAt ℝ order (partialDerivative index function) point :=
    (hfunction.fderiv_right (m := order) (by simp)).clm_apply contDiffAt_const
  have hcontraction : ContDiffAt ℝ order (fun other =>
      ∑ index : SpatialIndex,
        partialDerivative index function other * coordinateGradient base function other index) point :=
    ContDiffAt.sum (fun index _ => (hpartial index).mul (contDiffAt_pi.mp hraised index))
  exact contDiffAt_const.add ((hlapse.pow 2).mul hcontraction)

theorem weight_contDiffAt_order (order : ℕ)
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hbase : ContDiffAt ℝ order base point)
    (hlapse : ContDiffAt ℝ order lapse point)
    (hfunction : ContDiffAt ℝ (order + 1 : ℕ) function point) :
    ContDiffAt ℝ order (weight base lapse function) point :=
  (denominator_contDiffAt_order order base lapse function hpositive hbase hlapse hfunction).sqrt
    (denominator_pos base lapse function hpositive).ne'

theorem lapseWeight_contDiffAt_order (order : ℕ)
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hbase : ContDiffAt ℝ order base point)
    (hlapse : ContDiffAt ℝ order lapse point)
    (hfunction : ContDiffAt ℝ (order + 1 : ℕ) function point) :
    ContDiffAt ℝ order (lapseWeight base lapse function) point :=
  hlapse.mul (weight_contDiffAt_order order base lapse function hpositive hbase hlapse hfunction)

theorem christoffel_contDiffAt_order (order : ℕ)
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hbase : ContDiffAt ℝ (order + 1 : ℕ) base point)
    (hlapse : ContDiffAt ℝ (order + 1 : ℕ) lapse point)
    (hfunction : ContDiffAt ℝ (order + 2 : ℕ) function point)
    (output first second : SpatialIndex) :
    ContDiffAt ℝ order
      (fun other => coordinateChristoffel (metric base lapse function) other output first second) point :=
  contDiffAt_coordinateChristoffel_order order
    (metric_contDiffAt_order (order + 1) base lapse function hbase hlapse
      (by simpa only [Nat.add_assoc] using hfunction))
    (metric_posDef base lapse function hpositive).det_pos.ne' output first second

end

end JSPPenrose.WarpedGraph
