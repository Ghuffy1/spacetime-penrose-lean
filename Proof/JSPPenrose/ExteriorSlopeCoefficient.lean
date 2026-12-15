import JSPPenrose.ExteriorInteriorSlope

/-! Passing from bounds in the coordinate directions to controlled oscillation on a ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {A : TensorField} {p : SpatialPoint} {R b F : ℝ} {u : SpatialPoint → ℝ}

theorem derivative_directions {T : SpatialPoint →L[ℝ] CovariantTensor} {C : ℝ}
    (hc : 0 ≤ C) (h : ∀ i, ‖T (spatialDirection i)‖ ≤ C) : ‖T‖ ≤ 3*C := by
  refine T.opNorm_le_bound (by positivity) fun v => ?_
  conv_lhs => rw [decompose_direction v]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hi (i : SpatialIndex) : ‖T (v i • spatialDirection i)‖ ≤ ‖v‖*C := by
    rw [map_smul,norm_smul]
    exact mul_le_mul (PiLp.norm_apply_le v _) (h i) (norm_nonneg _) (norm_nonneg _)
  refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => hi i).trans_eq ?_
  simp [SpatialIndex]
  ring

theorem slope_of_derivative {C : ℝ} (hr : 0 < R)
    (hc : 0 ≤ C) (hu : 3000*R*C ≤ 1)
    (hclose : ∀ x ∈ closedBall p R, ‖A x-1‖ ≤ 1/1000)
    (hd : ∀ x ∈ closedBall p R, DifferentiableAt ℝ A x)
    (hb : ∀ x ∈ closedBall p R, ∀ i, ‖fderiv ℝ A x (spatialDirection i)‖ ≤ C) :
    SlopeBall A p R := by
  refine ⟨hr,fun x hx i j => ?_,fun x hx y hy i j => ?_⟩
  · exact (Matrix.norm_apply_le_norm _).trans (hclose x hx)
  · have h := (convex_closedBall p R).norm_image_sub_le_of_norm_fderiv_le hd
      (fun z hz => derivative_directions hc (hb z hz)) hy hx
    refine (Matrix.norm_apply_le_norm _).trans (h.trans ?_)
    rw [le_div_iff₀ (by positivity : 0 < 1000*R)]
    linarith only [mul_le_mul_of_nonneg_right hu (norm_nonneg (x-y))]

end JSPPenrose.FixedProfileJet.Exterior
