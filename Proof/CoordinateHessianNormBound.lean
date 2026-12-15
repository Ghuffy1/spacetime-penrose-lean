module

public import JSPPenrose.DecayContractions
public import JSPPenrose.UniformNondivergenceH2

/-! A coordinate covariant Hessian is bounded by the raw Hessian and gradient energies. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section
set_option maxHeartbeats 1650000

open Matrix
open CompactFlatHessian
open scoped BigOperators RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev

theorem coordinateHessian_norm_sq_le (metric : TensorField) (function : SpatialPoint → ℝ)
    (point : SpatialPoint) (connectionBound : ℝ) (hconnectionBound : 0 ≤ connectionBound)
    (hconnection : ∀ upper first second,
      |coordinateChristoffel metric point upper first second| ≤ connectionBound) :
    ‖coordinateHessian metric function point‖ ^ 2 ≤
      2 * (1 + 9 * connectionBound ^ 2) *
        (hessianSquare function point + ‖gradient function point‖ ^ 2) := by
  let energy := hessianSquare function point + ‖gradient function point‖ ^ 2
  have hhessian : 0 ≤ hessianSquare function point := hessianSquare_nonnegative function point
  have henergy : 0 ≤ energy := add_nonneg hhessian (sq_nonneg _)
  let bound := 2 * (1 + 9 * connectionBound ^ 2) * energy
  have hbound : 0 ≤ bound := mul_nonneg (by positivity) henergy
  have hsecond (first second : SpatialIndex) :
      (partialD first (partialD second function) point) ^ 2 ≤ hessianSquare function point := by
    change (partialD first (partialD second function) point) ^ 2 ≤
      ∑ row : SpatialIndex, ∑ column : SpatialIndex, (partialD row (partialD column function) point) ^ 2
    exact (Finset.single_le_sum (f := fun j : SpatialIndex => (partialD first (partialD j function) point)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ second)).trans
        (Finset.single_le_sum (f := fun i : SpatialIndex => ∑ j : SpatialIndex, (partialD i (partialD j function) point)^2) (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          (Finset.mem_univ first))
  have hcorrection (first second : SpatialIndex) :
      |∑ upper : SpatialIndex, coordinateChristoffel metric point upper first second *
        partialD upper function point| ≤ 3 * connectionBound * ‖gradient function point‖ := by
    calc
      _ ≤ ∑ upper : SpatialIndex,
          |coordinateChristoffel metric point upper first second * partialD upper function point| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : SpatialIndex, connectionBound * ‖gradient function point‖ := by
        apply Finset.sum_le_sum
        intro upper _
        rw [abs_mul]
        exact mul_le_mul (hconnection upper first second)
          (abs_partialD_le_norm_gradient function point upper) (abs_nonneg _) hconnectionBound
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hentry (first second : SpatialIndex) :
      (coordinateHessian metric function point first second) ^ 2 ≤ bound := by
    let correction := ∑ upper : SpatialIndex,
      coordinateChristoffel metric point upper first second * partialD upper function point
    have hcorrectionSq : correction ^ 2 ≤ 9 * connectionBound ^ 2 * ‖gradient function point‖ ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg correction) (hcorrection first second) 2
      simp only [sq_abs, mul_pow] at h
      nlinarith only [h]
    have hsplit : (partialD first (partialD second function) point - correction) ^ 2 ≤
        2 * (partialD first (partialD second function) point) ^ 2 + 2 * correction ^ 2 := by
      nlinarith only [sq_nonneg (partialD first (partialD second function) point + correction)]
    have hfirstTerm := mul_le_mul_of_nonneg_left (hsecond first second) (by norm_num : (0 : ℝ) ≤ 2)
    have hsecondTerm := mul_le_mul_of_nonneg_left hcorrectionSq (by norm_num : (0 : ℝ) ≤ 2)
    have hmajorant : 2 * hessianSquare function point +
        18 * connectionBound ^ 2 * ‖gradient function point‖ ^ 2 ≤ bound := by
      dsimp only [bound, energy]
      nlinarith only [mul_nonneg (sq_nonneg connectionBound) hhessian,
        sq_nonneg ‖gradient function point‖]
    change (partialD first (partialD second function) point - correction) ^ 2 ≤ bound
    exact hsplit.trans ((add_le_add hfirstTerm hsecondTerm).trans
      (by nlinarith only [hmajorant]))
  have hnorm : ‖coordinateHessian metric function point‖ ≤ Real.sqrt bound := by
    apply (Matrix.norm_le_iff (Real.sqrt_nonneg bound)).mpr
    intro first second
    simpa only [Real.norm_eq_abs] using
      Real.le_sqrt_of_sq_le (show |coordinateHessian metric function point first second| ^ 2 ≤ bound by
        simpa only [sq_abs] using hentry first second)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt hbound)

theorem tensorNormSq_coordinateHessian_le (metric : TensorField) (function : SpatialPoint → ℝ)
    (point : SpatialPoint) (inverseBound connectionBound : ℝ)
    (_hinverseBound : 0 ≤ inverseBound) (hconnectionBound : 0 ≤ connectionBound)
    (hinverse : ‖(metric point)⁻¹‖ ≤ inverseBound)
    (hconnection : ∀ upper first second,
      |coordinateChristoffel metric point upper first second| ≤ connectionBound) :
    |tensorNormSq metric (coordinateHessian metric function) point| ≤
      (162 * inverseBound ^ 2 * (1 + 9 * connectionBound ^ 2)) *
        (hessianSquare function point + ‖gradient function point‖ ^ 2) := by
  have hnorm := coordinateHessian_norm_sq_le metric function point connectionBound
    hconnectionBound hconnection
  have hinverseSq := pow_le_pow_left₀ (norm_nonneg _) hinverse 2
  have hscaled := mul_le_mul hinverseSq hnorm
    (sq_nonneg ‖coordinateHessian metric function point‖) (sq_nonneg inverseBound)
  have hscaled' := mul_le_mul_of_nonneg_left hscaled (by norm_num : (0 : ℝ) ≤ 81)
  have hraw := norm_tensorNormSq_le metric (coordinateHessian metric function) point
  rw [Real.norm_eq_abs] at hraw
  exact hraw.trans (by nlinarith only [hscaled'])

end

end JSPPenrose
