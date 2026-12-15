module

public import JSPPenrose.LaplacianEuclideanComparison

/-!
Exact Euclidean Laplacians of the smoothed radial powers. These formulas
identify the sign and leading order used in exterior supersolutions.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open scoped BigOperators Topology ContDiff Manifold

theorem euclideanDecayWeight_shift (rate : ℝ) (point : SpatialPoint) :
    euclideanDecayWeight rate point =
      (1 + ‖point‖ ^ 2) * euclideanDecayWeight (rate + 2) point := by
  have hbase : 0 < (1 : ℝ) + ‖point‖ ^ 2 := by positivity
  unfold euclideanDecayWeight
  rw [show -(rate / 2) = 1 + -((rate + 2) / 2) by ring,
    Real.rpow_add hbase, Real.rpow_one]

theorem euclideanDecayWeight_secondPartial (rate : ℝ) (point : SpatialPoint)
    (i j : SpatialIndex) :
    partialDerivative i (partialDerivative j (euclideanDecayWeight rate)) point =
      (-rate * euclideanDecayWeight (rate + 2) point) * (if i = j then 1 else 0) +
        (rate * (rate + 2) * euclideanDecayWeight (rate + 4) point) * point i * point j := by
  have hsmooth : ContDiffAt ℝ 2 (euclideanDecayWeight rate) point :=
    (euclideanDecayWeight_contDiff rate).contDiffAt.of_le (by simp)
  have hpartial : iteratedFDeriv ℝ 2 (euclideanDecayWeight rate) point
      (fun a : Fin 2 => spatialDirection (![i, j] a)) =
      partialDerivative i (partialDerivative j (euclideanDecayWeight rate)) point := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using
      iteratedFDeriv_two_partial hsmooth ![i, j]
  rw [← hpartial, iteratedFDeriv_two_apply,
    euclideanDecayWeight_second_fderiv]
  change (-rate * euclideanDecayWeight (rate + 2) point) *
        inner ℝ (spatialDirection i) (spatialDirection j) +
      ((rate * (rate + 2) * euclideanDecayWeight (rate + 4) point) *
        inner ℝ point (spatialDirection i)) * inner ℝ point (spatialDirection j) = _
  simp [spatialDirection, EuclideanSpace.inner_single_right, eq_comm]

theorem euclideanDecayWeight_laplacian (rate : ℝ) (point : SpatialPoint) :
    euclideanLaplacian (euclideanDecayWeight rate) point =
      rate * euclideanDecayWeight (rate + 4) point * ((rate - 1) * ‖point‖ ^ 2 - 3) := by
  unfold euclideanLaplacian
  simp only [euclideanDecayWeight_secondPartial, ↓reduceIte, mul_one]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum : (∑ i : SpatialIndex, point i * point i) = ‖point‖ ^ 2 := by
    simpa only [sq] using (EuclideanSpace.real_norm_sq_eq point).symm
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hsum, euclideanDecayWeight_shift (rate + 2)]
  rw [show rate + 2 + 2 = rate + 4 by ring]
  ring

theorem euclideanDecayWeight_laplacian_neg (rate : ℝ) (hpositive : 0 < rate)
    (hupper : rate ≤ 1) (point : SpatialPoint) :
    euclideanLaplacian (euclideanDecayWeight rate) point < 0 := by
  rw [euclideanDecayWeight_laplacian]
  apply mul_neg_of_pos_of_neg
  · exact mul_pos hpositive (euclideanDecayWeight_pos _ _)
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hupper) (sq_nonneg ‖point‖)]

theorem euclideanDecayWeight_laplacian_one (point : SpatialPoint) :
    euclideanLaplacian (euclideanDecayWeight 1) point =
      -3 * euclideanDecayWeight 5 point := by
  rw [euclideanDecayWeight_laplacian]
  norm_num
  ring

end

end JSPPenrose
