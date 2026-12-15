import JSPPenrose.AMOuterHeightCurvature

/-! The graph curvature controls the Cartesian Hessian when the chosen graph has bounded slope. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff

theorem tangent_matrix_nonneg {H : V₂} (hh : Sym H) (p : V₁) :
    0 ≤ d₁ p p ^ 2 * d₂ H H - 2 * d₁ p p * d₁ (mv H p) (mv H p) +
      d₁ p (mv H p) ^ 2 := by
  rcases (d₁_nonneg p).eq_or_lt with hz|hp
  · rw [← hz]
    simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,sub_zero,zero_add]
    exact sq_nonneg _
  have h := mv_cs ((d₁ p p) • H - ot p (mv H p)) p
  simp only [mv_sub,mv_smul,mv_ot,d₁_sub_left,d₁_sub_right,d₁_smul_left,
    d₁_smul_right,d₂_sub_left,d₂_sub_right,d₂_smul_left,d₂_smul_right,ot_ot] at h
  rw [d₂_comm (ot _ _) H, d₂_ot,hh.mv p (mv H p),d₁_comm (mv H p) p] at h
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [h]

theorem matrix_coercive {H : V₂} (hh : Sym H) (p : V₁) :
    d₂ H H ≤ Wsq eye p ^ 2 * squareTrace (graphInv eye p) H := by
  rw [square_slope hh]
  have hp := Wsq_eye_pos p
  field_simp
  rw [Wsq_eye]
  linarith only [tangent_matrix_nonneg hh p,mv_cs H p]

theorem curvature_coercive {g : Field} {z : SpatialPoint} (hg : Germ g z) :
    d₂ (hess g z) (hess g z) ≤ Wsq eye (grad g z) ^ 3 * origCurv g z := by
  unfold origCurv
  rw [← mul_assoc,pow_succ,mul_assoc (_ ^ 2),mul_inv_cancel₀ (Wsq_eye_pos _).ne',mul_one]
  exact matrix_coercive (hess_sym hg) _

theorem slope_curvature_bound {g : Field} {z : SpatialPoint} {C : ℝ}
    (hg : Germ g z) (hc : 0 ≤ C) (hs : Wsq eye (grad g z) ≤ 16)
    (hk : origCurv g z ≤ C^2) (i j : I) :
    |hess g z i j| ≤ 64 * C := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine (d₂_entry _ _ _).trans ((curvature_coercive hg).trans ?_)
  have h := mul_le_mul (pow_le_pow_left₀ (Wsq_eye_pos _).le hs 3)
    hk (size_data hg).1 (by positivity)
  linarith

end JSPPenrose.AMOuter.Curvature
