import JSPPenrose.AMOuterSlopeHessian

/-! Vertical angle is uniformly Lipschitz in spatial coordinates where the graph estimate holds. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
variable {x p : SpatialPoint} {f : Field} {r K L : ℝ}

def verticalCos (f : Field) : Field := fun x => cosine (grad f x)

theorem verticalCos_eq (f : Field) (x : SpatialPoint) :
    verticalCos f x = Real.exp (heightLog f x) := by
  have hp := add_pos_of_pos_of_nonneg zero_lt_one (d₁_nonneg (grad f x))
  have hh : Real.log (verticalCos f x) = heightLog f x := by
    rw [verticalCos,cosine,Real.log_inv,Real.log_sqrt hp.le]
    unfold heightLog
    ring
  rw [← hh,verticalCos,Real.exp_log (cosine_pos _)]

theorem verticalCos_diff (h : Germ f x) : DifferentiableAt ℝ (verticalCos f) x := by
  rw [show verticalCos f = fun z => Real.exp (heightLog f z) by ext z; exact verticalCos_eq f z]
  exact (heightLog_germ h).diff.exp

theorem verticalCos_grad (h : Germ f x) :
    grad (verticalCos f) x = verticalCos f x • grad (heightLog f) x := by
  rw [show verticalCos f = fun z => Real.exp (heightLog f z) by ext z; exact verticalCos_eq f z]
  ext i
  exact pd_unary (heightLog_germ h) (Real.hasDerivAt_exp _) i

theorem deriv_bound (hK : 0 ≤ K) (hg : d₁ (grad f x) (grad f x) ≤ K ^ 2) :
    ‖fderiv ℝ f x‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro y
  have he : d₁ (fun i => y i) (fun i => y i) = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [d₁,Real.norm_eq_abs,sq_abs,← sq]
  rw [Real.norm_eq_abs, fderiv_apply]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, ← he]
  exact (d₁_cs (grad f x) (fun i => y i)).trans
    (mul_le_mul_of_nonneg_right hg (d₁_nonneg _))

theorem verticalCos_norm (h : Germ f x) (hK : 0 ≤ K) (hs : size f x ≤ K ^ 2) :
    ‖fderiv ℝ (verticalCos f) x‖ ≤ K := by
  apply deriv_bound hK
  rw [verticalCos_grad h,d₁_smul_left,d₁_smul_right,← mul_assoc,← sq]
  apply (mul_le_mul_of_nonneg_left (heightLog_bound h hs) (sq_nonneg _)).trans
  rw [Wsq_eye,mul_comm (K ^ 2), ← mul_assoc,mul_comm (verticalCos _ _ ^ 2),
    verticalCos,cosine_identity,one_mul]

theorem verticalCos_recip {A : ℝ} (hA : 0 < A) (hh : 1 / A ≤ verticalCos f x) :
    ‖fderiv ℝ f x‖ ≤ A := by
  have h : Real.sqrt (1 + d₁ (grad f x) (grad f x)) ≤ A := by
    have hp := add_pos_of_pos_of_nonneg zero_lt_one (d₁_nonneg (grad f x))
    rw [one_div, verticalCos, cosine] at hh
    exact (inv_le_inv₀ hA (Real.sqrt_pos.mpr hp)).mp hh
  apply deriv_bound hA.le
  have hk := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (add_nonneg zero_le_one (d₁_nonneg _))] at hk
  linarith only [hk]

theorem verticalCos_control (hK : 0 < K) (hL : 0 < L)
    (hreg : ∀ z ∈ ball p r, Germ f z)
    (hs : ∀ z ∈ ball p r, size f z ≤ K ^ 2) (hr : 2 * r * K ≤ 1 / (6 * L))
    (hx : x ∈ ball p r) (hh : 1 / (3 * L) ≤ verticalCos f x) :
    ∀ y ∈ ball p r, ‖fderiv ℝ f y‖ ≤ 6 * L := by
  intro y hy
  have h := (convex_ball p r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => verticalCos_diff (hreg z hz))
    (fun z hz => verticalCos_norm (hreg z hz) hK.le (hs z hz)) hx hy
  have hd : ‖y - x‖ ≤ 2 * r := by
    rw [← dist_eq_norm]
    linarith only [dist_triangle_right y x p, mem_ball.mp hx, mem_ball.mp hy]
  rw [Real.norm_eq_abs] at h
  apply verticalCos_recip (by positivity)
  have he : 1 / (3 * L) = 2 * (1 / (6 * L)) := by ring
  linarith only [(abs_le.mp h).1, mul_le_mul_of_nonneg_left hd hK.le, hr, hh, he]

theorem moderate_oscillation (hK : 0 < K) (hL : 0 < L)
    (hreg : ∀ z ∈ ball p r, Germ f z)
    (hs : ∀ z ∈ ball p r, size f z ≤ K ^ 2) (hr : 2 * r * K ≤ 1 / (6 * L))
    (hr' : 2 * r * (6 * L) ≤ 1)
    (hx : x ∈ ball p r) (hh : 1 / (3 * L) ≤ verticalCos f x)
    {y : SpatialPoint} (hy : y ∈ ball p r) : |f y - f x| ≤ 1 := by
  have h := (convex_ball p r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hreg z hz).diff) (verticalCos_control hK hL hreg hs hr hx hh) hx hy
  have hd : ‖y - x‖ ≤ 2 * r := by
    rw [← dist_eq_norm]
    linarith only [dist_triangle_right y x p, mem_ball.mp hx, mem_ball.mp hy]
  rw [Real.norm_eq_abs] at h
  linarith only [h,mul_le_mul_of_nonneg_left hd (show 0 ≤ 6 * L by positivity),hr']

end JSPPenrose.AMOuter.Curvature
