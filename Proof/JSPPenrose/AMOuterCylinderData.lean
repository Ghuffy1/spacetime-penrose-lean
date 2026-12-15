import JSPPenrose.AMOuterCylinder

/-! A chart equation and gradient bound confined to a fixed height range. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff

variable {h d f : Seq} {L : ℕ → Plane} {n : ℕ} {p : SpatialPoint}
    {x : ℕ → SpatialPoint} {r R a e m ν : ℕ → ℝ}
    {A B U : V₂} {T : V₃} {w y N : V₁} {l : ℝ}

variable {D : Background} {K : ℝ}

structure OnCylinder (D : Background) (p : SpatialPoint) (K R a : ℝ)
    (f : Field) (ν m : ℝ) : Prop where
  mass : 0 < m
  visc : 0 < ν
  small : ν ≤ m^5
  reg : ∀ z ∈ closedBall p R, Germ f z
  pde : ∀ z ∈ closedBall p R, |f z-a| ≤ 2 → SolutionAt D f ν m z
  height : ∀ z ∈ closedBall p R, |f z-a| ≤ 2 → |m * f z| ≤ K
  slope : ∀ z ∈ closedBall p R, |f z-a| ≤ 2 → m / cosine (grad f z) ≤ K

theorem OnCylinder.inside {p y : SpatialPoint} {R b : ℝ} {f : Field} (hR : 0 < R)
    (hr : R ≤ 1) (hm : 0 < gap p R b f y) {a : ℝ} (ha : |b-a| ≤ 1) :
    y ∈ ball p R ∧ |f y-a| ≤ 2 :=
  ⟨(gap_inside hR hm).1,by linarith [(gap_inside hR hm).2, abs_sub_le (f y) b a]⟩

theorem OnCylinder.near {R a b ν m : ℝ} {f : Field} {y : SpatialPoint}
    (h : OnCylinder D p K R a f ν m)
    (hR : 0 < R) (hr : R ≤ 1) (hm : 0 < gap p R b f y) (ha : |b-a| ≤ 1) :
    ∀ᶠ z in 𝓝 y, SolutionAt D f ν m z := by
  filter_upwards [gap_open (h.reg y (ball_subset_closedBall (gap_inside hR hm).1)) hm] with z hz
  have hv := OnCylinder.inside hR hr hz ha
  exact h.pde z (ball_subset_closedBall hv.1) hv.2

theorem cap_gap_limits (hb : ∀ n, OnCylinder D p K (R n) (a n) (f n) (ν n) (m n))
    (hx : ∀ n, x n ∈ ball p (R n)) (hy : ∀ n, |f n (x n) - a n| ≤ 2)
    (hp : ∀ n, 0 < r n) (hr : Lim r 0) (hm : Lim m 0) :
    Lim (fun n => r n * m n * f n (x n)) 0 ∧
    Lim (fun n => r n ^ 2 * m n) 0 ∧
    Lim (fun n => r n ^ 2 * m n / cosine (grad (f n) (x n))) 0 ∧
    Lim (fun n => ν n / cosine (grad (f n) (x n)) ^ 4) 0 := by
  have hs (n : ℕ) := (hb n).slope (x n) (ball_subset_closedBall (hx n)) (hy n)
  have hu (n : ℕ) := (hb n).height (x n) (ball_subset_closedBall (hx n)) (hy n)
  have hc (n : ℕ) := cosine_pos (grad (f n) (x n))
  refine ⟨?_,?_,?_,?_⟩
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (g:=fun n => r n * K) ?_ ?_
    · intro n
      rw [mul_assoc,Real.norm_eq_abs,abs_mul,abs_of_pos (hp n)]
      exact mul_le_mul_of_nonneg_left (hu n) (hp n).le
    · simpa only [zero_mul] using hr.mul_const K
  · simpa only [mul_zero] using (hr.pow 2).mul hm
  · refine squeeze_zero (fun n => div_nonneg
      (mul_nonneg (sq_nonneg _) (hb n).mass.le) (hc n).le) (g:=fun n => r n ^ 2 * K) ?_ ?_
    · intro n
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hs n) (sq_nonneg _)
    · simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul] using (hr.pow 2).mul_const K
  · refine squeeze_zero (fun n => div_nonneg (hb n).visc.le (pow_nonneg (hc n).le _))
      (g:=fun n => m n * K ^ 4) ?_ ?_
    · intro n
      refine (div_le_div_of_nonneg_right (hb n).small (pow_nonneg (hc n).le _)).trans ?_
      rw [show m n ^ 5 = m n * m n ^ 4 by ring,mul_div_assoc,← div_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (hb n).mass.le (hc n).le) (hs n) _) (hb n).mass.le
    · simpa only [zero_mul] using hm.mul_const (K ^ 4)

end JSPPenrose.AMOuter.Curvature
