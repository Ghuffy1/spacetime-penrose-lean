import JSPPenrose.AMOuterSequence

/-! The capillary and viscous remainders vanish at the normalisation scale. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

open Metric

variable {L : ℕ → Plane} {h f : Seq} {e r R ν m : ℕ → ℝ} {x : ℕ → SpatialPoint}
    {D : Background} {p : SpatialPoint} {K : ℝ}

theorem cap_limits (hb : ∀ n, OnBall D p K (R n) (f n) (ν n) (m n))
    (hx : ∀ n, x n ∈ ball p (R n)) (hp : ∀ n, 0 < r n) (hr : Lim r 0) (hm : Lim m 0) :
    Lim (fun n => r n * m n * f n (x n)) 0 ∧
    Lim (fun n => r n ^ 2 * m n) 0 ∧
    Lim (fun n => r n ^ 2 * m n / cosine (grad (f n) (x n))) 0 ∧
    Lim (fun n => ν n / cosine (grad (f n) (x n)) ^ 4) 0 := by
  have hs (n : ℕ) := (hb n).slope (x n) (ball_subset_closedBall (hx n))
  have hu (n : ℕ) := (hb n).height (x n) (ball_subset_closedBall (hx n))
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

theorem no_peaks (HD : Normalized D p)
    (hb : ∀ n, OnBall D p K (R n) (f n) (ν n) (m n))
    (hR : Lim R 0) (hr : ∀ n, 0 < R n)
    (he : Lim e 0) (hp : ∀ n, 0 < e n) (hm : Lim m 0)
    (hz : ∀ n, x n ∈ ball p (R n / 2))
    (hs : ∀ n, threshold (R n) (e n) < size (f n) (x n)) : False := by
  choose z hloc hmax hbig using
    fun n => select_point (hr n) (hp n) (hb n).reg (hz n) (hs n)
  choose r g H hi ht using fun n =>
    point_scale ((hb n).reg _ (ball_subset_closedBall (hloc n))) (hp n) (hloc n) (hbig n)
  have hh (n : ℕ) := margin_pos (hloc n)
  have hn (n : ℕ) := (H n).radius
  have hw : Lim (fun n => r n / margin p (R n) (z n)) 0 :=
    squeeze_zero (fun n => div_nonneg (hn n).le (hh n).le) (fun n => (ht n).le) he
  obtain ⟨hq,hp',hl⟩ := locations hb hloc hR
  have hsc : Lim r 0 := by
    have hu := hw.mul hl
    rw [mul_zero] at hu
    exact hu.congr' (Eventually.of_forall fun n => div_mul_cancel₀ _ (hh n).ne')
  obtain ⟨hu,hv,hd,hν⟩ := cap_limits hb hloc hn hsc hm
  exact exclude_sequence (L:=fun n => graphPlane (grad (f n) (z n))) (h:=g)
    HD H hq hp' hsc hu hv hd hν hi he hp hh hw hmax

end JSPPenrose.AMOuter.Curvature
