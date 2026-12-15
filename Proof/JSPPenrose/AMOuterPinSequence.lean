import JSPPenrose.AMOuterPinEquation
import JSPPenrose.AMOuterRescaling

/-! Rescaled point selection with vanishing forcing jets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric Higher
open scoped Topology ContDiff
namespace Pinning

variable {L : ℕ → Plane} {h f : Seq} {e r R ν m : ℕ → ℝ} {x : ℕ → SpatialPoint}
    {D : Background} {p : SpatialPoint}

variable {Ω : Set SpatialPoint} {Ξ : Family}

theorem no_sequence (HD : Normalized D p) (hk : Null Ω Ξ) (hΩ : Ω ∈ 𝓝 p)
    (H : ∀ n, Aligned (f n) (x n) (r n) (L n) (h n))
    (hs : ∀ n, ∀ᶠ z in 𝓝 (x n), SolutionAt (vary D Ξ n) (f n) (ν n) (m n) z)
    (hx : ∀ i, Lim (fun n => x n i) (p i)) (hr : Lim r 0)
    (hu : Lim (fun n => r n * m n * f n (x n)) 0)
    (ht : Lim (fun n => r n ^ 2 * m n) 0)
    (hd : Lim (fun n => r n ^ 2 * m n / cosine (grad (f n) (x n))) 0)
    (hv : Lim (fun n => ν n / cosine (grad (f n) (x n)) ^ 4) 0)
    (hn : ∀ n, intensity (L n) (h n) = 1) (he : Lim e 0) (hp : ∀ n, 0 < e n)
    (hm : ∀ n, 0 < margin p (R n) (x n)) (hw : Lim (fun n => r n / margin p (R n) (x n)) 0)
    (hmax : ∀ n, IsLocalMax (localized p (R n) (e n) (f n)) (x n)) : False := by
  let b := baseBlend e (angle h (vseq L) (aseq L))
  have h0 (n : ℕ) : 0 ≤ b n := blend_nonneg (hp n) _
  have h1 (n : ℕ) : b n ≤ 1 := blend_le_one (hp n) _
  obtain ⟨⟨⟨A,T⟩,⟨y,C⟩,⟨U,N⟩,⟨w,l⟩,B⟩,σ,hσ,hz⟩ := sample_exists hn h0 h1
  have ha := hσ.tendsto_atTop
  have Z : Arrives (L ∘ σ) (h ∘ σ) (baseBlend (e ∘ σ) (angle (h ∘ σ) (vseq (L ∘ σ)) (aseq (L ∘ σ))))
      A T y C U N w l B := hz
  exact excluded Z (x:=x ∘ σ) (r:=r ∘ σ) (R:=R ∘ σ) (f:=f ∘ σ)
    (m:=m ∘ σ) (ν:=ν ∘ σ) HD (hk.extract ha) hΩ (fun n => H (σ n)) (fun n => hs (σ n))
    (fun i => (hx i).comp ha) (hr.comp ha) (hu.comp ha) (ht.comp ha)
    (hd.comp ha) (hv.comp ha) (fun n => hn (σ n)) (he.comp ha)
    (fun n => hp (σ n)) (fun n => hm (σ n)) (hw.comp ha) (fun n => hmax (σ n))

theorem points {K : ℝ} (h : ∀ n, OnBall (vary D Ξ n) p K (R n) (f n) (ν n) (m n))
    (hx : ∀ n, x n ∈ ball p (R n)) (hR : Lim R 0) :
    (∀ n, ∀ᶠ z in 𝓝 (x n), SolutionAt (vary D Ξ n) (f n) (ν n) (m n) z) ∧
      (∀ i, Lim (fun n => x n i) (p i)) ∧ Lim (fun n => margin p (R n) (x n)) 0 := by
  have hd : Lim (fun n => dist (x n) p) 0 :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.mp (hx n)).le) hR
  have ht : Tendsto x atTop (𝓝 p) := tendsto_iff_dist_tendsto_zero.mpr hd
  refine ⟨?_,fun i => (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.continuousAt.tendsto.comp ht,?_⟩
  · intro n
    filter_upwards [isOpen_ball.mem_nhds (hx n)] with z hz
    exact (h n).pde z (ball_subset_closedBall hz)
  · have he := (hR.pow 2).sub (hd.pow 2)
    rw [sub_self] at he
    exact he

variable {K : ℝ}

theorem cap_decay (hb : ∀ n, OnBall (vary D Ξ n) p K (R n) (f n) (ν n) (m n))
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

theorem no_blowup (HD : Normalized D p) (hk : Null Ω Ξ) (hΩ : Ω ∈ 𝓝 p)
    (hb : ∀ n, OnBall (vary D Ξ n) p K (R n) (f n) (ν n) (m n))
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
  obtain ⟨hq,hp',hl⟩ := points hb hloc hR
  have hsc : Lim r 0 := by
    have hu := hw.mul hl
    rw [mul_zero] at hu
    exact hu.congr' (Eventually.of_forall fun n => div_mul_cancel₀ _ (hh n).ne')
  obtain ⟨hu,hv,hd,hν⟩ := cap_decay hb hloc hn hsc hm
  exact no_sequence (L:=fun n => graphPlane (grad (f n) (z n))) (h:=g)
    HD hk hΩ H hq hp' hsc hu hv hd hν hi he hp hh hw hmax

end Pinning

end JSPPenrose.AMOuter.Curvature
