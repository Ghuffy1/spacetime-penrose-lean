import JSPPenrose.AMOuterGapBlowup
import JSPPenrose.AMOuterCylinderData

/-! Interior graph estimates under control of only the middle height strip. -/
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

theorem no_cylinder_peaks (HD : Normalized D p)
    (hb : ∀ n, OnCylinder D p K (R n) (a n) (f n) (ν n) (m n))
    (hR : Lim R 0) (hr : ∀ n, 0 < R n) (hR1 : ∀ n, R n ≤ 1)
    (he : Lim e 0) (hp : ∀ n, 0 < e n) (hm : Lim m 0)
    (hz : ∀ n, x n ∈ ball p (R n / 2))
    (ha : ∀ n, |f n (x n) - a n| ≤ 1)
    (hs : ∀ n, threshold (R n) (e n) < size (f n) (x n)) : False := by
  let b := fun n => f n (x n)
  choose z hh hmax hbig using
    fun n => gap_peak (hr n) (hp n) (hb n).reg (hz n) (hs n)
  have hl (n : ℕ) := OnCylinder.inside (hr n) (hR1 n) (hh n) (ha n)
  have hloc (n : ℕ) := (hl n).1
  choose r g H hi ht using fun n =>
    gap_scale ((hb n).reg _ (ball_subset_closedBall (hloc n))) (hp n) (hh n) (hbig n)
  have hn (n : ℕ) := (H n).radius
  have hw : Lim (fun n => r n / gap p (R n) (b n) (f n) (z n)) 0 :=
    squeeze_zero (fun n => div_nonneg (hn n).le (hh n).le) (fun n => (ht n).le) he
  have hq (n : ℕ) := (hb n).near (hr n) (hR1 n) (hh n) (ha n)
  have hd : Lim (fun n => dist (z n) p) 0 :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.mp (hloc n)).le) hR
  have ht' : Tendsto z atTop (𝓝 p) := tendsto_iff_dist_tendsto_zero.mpr hd
  have hpos (i : I) : Lim (fun n => z n i) (p i) :=
    (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.continuousAt.tendsto.comp ht'
  have hdiff : Lim (fun n => f n (z n) - b n) 0 := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
      rw [Real.norm_eq_abs]; exact (gap_inside (hr n) (hh n)).2.le) hR
  have hgap : Lim (fun n => gap p (R n) (b n) (f n) (z n)) 0 := by
    have h := ((hR.pow 2).sub (hd.pow 2)).sub (hdiff.pow 2)
    simpa only [gap,margin,Lim,zero_pow (by decide : 2 ≠ 0),sub_zero] using h
  have hsc : Lim r 0 := by
    have hu := hw.mul hgap
    rw [mul_zero] at hu
    exact hu.congr' (Eventually.of_forall fun n => div_mul_cancel₀ _ (hh n).ne')
  obtain ⟨hu,hv,hd',hν⟩ := cap_gap_limits hb hloc (fun n => (hl n).2) hn hsc hm
  exact exclude_gap_sequence (L:=fun n => graphPlane (grad (f n) (z n))) (h:=g)
    (a:=b) (R:=R) HD H hq hpos hsc hu hv hd' hν hi he hp hdiff hh hw hmax

end JSPPenrose.AMOuter.Curvature
