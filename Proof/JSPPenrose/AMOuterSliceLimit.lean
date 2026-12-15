import JSPPenrose.AMOuterSlicing

/-! Uniform convergence of translated horizontal sections of inverse graph patches. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Sheets

variable {E : Set SpatialPoint} {B : ℕ → Set SpatialPoint} {p z : SpatialPoint}
    {A C : Seq} {a b c : Field} {x y : ℕ → SpatialPoint}
    {i j u v : ℕ → ℕ} {e l : I} {r R ρ s α δ : ℝ}
    {d : SpatialPoint →L[ℝ] ℝ}

variable {g : Field} {G : Seq} {q w : SpatialPoint}

theorem flat_inside (e : I) (h : q ∈ closedBall p (r/4))
    (hz : z ∈ closedBall p (r/4)) (hr : 0 < r) :
    flat e (z-q) ∈ ball 0 r := by
  rw [mem_ball,dist_zero_right]
  refine (flat_norm e _).trans_lt ?_
  rw [← dist_eq_norm]
  linarith only [dist_triangle_right z q p,mem_closedBall.mp h,mem_closedBall.mp hz,hr]

theorem section_estimate (e : I) (hs : |s| = 1) (hr : 0 < r)
    (h : q ∈ closedBall p (r/4)) (hz : z ∈ closedBall p (r/4))
    (ha : ∀ y ∈ ball 0 r, Germ a y)
    (hd : ∀ y ∈ ball 0 r, ‖fderiv ℝ a y‖ ≤ 4) (b : Field) :
    dist (sectionHeight e s p b z) (sectionHeight e s q a z) ≤
      dist (b (flat e (z-p))) (a (flat e (z-p))) + 5 * dist q p := by
  have ht := flat_inside e (mem_closedBall_self (show 0 ≤ r/4 by positivity)) hz hr
  have hu := flat_inside e h hz hr
  have hm := (convex_ball (0:SpatialPoint) r).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (ha y hy).diff) hd hu ht
  rw [← dist_eq_norm,← dist_eq_norm] at hm
  have he : dist (z-p) (z-q) = dist q p := by rw [dist_eq_norm,dist_eq_norm]; congr 1; abel
  have hx : dist (flat e (z-p)) (flat e (z-q)) ≤ dist q p := (flat_dist _ _ _).trans_eq he
  have h1 : dist ((z-p) e) ((z-q) e) ≤ dist q p := by
    rw [← he,dist_eq_norm,dist_eq_norm]
    exact PiLp.norm_apply_le _ _
  have h2 := dist_triangle (b (flat e (z-p))) (a (flat e (z-p))) (a (flat e (z-q)))
  unfold sectionHeight
  refine (dist_sub_sub_le _ _ _ _).trans ?_
  rw [Real.dist_eq (s * _),← mul_sub,abs_mul,hs,one_mul,← Real.dist_eq]
  linarith only [hm,hx,h1,h2]

theorem section_limit (e : I) (hs : |s| = 1) (hr : 0 < r)
    (hx : Tendsto x atTop (𝓝 p))
    (hg : ∀ n, ∀ y ∈ ball 0 r, Germ (G n) y)
    (hd : ∀ n, ∀ y ∈ ball 0 r, ‖fderiv ℝ (G n) y‖ ≤ 4)
    (hu : TendstoUniformlyOn G g atTop (closedBall 0 r)) :
    TendstoUniformlyOn (fun n => sectionHeight e s (x n) (G n))
      (sectionHeight e s p g) atTop (closedBall p (r/4)) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε/2) (by positivity),
    hx.eventually (closedBall_mem_nhds p (show 0 < r/4 by positivity)),
    hx.eventually (ball_mem_nhds p (show 0 < ε/10 by positivity))] with n hn hz hm y hy
  have hb := hn _ (ball_subset_closedBall (flat_inside e (mem_closedBall_self
    (show 0 ≤ r/4 by positivity)) hy hr))
  exact (section_estimate e hs hr hz hy (hg n) (hd n) g).trans_lt
    (by linarith only [hb,hm])

theorem section_plate (e : I) (hs : |s| = 1) (hr : 0 < r)
    (hx : Tendsto x atTop (𝓝 p)) (h0 : g 0 = 0) (hgs : Germ g 0)
    (hg : ∀ n, ∀ y ∈ ball 0 r, Germ (G n) y)
    (hd : ∀ n, ∀ y ∈ ball 0 r, ‖fderiv ℝ (G n) y‖ ≤ 4)
    (hu : TendstoUniformlyOn G g atTop (closedBall 0 r))
    (hb : ∀ n, ∀ z ∈ ball 0 r, z e = 0 →
      x n + z + (s * G n z) • spatialDirection e ∈ B (i n)) :
    Plate p B i e (r/4) (fun n => sectionHeight e s (x n) (G n)) (sectionHeight e s p g) := by
  have hmem := hx.eventually (closedBall_mem_nhds p (show 0 < r/4 by positivity))
  refine ⟨by positivity,section_centre _ _ _ h0,section_smooth _ _ _ hgs,
    section_pd _ _ _ hgs h0,?_,?_,section_limit e hs hr hx hg hd hu⟩
  · filter_upwards [hmem] with n hn z hz
    have hv : ContinuousAt (fun z : SpatialPoint => (z - x n) e) z :=
      (EuclideanSpace.proj (𝕜:=ℝ) e).continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const)
    have hw : ContinuousAt (fun y => flat e (y - x n)) z :=
      (flat_smooth e).continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const)
    have hi := (hg n _ (flat_inside e hn hz hr)).smooth.continuousAt
    exact (hv.sub (continuousAt_const.mul (hi.comp_of_eq hw rfl))).continuousWithinAt
  · filter_upwards [hmem] with n hn z hz
    rw [section_project]
    exact hb n _ (flat_inside e hn hz hr) (by simp [flat_apply])

end Sheets

end JSPPenrose.AMOuter.Curvature
