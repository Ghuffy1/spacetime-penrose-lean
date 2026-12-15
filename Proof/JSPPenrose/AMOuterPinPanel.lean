import JSPPenrose.AMOuterSliceLimit

/-! Coordinate sections of converging inverse graphs, with their first-order control retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric Higher
open scoped Topology ContDiff
namespace Pinning

open Sheets
variable {p q z w : SpatialPoint} {x : ℕ → SpatialPoint}
    {e : I} {r s : ℝ} {g : Field} {G A : Seq}
    {B : ℕ → Set SpatialPoint} {i : ℕ → ℕ} {a : Field}

def AffineAlong (e : I) (a : Field) : Prop :=
  ∀ (z : SpatialPoint) (t : ℝ), a (z + t • spatialDirection e) = a z + t

def ControlledSlope (p : SpatialPoint) (r : ℝ) (a : Field) : Prop :=
  ∀ z ∈ closedBall p r, ∀ w ∈ closedBall p r, dist (a z) (a w) ≤ 5 * dist z w

theorem affine_along (e : I) (s : ℝ) (p : SpatialPoint) (g : Field) :
    AffineAlong e (sectionHeight e s p g) := by
  intro z t
  have h : flat e (z + t • spatialDirection e - p) = flat e (z-p) := by
    ext j
    by_cases h : j = e <;> simp [flat_apply,direction_entry,eye,h]
  simp only [sectionHeight,h,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,
    direction_entry,eye,if_true]
  ring

theorem section_slope (e : I) (hs : |s| = 1) (hr : 0 < r)
    (hq : q ∈ closedBall p (r/4))
    (hg : ∀ y ∈ ball 0 r, Germ g y) (hd : ∀ y ∈ ball 0 r, ‖fderiv ℝ g y‖ ≤ 4) :
    ControlledSlope p (r/4) (sectionHeight e s q g) := by
  intro z hz w hw
  have hm := (convex_ball (0:SpatialPoint) r).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hg y hy).diff) hd (flat_inside e hq hw hr) (flat_inside e hq hz hr)
  rw [← dist_eq_norm,← dist_eq_norm] at hm
  have he : dist (z-q) (w-q) = dist z w := by rw [dist_eq_norm,dist_eq_norm]; congr 1; abel
  have hx := (flat_dist e _ _).trans_eq he
  have h1 : dist ((z-q) e) ((w-q) e) ≤ dist z w := by
    rw [← he,dist_eq_norm,dist_eq_norm]; exact PiLp.norm_apply_le _ _
  unfold sectionHeight
  refine (dist_sub_sub_le _ _ _ _).trans ?_
  rw [Real.dist_eq (s * _),← mul_sub,abs_mul,hs,one_mul,← Real.dist_eq]
  linarith only [hm,hx,h1]

structure Panel (p : SpatialPoint) (B : ℕ → Set SpatialPoint)
    (i : ℕ → ℕ) (e : I) (r : ℝ) (A : Seq) (a : Field) : Prop extends Plate p B i e r A a where
  affine : ∀ n, AffineAlong e (A n)
  vertical : AffineAlong e a
  lip : ∀ᶠ n in atTop, ControlledSlope p r (A n)
  charts : ∃ (s R : ℝ) (x : ℕ → SpatialPoint) (G : Seq) (g : Field),
    |s| = 1 ∧ 0 < R ∧ Tendsto x atTop (𝓝 p) ∧ Germ g 0 ∧
    (∀ n, ∀ z ∈ ball 0 R, Germ (G n) z) ∧
    TendstoUniformlyOn (fun n => fderiv ℝ (G n)) (fderiv ℝ g) atTop (ball 0 R) ∧
    A = (fun n => sectionHeight e s (x n) (G n)) ∧ a = sectionHeight e s p g

theorem panel (e : I) (hs : |s| = 1) (hr : 0 < r)
    (hx : Tendsto x atTop (𝓝 p)) (h0 : g 0 = 0) (hgs : Germ g 0)
    (hg : ∀ n, ∀ y ∈ ball 0 r, Germ (G n) y)
    (hd : ∀ n, ∀ y ∈ ball 0 r, ‖fderiv ℝ (G n) y‖ ≤ 4)
    (hu : TendstoUniformlyOn G g atTop (closedBall 0 r))
    (hv : TendstoUniformlyOn (fun n => fderiv ℝ (G n)) (fderiv ℝ g) atTop (ball 0 r))
    (hb : ∀ n, ∀ z ∈ ball 0 r, z e = 0 →
      x n + z + (s * G n z) • spatialDirection e ∈ B (i n)) :
    Panel p B i e (r/4) (fun n => sectionHeight e s (x n) (G n)) (sectionHeight e s p g) :=
  ⟨section_plate e hs hr hx h0 hgs hg hd hu hb,fun _ => affine_along _ _ _ _,
    affine_along _ _ _ _,
    (hx.eventually (closedBall_mem_nhds p (show 0 < r/4 by positivity))).mono fun n hn =>
      section_slope e hs hr hn (hg n) (hd n),s,r,x,G,g,hs,hr,hx,hgs,hg,hv,rfl,rfl⟩

end Pinning

end JSPPenrose.AMOuter.Curvature
