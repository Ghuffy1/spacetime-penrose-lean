import JSPPenrose.AMOuterInverseJet
import JSPPenrose.AMOuterInverseDistance

/-! An inverse chart cannot lose transversality before a fixed radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff

namespace Inverse
variable {f g : Field} {x p z y : SpatialPoint} {L : Plane} {a b r R C : ℝ}
    {U : Set SpatialPoint}

def slopeSq (g : Field) : Field := fun p => Wsq eye (grad g p)

theorem slope_derivative (hg : Germ g p) (hc : 0 < C)
    (hs : Wsq eye (grad g p) ≤ 16) (hk : origCurv g p ≤ C^2) :
    ‖fderiv ℝ (slopeSq g) p‖ ≤ 512*C := by
  have he : grad (slopeSq g) p = (2:ℝ) • mv (hess g p) (grad g p) := by
    have hg' := germ_d₁ (F:=grad g) (G:=grad g) hg.pdiff hg.pdiff
    ext i
    unfold grad slopeSq
    simp_rw [Wsq_eye]
    rw [pd_add (germ_const _ _) hg',pd_const,zero_add,grad_d₁ hg]
    rfl
  have hh := (curvature_coercive hg).trans (mul_le_mul
    (pow_le_pow_left₀ (Wsq_eye_pos _).le hs 3) hk (size_data hg).1 (by positivity))
  have hq : d₁ (grad g p) (grad g p) ≤ 16 := by rw [Wsq_eye] at hs; linarith
  apply deriv_bound (by positivity)
  rw [he,d₁_smul_left,d₁_smul_right]
  have hm := (mv_cs (hess g p) (grad g p)).trans
    (mul_le_mul hh hq (d₁_nonneg _) (by positivity))
  linarith

structure Window (L : Plane) (f : Field) (x : SpatialPoint) (R C : ℝ) : Prop where
  positive : 0 < R
  constant : 0 < C
  smooth : ∀ y ∈ ball x R, Germ f y
  curvature : ∀ y ∈ ball x R, |f y - f x| ≤ 1 → origCurv f y ≤ C^2
  initial : 0 < denom L (grad f x)
  slope : Wsq eye (grad f x) ≤ 8 * denom L (grad f x)^2

structure Radius (R C r : ℝ) : Prop where
  pos : 0 < r
  space : 15*r < R
  time : 5*r ≤ 1
  small : 512*C*r ≤ 1

theorem Radius.shrink (h : Radius R C r) (hc : 0 < C) (ha : 0 < a) (hle : a ≤ r) :
    Radius R C a :=
  ⟨ha,by linarith [h.space],by linarith [h.time],
    (mul_le_mul_of_nonneg_left hle (by positivity)).trans h.small⟩

theorem branch_height (h : Graph L f x (ball 0 r) g) (hg : g 0 = 0)
    (hr : 0 < r) (hp : p ∈ ball 0 r) : |g p| ≤ 4 * ‖p‖ := by
  have h' := (convex_ball (0:SpatialPoint) r).norm_image_sub_le_of_norm_fderiv_le
    (f:=g) (fun z hz => (h z hz).1.diff)
    (fun z hz => (at_of_open h isOpen_ball hz).derivative) (mem_ball_self hr) hp
  simpa only [hg,sub_zero,Real.norm_eq_abs] using h'

theorem Window.inside (hw : Window L f x R C) (hr : Radius R C r) (hp : ‖p‖ ≤ r)
    (ha : |a| ≤ 4*r) : affineMap x 1 L (p,a) ∈ ball x R := by
  rw [mem_ball]; linarith [spatial_bound L x p a,hr.space]

theorem Window.branch_curvature (hw : Window L f x R C) (hr : Radius R C r)
    (h : Graph L f x (ball 0 r) g) (hg : g 0 = 0)
    (hp : p ∈ ball 0 r) : origCurv g p ≤ C^2 := by
  have ht := branch_height h hg hr.pos hp
  have hpr : ‖p‖ ≤ r := by simpa using (mem_ball.mp hp).le
  rw [(at_of_open h isOpen_ball hp).curvature]
  apply hw.curvature _ (hw.inside hr hpr (by linarith : |g p| ≤ 4*r))
  have he := (h p hp).2.2
  unfold residual at he
  change |f (affineMap x 1 L (p,g p)) - f x| ≤ 1
  have ha := abs_le.mp (actual_time_bound L p (g p))
  exact abs_le.mpr ⟨by linarith [hr.time],by linarith [hr.time]⟩

theorem Window.branch_slope (hw : Window L f x R C) (hr : Radius R C r)
    (h : Graph L f x (ball 0 r) g) (hg : g 0 = 0) (hp : p ∈ ball 0 r) :
    Wsq eye (grad g p) ≤ 9 := by
  have h0 : (0:SpatialPoint) ∈ ball 0 r := mem_ball_self hr.pos
  have hA := at_of_open h isOpen_ball h0
  have hfac := hA.factor
  rw [show place x L g 0 = x by unfold place; rw [hg,affine_zero]] at hfac
  have hstart : slopeSq g 0 ≤ 8 :=
    (mul_le_mul_iff_left₀ (sq_pos_of_pos hw.initial)).mp (hfac.trans_le hw.slope)
  have h' := (convex_ball (0:SpatialPoint) r).norm_image_sub_le_of_norm_fderiv_le
    (f:=slopeSq g) (fun z hz => (slope_germ (h z hz).1).diff)
    (fun z hz => slope_derivative (h z hz).1 hw.constant
      (at_of_open h isOpen_ball hz).slope_bound.le (hw.branch_curvature hr h hg hz)) h0 hp
  rw [Real.norm_eq_abs,sub_zero] at h'
  have hpr : ‖p‖ ≤ r := by simpa using (mem_ball.mp hp).le
  have hsmall := (mul_le_mul_of_nonneg_left hpr
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 512) hw.constant.le)).trans hr.small
  change slopeSq g p ≤ 9
  linarith [(abs_le.mp h').2]

end Inverse

end JSPPenrose.AMOuter.Curvature
