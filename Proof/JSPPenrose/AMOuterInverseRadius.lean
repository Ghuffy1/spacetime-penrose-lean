import JSPPenrose.AMOuterInverseControl

/-! Each transverse point has a smooth inverse chart on a fixed ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff

namespace Inverse
variable {f g : Field} {x p z y : SpatialPoint} {L : Plane} {a b r R C : ℝ}
    {U : Set SpatialPoint}

theorem residual_cont (hf : Germ f (affineMap x 1 L (p,a))) :
    ContinuousAt (residual f x 1 L) (p,a) := by
  exact ((hf.smooth.continuousAt.comp (affine_smooth _ _ _ _).continuousAt).sub
    continuousAt_const).add (continuousAt_const.mul
      (((line_germ _ _).smooth.continuousAt.comp continuousAt_fst).add
        (continuousAt_const.mul continuousAt_snd)))

theorem Window.keeps_inside (hw : Window L f x R C) (hr : Radius R C r)
    (hg : g 0 = 0) (h : Graph L f x (ball 0 r) g) :
    Continuation.KeepsInside (admissible L f x) r g := by
  let U := closedBall (0:SpatialPoint) r ×ˢ Icc (-(4*r)) (4*r)
  let Y := affineMap x 1 L
  let d := fun q : Tube => denom L (grad f (Y q))
  let W := fun q : Tube => Wsq eye (grad f (Y q))
  have hc : IsCompact U := (isCompact_closedBall _ _).prod isCompact_Icc
  have hf (q : Tube) (hq : q ∈ U) : Germ f (Y q) := by
    have h1 : ‖q.1‖ ≤ r := by simpa using mem_closedBall.mp hq.1
    exact hw.smooth _ (hw.inside hr h1 (abs_le.mpr hq.2))
  have hd : ContinuousOn d U := fun q hq =>
    ((denom_germ L (hf q hq)).smooth.continuousAt.comp
      (affine_smooth _ _ _ _).continuousAt).continuousWithinAt
  have hs : ContinuousOn W U := fun q hq =>
    ((slope_germ (hf q hq)).smooth.continuousAt.comp
      (affine_smooth _ _ _ _).continuousAt).continuousWithinAt
  have hv : ContinuousOn (residual f x 1 L) U :=
    fun q hq => (residual_cont (hf q hq)).continuousWithinAt
  let V := U ∩ {q | 0 ≤ d q}
  let S := V ∩ {q | W q ≤ 9 * (d q)^2}
  let K := S ∩ (residual f x 1 L) ⁻¹' {0}
  have hv' : IsClosed V := hc.isClosed.isClosed_le continuousOn_const hd
  have hs' : IsClosed S := hv'.isClosed_le (hs.mono inter_subset_left)
    (continuousOn_const.mul ((hd.mono inter_subset_left).pow 2))
  have hk : IsClosed K := (hv.mono (inter_subset_left.trans inter_subset_left)
    ).preimage_isClosed_of_isClosed hs' isClosed_singleton
  refine ⟨K,hc.of_isClosed_subset hk (fun _ hq => hq.1.1.1),?_,?_⟩
  · intro q hq
    have h0 := hq.1.1.1
    have h1 : 0 ≤ d q := hq.1.1.2
    have h2 : W q ≤ 9 * (d q)^2 := hq.1.2
    have h3 : 0 < W q := Wsq_eye_pos _
    have h4 : 0 < d q := h1.lt_of_ne (fun he => by rw [← he] at h2; linarith)
    exact ⟨⟨hf q h0,h4,h2.trans_lt (mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos h4))⟩,
      hq.2⟩
  intro p hp
  have ha := at_of_open h isOpen_ball hp
  have hpr : ‖p‖ ≤ r := by simpa using (mem_ball.mp hp).le
  have hm := (branch_height h hg hr.pos hp).trans (mul_le_mul_of_nonneg_left hpr (by norm_num))
  refine ⟨⟨⟨⟨ball_subset_closedBall hp,abs_le.mp hm⟩,ha.base.2.1.le⟩,?_⟩,(h p hp).2.2⟩
  exact ha.factor.symm.trans_le (mul_le_mul_of_nonneg_right (hw.branch_slope hr h hg hp)
    (sq_nonneg _))

theorem Window.inverse (hw : Window L f x R C) (hr : Radius R C r) :
    ∃ g : Field, g 0 = 0 ∧ Graph L f x (ball 0 r) g := by
  apply (admissible_local L f x).over_ball _ hr.pos
  · exact fun _ ha ht _ hg h => hw.keeps_inside (hr.shrink hw.constant ha ht) hg h
  · constructor
    · rw [affine_zero]
      refine ⟨hw.smooth _ (mem_ball_self hw.positive),hw.initial,?_⟩
      exact hw.slope.trans_lt (mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos hw.initial))
    · simp [residual,affine_zero,line]

theorem radius_exists (hR : 0 < R) (hc : 0 < C) : ∃ r, Radius R C r := by
  let r := min (R / 30) (min (1/5) (1/(512*C)))
  have h : 0 < r := by unfold r; positivity
  have h₁ : r ≤ R/30 := min_le_left _ _
  have h₂ : r ≤ min (1/5) (1/(512*C)) := min_le_right _ _
  refine ⟨r,h,by linarith,by linarith [(le_min_iff.mp h₂).1],?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (le_min_iff.mp h₂).2

end Inverse

end JSPPenrose.AMOuter.Curvature
