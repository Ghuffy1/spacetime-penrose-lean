import JSPPenrose.ExteriorAbsorbDrift

/-! An inverse-square field with subcritical linear drift has inverse-cube first derivatives throughout the exterior. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {ι : Type} [Fintype ι] {V : ι → SpatialPoint → ℝ} {A : TensorField}

theorem drift_rate (ha : SlopeEnd A) {B : ℝ} (hb : 0 < B)
    (hc : ∀ᶠ x in cocompact SpatialPoint, ∀ i, ContDiffAt ℝ 2 (V i) x)
    (hv : ∀ᶠ x in cocompact SpatialPoint, ∀ i, |V i x| ≤ B/‖x‖^2)
    (he : ∀ᶠ x in cocompact SpatialPoint, ∀ i,
      |L A (V i) x| ≤ (1/100000:ℝ) * (1/‖x‖^4 + vSize V x / ‖x‖)) :
    ∀ᶠ x in cocompact SpatialPoint, vSize V x ≤ 20000*(4*B+1) / ‖x‖^3 := by
  filter_upwards [ha,far_ball hc,far_ball hv,far_ball he,
    tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hA hC hV hE hx
  have h₀ : ContinuousOn (vSize V) (closedBall x (‖x‖/2)) := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.norm
    exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
      ((hC y hy i).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  rcases (vSize_nonneg V x).eq_or_lt with h|h
  · rw [← h]; positivity
  obtain ⟨y,s,hs,hs',hy,hx',sub,hh⟩ := select_center (half_pos hx) h₀ h
  have hy' := hA y s hs hs' sub
  let F := 1/‖x‖^4 + vSize V y/(10000*‖x‖)
  let m := 4*B/‖x‖^2/s^2
  have hf : 0 ≤ F := by unfold F; positivity
  have hm : 0 < m := by unfold m; positivity
  have ht (i) : SlopeTest A y s m F (V i) := by
    refine ⟨hm,hf,fun z hz => hC z (sub hz) i,fun z hz => ?_,fun z hz => ?_⟩
    · have he' := half_norm (sub hz)
      have hn := show 0 < ‖z‖ by linarith only [hx,he']
      unfold m
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]
      apply (hV z (sub hz) i).trans
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le he' 2) hb.le]
    exact (hE z (sub hz) i).trans (drift_bound hx (half_norm (sub hz))
      (vSize_nonneg V z) (hh z hz))
  refine absorb_drift hx hs (by linarith only [hs',hx]) hy.le hb hx' ?_
  refine (pi_norm_le_iff_of_nonneg (show 0 ≤ 2010 * (m+F) * s by positivity)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  exact ((fderiv ℝ (V i) y).unit_le_opNorm _ (unit_direction j).le).trans (hy'.gradient (ht i))

end JSPPenrose.FixedProfileJet.Exterior
