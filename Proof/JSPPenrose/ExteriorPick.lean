import JSPPenrose.ExteriorInteriorSlope

/-! Selection by distance to the boundary times size, on a ball whose radius can vary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

theorem select_center {H : SpatialPoint → ℝ} {x : SpatialPoint} {r : ℝ}
    (hr : 0 < r) (hc : ContinuousOn H (closedBall x r)) (hx : 0 < H x) :
    ∃ y : SpatialPoint, ∃ d : ℝ, 0 < d ∧ d ≤ r ∧ 0 < H y ∧
      r*H x ≤ 2*d*H y ∧ closedBall y d ⊆ closedBall x r ∧
      ∀ z ∈ closedBall y d, H z ≤ 2*H y := by
  let δ := fun y => r - dist y x
  have hδ : Continuous δ := continuous_const.sub (continuous_id.dist continuous_const)
  obtain ⟨y,hy,hm⟩ := (isCompact_closedBall x r).exists_isMaxOn
    ⟨x,mem_closedBall_self hr.le⟩ (hδ.continuousOn.mul hc)
  have hm' : r * H x ≤ δ y * H y := by
    have hh : δ x * H x ≤ δ y * H y := hm (mem_closedBall_self hr.le)
    simpa only [show δ x = r by simp [δ]] using hh
  have hp := (mul_pos hr hx).trans_le hm'
  have hy' : 0 ≤ δ y := sub_nonneg.mpr (mem_closedBall.mp hy)
  have h : 0 < H y := pos_of_mul_pos_right hp hy'
  let d := δ y / 2
  have hd : 0 < d := half_pos (pos_of_mul_pos_left hp h.le)
  have eq : 2*d = δ y := mul_div_cancel₀ _ (two_ne_zero)
  have hm'' (z) (hz : z ∈ closedBall y d) : d ≤ δ z := by
    have eq' : 2*d = r - dist y x := eq
    change d ≤ r - dist z x
    linarith only [eq',dist_triangle z y x,mem_closedBall.mp hz]
  have hs : closedBall y d ⊆ closedBall x r := fun z hz =>
    mem_closedBall.mpr (sub_nonneg.mp (hd.le.trans (hm'' z hz)))
  have hdr : d ≤ r := by
    have eq' : 2*d = r - dist y x := eq
    linarith only [eq',dist_nonneg (x:=y) (y:=x),hr]
  refine ⟨y,d,hd,hdr,h,by rwa [eq],hs,fun z hz => ?_⟩
  refine le_of_mul_le_mul_left (a:=δ z) ?_ (hd.trans_le (hm'' z hz))
  have hmax : δ z * H z ≤ δ y * H y := hm (hs hz)
  rw [← eq] at hmax
  linarith only [hmax,mul_le_mul_of_nonneg_right (hm'' z hz) h.le]

end JSPPenrose.FixedProfileJet.Exterior
