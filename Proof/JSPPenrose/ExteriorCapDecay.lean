import JSPPenrose.ExteriorCapContact

/-! A capillary trace barrier with a constant depending only on the inner radius and trace bound. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {D : Parameters} {U : Fields} {q : ℝ}

theorem cap_decay {r C d : ℝ} (hr : 0 < r) (hC : 0 < C) (hd : 0 < d) (hτ : 0 < D.τ)
    (ht : Tendsto U.f (cocompact SpatialPoint) (𝓝 0))
    (hb : ∀ x : SpatialPoint, |D.τ * U.f x| ≤ C)
    (he : ∀ x : SpatialPoint, r ≤ ‖x‖ → radialCondition d U.g x ∧ (U.g x).PosDef ∧
      ContDiffAt ℝ 2 U.f x ∧ L (D.A U) U.f x = D.firstRhs U x)
    (x : SpatialPoint) (hx : r ≤ ‖x‖) :
    |D.τ * U.f x| ≤ (C*r^d) * radial d x := by
  let b := C*r^d
  have hb' : 0 < b := mul_pos hC (Real.rpow_pos_of_pos hr _)
  have comp (s : ℝ) (hs : |s| = D.τ) : s * U.f x ≤ b * radial d x := by
    have hs' := abs_pos.mp (hs.trans_gt hτ)
    apply exterior_max (u:=fun y => s * U.f y) (v:=fun y => b * radial d y)
      (r:=r) _ _ _ _ _ hx
    · intro y hy
      exact continuousAt_const.mul (he y hy).2.2.1.continuousAt
    · intro y hy
      exact continuousAt_const.mul (radial_smooth _ (hr.trans_le hy)).continuousAt
    · intro y hy
      have h : |s * U.f y| = |D.τ * U.f y| := by rw [abs_mul,abs_mul,hs,abs_of_pos hτ]
      refine (le_abs_self _).trans (h.trans_le ((hb y).trans_eq ?_))
      rw [radial,hy,Real.rpow_neg hr.le]
      exact (mul_inv_cancel_right₀ (Real.rpow_pos_of_pos hr d).ne' C).symm
    · simpa only [mul_zero,sub_zero] using (ht.const_mul s).sub ((radial_zero hd).const_mul b)
    · intro y hy hpos
      obtain ⟨a,g,f,h⟩ := he y hy.le
      have hp := (mul_pos hb' (radial_pos d (hr.trans hy))).trans hpos
      exact no_cap_contact (hr.trans hy) hs' hb' hd a hτ g f h hp
  apply abs_le.mpr
  constructor
  · have h := comp (-D.τ) (by rw [abs_neg,abs_of_pos hτ])
    rw [neg_mul] at h
    exact neg_le.mp h
  · exact comp D.τ (abs_of_pos hτ)

end JSPPenrose.FixedProfileJet.Exterior
