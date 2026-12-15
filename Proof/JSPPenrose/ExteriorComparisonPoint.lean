import JSPPenrose.ExteriorExpBound

/-! Pointwise comparison with a multiple of a radial inverse power. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {D : Parameters} {U : Fields} {x : SpatialPoint} {r R d C m s ν K : ℝ}

theorem radial_le_one (hd : 0 < d) (hx : 1 ≤ ‖x‖) : radial d x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hd.le)

theorem Parameters.Solves.elliptic (h : D.Solves U x) :
    (D.A U x).PosDef :=
  tracePrincipal_posDef _ h.positive.inv D.n D.hn _

theorem compare_point {g : SpatialPoint → ℝ} {p : ℝ} (hg : ContDiffAt ℝ 2 g x)
    (h : D.Solves U x) (hd : 0 < d) (hx : 1 ≤ ‖x‖)
    (hz : |U.z x| ≤ C) (hw : W U.f x ≤ radial d x) (hm : 0 < m)
    (hb : -(radial (1+p/2) x)^2 < strength (D.A U) U.f U.z s m x)
    (hL : L (D.A U) g x < -ν * radial (p+2) x)
    (hK : 0 < K) (hcost : cap s m C * m^2 ≤ K * ν) :
    L (D.A U) (fun y => 1 + K * g y) x <
      L (D.A U) (comparison U.f U.z s m) x := by
  have hpos := zero_lt_one.trans_le hx
  have hn := (radial_pos (p+2) hpos).le
  have hc : comparison U.f U.z s m x ≤ cap s m C :=
    comparison_bound hm hz (hw.trans (radial_le_one hd hx))
  have hp : 0 < comparison U.f U.z s m x := Real.exp_pos _
  rw [radial_sq,show 2*(1+p/2) = p+2 by ring] at hb
  rw [L_offset _ hg,comparison_identity _ h.first h.second _ _ hm.ne']
  have hh := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans hcost) hn
  have ht := mul_lt_mul_of_pos_left hb (mul_pos hp (sq_pos_of_pos hm))
  linarith only [hh,ht,mul_lt_mul_of_pos_left hL hK]

theorem comparison_edge (hd : 0 < d) (hx : 1 ≤ ‖x‖)
    (hz : |U.z x| ≤ C) (hw : W U.f x ≤ radial d x) (hm : 0 < m)
    (hcost : cap s m C * m^2 ≤ K) :
    comparison U.f U.z s m x - (1 + K * radial d x) ≤ Real.exp (m * (s*U.z x)) - 1 := by
  have h := comparison_difference hm hz (hw.trans (radial_le_one hd hx)) s
  have hK := (mul_le_mul_of_nonneg_right hcost (W_nonneg U.f x)).trans
    (mul_le_mul_of_nonneg_left hw ((mul_nonneg (Real.exp_pos _).le (sq_nonneg _)).trans hcost))
  linarith only [h,hK]

end JSPPenrose.FixedProfileJet.Exterior
