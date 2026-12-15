import JSPPenrose.ExteriorComparisonPoint

/-! A single outer-radius-independent constant controls the signed second field by the chosen radial power. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {r d m ν : ℝ}

theorem annulus_estimate (D : Parameters) (C s : ℝ) (hd : 0 < d) (hr : 1 ≤ r)
    (hm : 0 < m) (hν : 0 < ν) (p : ℝ) (g : SpatialPoint → ℝ)
    (hg : ∀ y : SpatialPoint, 1 ≤ ‖y‖ → ContDiffAt ℝ 2 g y)
    (hlo : ∀ y : SpatialPoint, 1 ≤ ‖y‖ → radial d y ≤ g y) :
    ∃ B > (0:ℝ), ∀ U : Fields, ∀ R : ℝ,
      ContinuousOn U.z (annulus r R) →
      (∀ y ∈ annulus r R, ‖y‖ = R → U.z y = 0) →
      (∀ y : SpatialPoint, r ≤ ‖y‖ → ‖y‖ < R →
        D.Solves U y ∧ |U.z y| ≤ C ∧ W U.f y ≤ radial d y ∧
        -(radial (1+p/2) y)^2 < strength (D.A U) U.f U.z s m y ∧
        L (D.A U) g y < -ν * radial (p+2) y) →
      ∀ x : SpatialPoint, r ≤ ‖x‖ → ‖x‖ < R → s * U.z x ≤ B * g x := by
  let H := cap s m C
  let K := max (H / r^(-d)) (max (H*m^2) (H*m^2 / ν))
  have h0 : 0 < r^(-d) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hr) _
  have hK : 0 < K := lt_max_of_lt_left (div_pos (Real.exp_pos _) h0)
  have hi : H ≤ K * r^(-d) := (div_le_iff₀ h0).mp (le_max_left _ _)
  have hx₁ : H*m^2 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hx₂ : H*m^2 ≤ K * ν := (div_le_iff₀ hν).mp (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨K/m,div_pos hK hm,?_⟩
  intro U R hc hout h x hx hx'
  have hle : comparison U.f U.z s m x ≤ 1 + K * g x := by
    refine annulus_compare (A:=D.A U) (r:=r) (R:=R) (g:=fun y => 1 + K * g y)
      (e:=fun y => Real.exp (m * (s*U.z y)) - 1) ?_ ?_ ?_ ?_ ?_ ?_ hx hx'
    · exact (Real.continuous_exp.comp_continuousOn
        ((continuousOn_const (c:=m)).mul ((continuousOn_const (c:=s)).mul hc))).sub continuousOn_const
    · intro y hy eq
      simp [hout y hy eq]
    · intro y eq hy
      obtain ⟨_,hz,hw,_⟩ := h y eq.ge hy
      refine (comparison_bound hm hz (hw.trans (radial_le_one hd (hr.trans eq.ge)))).trans ?_
      have ha := hlo y (hr.trans eq.ge)
      rw [radial,eq] at ha
      exact (hi.trans (mul_le_mul_of_nonneg_left ha hK.le)).trans (le_add_of_nonneg_left zero_le_one)
    · intro y lo up
      obtain ⟨_,hz,hw,_⟩ := h y lo up
      exact le_trans (sub_le_sub_left (add_le_add_right (mul_le_mul_of_nonneg_left
        (hlo y (hr.trans lo)) hK.le) _) _) (comparison_edge (U:=U) hd (hr.trans lo) hz hw hm hx₁)
    · intro y lo up
      have sol := (h y lo up).1
      exact ⟨comparison_C2 sol.first sol.second _ _,
        contDiffAt_const.add (contDiffAt_const.mul (hg y (hr.trans lo)))⟩
    · intro y lo up
      obtain ⟨sol,hz,hw,hb,hL⟩ := h y lo.le up
      exact ⟨sol.elliptic,compare_point (hg y (hr.trans lo.le)) sol hd (hr.trans lo.le) hz hw hm hb hL hK hx₂⟩
  have b := (comparison_lower.trans hle)
  rw [div_mul_eq_mul_div,le_div_iff₀ hm]
  linarith only [b]

end JSPPenrose.FixedProfileJet.Exterior
