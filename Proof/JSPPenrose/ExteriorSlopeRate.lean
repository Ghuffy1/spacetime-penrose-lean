import JSPPenrose.ExteriorSlopeLocal

/-! Inverse-square decay by the local estimate on a ball with radius half the distance to the origin. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {A : TensorField} {p : SpatialPoint} {R b F : ℝ} {u : SpatialPoint → ℝ}

def rateConstant (K C : ℝ) := 8040*C + 16080*K

theorem scale_power {r : ℝ} (hr : 0 < r) : r*r^(-(3/2:ℝ)) = r^(-(1/2:ℝ)) := by
  calc
    _ = r^(1:ℝ)*r^(-(3/2:ℝ)) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hr]; norm_num

theorem estimate_eq {r : ℝ} (hr : 0 < r) (K C : ℝ) :
    estimate K (C/r) (r*r^(-(3/2:ℝ))) = rateConstant K C/r := by
  have h : (r^(-(1/2:ℝ)))^2 = r⁻¹ := by
    rw [← Real.rpow_mul_natCast hr.le,show -(1/2:ℝ)*(↑(2:ℕ)) = -1 by norm_num,
      Real.rpow_neg_one]
  rw [estimate,scale_power hr,h,rateConstant]
  ring

theorem jet_rate {C K s : ℝ} {f z : SpatialPoint → ℝ} (hK : 0 < K) (hC : 0 < C)
    (hb : ∀ y : SpatialPoint, s < ‖y‖ → JetBound A f z y K (radial (3/2) y))
    (hv : ∀ y : SpatialPoint, s < ‖y‖ → |z y| ≤ C/‖y‖ ∧ ‖grad f y‖ ≤ C/‖y‖) :
    ∃ s' > (0:ℝ), ∀ x : SpatialPoint, s' < ‖x‖ →
      jetSize f z x ≤ 8 * rateConstant K C / ‖x‖^2 := by
  have hl := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).eventually
    (gt_mem_nhds (threshold_pos hK))
  have hc : Tendsto (fun r : ℝ => rateConstant K C/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨t,ht⟩ := eventually_atTop.1 (hl.and (hc.eventually (gt_mem_nhds (threshold_pos hK))))
  let a := max 1 (max s t)
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨2*a,by positivity,fun x hx => ?_⟩
  let r := ‖x‖/2
  have ha' : a < r := (lt_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((mul_comm a 2).trans_lt hx)
  have hr := ha.trans ha'
  have h₁ : s < r := (le_max_of_le_right (le_max_left _ _)).trans_lt ha'
  have h₂ : t ≤ r := (le_max_of_le_right (le_max_right _ _)).trans ha'.le
  have hm (y) (hy : y ∈ closedBall x r) : r ≤ ‖y‖ := by
    have hr' : 2*r = ‖x‖ := mul_div_cancel₀ _ two_ne_zero
    linarith only [hr',norm_sub_norm_le y x, norm_sub_norm_le x y,
      (norm_sub_rev x y).trans_le (mem_closedBall_iff_norm.mp hy)]
  have hw (y) (hy : y ∈ closedBall x r) := h₁.trans_le (hm y hy)
  have hval (y) (hy : y ∈ closedBall x r) :
      |z y| ≤ C/r ∧ ‖grad f y‖ ≤ C/r :=
    let h := div_le_div_of_nonneg_left hC.le hr (hm y hy)
    ⟨(hv y (hw y hy)).1.trans h,(hv y (hw y hy)).2.trans h⟩
  obtain ⟨h₃,h₄⟩ := ht r h₂
  have h₅ := local_jet_size (B:=radial (3/2)) (b:=r^(-(3/2:ℝ))) hr hK
    (div_pos hC hr) (Real.rpow_nonneg hr.le _)
    (by rw [scale_power hr]; exact le_of_lt h₃)
    (by rw [estimate_eq hr]; exact h₄) (fun y hy => hb y (hw y hy)) hval
    (fun y hy => ⟨(radial_pos _ (hr.trans_le (hm y hy))).le,
      Real.rpow_le_rpow_of_nonpos hr (hm y hy) (by norm_num)⟩)
  rw [estimate_eq hr,← mul_div_assoc] at h₅
  have he := (le_div_iff₀ hr).mp h₅
  apply (le_div_iff₀ (sq_pos_of_pos (show 0 < ‖x‖ by linarith only [hx,ha]))).mpr
  unfold r at he
  linarith only [he]

end JSPPenrose.FixedProfileJet.Exterior
