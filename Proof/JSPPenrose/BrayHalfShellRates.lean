import JSPPenrose.BrayHalfScaledJet

/-! The decay order supplies scale-invariant bounds on every fixed-ratio end annulus. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}
variable {X Y C t ρ : ℝ}
open scoped Matrix.Norms.Elementwise
variable {G F : TensorField} {A B ε : ℝ}


theorem scaled_decay (hs : 0 < t) (hs' : t ≤ 1) (hq : 0 < q)
    (hG : TensorDecay 2 q G) :
    ∃ C > (0:ℝ), ∀ᶠ R : ℝ in atTop, ∀ x : SpatialPoint, R*t ≤ ‖x‖ →
      Scaled G R (C*R^(-q)) x := by
  obtain ⟨D,hD,a,ha,h⟩ := hG
  refine ⟨D*t^(-(q+2)),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (a/t)] with R hR
  have hr : a < R*t := (div_lt_iff₀ hs).mp hR
  have hr' : 0 < R := lt_trans (by positivity) hR
  intro x hx n hn
  have hp : R^(-(q+(n:ℝ))) = R^(-q)/R^n := by
    rw [Real.rpow_neg hr'.le,Real.rpow_add_natCast hr'.ne',Real.rpow_neg hr'.le]
    ring
  have hnr : (n:ℝ) ≤ 2 := by exact_mod_cast hn
  refine (h n hn x (hr.trans_le hx)).trans ?_
  calc
    _ ≤ D * (R*t)^(-(q+(n:ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hx (by linarith)) hD.le
    _ = D * (R^(-q)/R^n * t^(-(q+(n:ℝ)))) := by rw [Real.mul_rpow hr'.le hs.le,hp]
    _ ≤ D * (R^(-q)/R^n * t^(-(q+2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hs hs' (by linarith)) (by positivity)) hD.le
    _ = _ := by ring

theorem rate_tendsto (hq : 0 < q) (A : ℝ) :
    Tendsto (fun R : ℝ => A*R^(-q)) atTop (𝓝 0) := by
  simpa only [mul_zero] using (tendsto_rpow_neg_atTop hq).const_mul A

theorem error_tendsto (hq : 1/2 < q) (A : ℝ) :
    Tendsto (fun R : ℝ => R*(A*R^(-q))^2) atTop (𝓝 0) := by
  refine (rate_tendsto (by linarith : 0 < 2*q-1) (A^2)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  rw [show -(2*q-1) = (1:ℝ)+((-q)+(-q)) by ring, Real.rpow_add hR,Real.rpow_one,Real.rpow_add hR]
  ring

theorem small_defect (hq : 1/2 < q) (hC : 0 < C) (he : 0 < ε) (A : ℝ) :
    ∀ᶠ R : ℝ in atTop, A*R^(-q) ≤ 1/100 ∧
      chargeError * (R*(A*R^(-q))^2) ≤ ε ∧
      (1051704*(A*R^(-q))/R^2)*R^2 ≤ ε/(4*C) ∧
      (1051704*(A*R^(-q))/R^2)^2 * R^5 * volume.real (band (1/2) 1) ≤ ε*(ε/(4*C)) := by
  have hr := rate_tendsto (show 0 < q by linarith) A
  have hs := error_tendsto hq A
  have hh := hs.const_mul chargeError
  have hi := hr.const_mul 1051704
  have hj := (hs.const_mul (1051704^2)).mul_const (volume.real (band (1/2) 1))
  simp only [mul_zero,zero_mul] at hh hi hj
  filter_upwards [eventually_gt_atTop (0:ℝ),hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100)),
    hh.eventually (gt_mem_nhds he),hi.eventually (gt_mem_nhds (by positivity : 0 < ε/(4*C))),
    hj.eventually (gt_mem_nhds (by positivity : 0 < ε*(ε/(4*C))))] with R hR h₁ h₂ h₃ h₄
  refine ⟨h₁.le,h₂.le,?_,?_⟩
  · rw [div_mul_cancel₀ _ (by positivity)]
    exact h₃.le
  convert h₄.le using 1
  field_simp

end JSPPenrose.BrayHalf.Shell
