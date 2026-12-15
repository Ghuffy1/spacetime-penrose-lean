import JSPPenrose.ExteriorHalfScale
import JSPPenrose.ExteriorSlowFirst

/-! Apply the interior gradient inequality on balls at a far end and at fixed unit scale. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {d : SpatialPoint → ℝ} {D : Parameters} {U : Fields}

def SlopeEnd (A : TensorField) : Prop :=
  ∀ᶠ x in cocompact SpatialPoint, ∀ y : SpatialPoint, ∀ r : ℝ, 0 < r → r ≤ ‖x‖/2 →
    closedBall y r ⊆ closedBall x (‖x‖/2) → SlopeBall A y r

theorem FieldRates.slope_end (h : FieldRates d D U) : SlopeEnd (D.A U) := by
  have h₁ := h.principal.value.value
  rw [mat_flat] at h₁
  have h₂ := h₁.eventually (ball_mem_nhds (1:CovariantTensor) (show 0 < (1:ℝ)/1000 by norm_num))
  have h₃ (i : SpatialIndex) := ((h.principal.slope i).value.lower
    (show (1:ℝ) < 3/2 by norm_num)).half_bound zero_le_one
    (show 0 < (1:ℝ)/3000 by norm_num)
  filter_upwards [far_ball h₂,far_ball h.principal.value.diff,eventually_all.mpr h₃,
    tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hv hd hs hx
  intro y r hr hr' sub
  refine slope_of_derivative (C:=(1/3000)/‖x‖) hr (by positivity) ?_
    (fun z hz => (mem_ball_iff_norm.mp (hv z (sub hz))).le)
    (fun z hz => hd z (sub hz)) ?_
  · rw [← mul_div_assoc,div_le_iff₀ hx]
    linarith only [hr',hx]
  intro z hz i
  simpa only [Real.rpow_one] using hs i z (sub hz)

theorem SlopeEnd.unit_gain {A : TensorField} {f : SpatialPoint → ℝ} {p : ℝ}
    (h : SlopeEnd A) (hp : 0 ≤ p)
    (hc : ∀ᶠ x in cocompact SpatialPoint, ContDiffAt ℝ 2 f x)
    (hf : EndSmall p f) (hl : EndSmall p (L A f)) : EndSmall p (fderiv ℝ f) := by
  apply small_by_rate
  intro δ hδ
  have hs := show 0 < δ/4020 by positivity
  filter_upwards [h,far_ball hc,hf.half_bound hp hs,hl.half_bound hp hs,
    tendsto_norm_cocompact_atTop.eventually_gt_atTop 2] with x hx hC hb hL hr
  have hx₀ := (by linarith only [hr] : 0 < ‖x‖)
  have h1 := (by linarith only [hr] : 1 ≤ ‖x‖/2)
  have sub := closedBall_subset_closedBall (x:=x) h1
  let m := (δ/4020) / ‖x‖^p
  have hm : 0 < m := by unfold m; positivity
  have ht : SlopeTest A x 1 m m f := by
    refine ⟨hm,hm.le,fun y hy => hC y (sub hy),fun y hy => ?_,fun y hy => ?_⟩
    · rw [one_pow,mul_one]
      exact hb y (sub hy)
    exact hL y (sub hy)
  refine ((hx x 1 zero_lt_one h1 sub).gradient ht).trans_eq ?_
  unfold m
  ring

end JSPPenrose.FixedProfileJet.Exterior
