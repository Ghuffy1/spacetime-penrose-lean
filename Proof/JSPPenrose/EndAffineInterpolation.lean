import JSPPenrose.ExhaustionEndDecay

/-! A quantitative interpolation bound at every scale, including scales that shrink with distance to a moving boundary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.EndBarrier
open Set Filter Metric Elliptic
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise


open FixedAxisFreezing

theorem derivative_estimate {f : SpatialPoint → ℝ} {x : SpatialPoint}
    {s A E : ℝ} (hs : 0 < s) (ha : 0 ≤ A) (he : 0 ≤ E)
    (hf : ∀ y ∈ closedBall x s, DifferentiableAt ℝ f y)
    (ho : ∀ y ∈ closedBall x s, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ E)
    (hb : ∀ y ∈ closedBall x s, |f y| ≤ A*s) :
    ‖fderiv ℝ f x‖ ≤ 2*A+E := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let y := x + s • v
  have sep : y-x = s • v := add_sub_cancel_left _ _
  have len : ‖y-x‖ = s := by rw [sep,norm_smul,Real.norm_eq_abs,abs_of_pos hs,hv,mul_one]
  have hit : y ∈ closedBall x s := by rw [mem_closedBall,dist_eq_norm,len]
  have err := (convex_closedBall x s).norm_image_sub_le_of_norm_fderiv_le' hf ho
    (mem_closedBall_self hs.le) hit
  have step : ‖fderiv ℝ f x (y-x)‖ ≤ s * (2*A+E) := by
    have e := norm_sub_le (f y) (f x)
    have eu := hb x (mem_closedBall_self hs.le)
    have ey := hb y hit
    rw [len] at err
    have tr := norm_sub_le (f y - f x) (f y - f x - fderiv ℝ f x (y-x))
    rw [sub_sub_cancel] at tr
    simp only [Real.norm_eq_abs] at e err tr ⊢
    linarith only [err,tr,e,eu,ey]
  rw [sep,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hs] at step
  exact le_of_mul_le_mul_left step hs

def affineCost (C α : ℝ) := 2*(6*C/(1-(1/2:ℝ)^α)) + 4*C*(2:ℝ)^(1+α)

theorem cost_nonneg {C α : ℝ} (hc : 0 ≤ C) (hα : 0 < α) : 0 ≤ affineCost C α := by
  have gap : 0 < 1-(1/2:ℝ)^α :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hα)
  unfold affineCost
  positivity

theorem affine_interpolation {x : SpatialPoint} {f : SpatialPoint → ℝ} {α C A R t : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hc : 0 ≤ C) (ha : 0 ≤ A) (hr : 0 < R)
    (ht : 0 < t) (ht' : t ≤ 1)
    (hf : ∀ y ∈ closedBall x (R/2), DifferentiableAt ℝ f y ∧
      hasAffineValueBounds f y R (C/R^α) α ∧ |f y| ≤ A*R*t^2) :
    ‖fderiv ℝ f x‖ ≤ (4*A + affineCost C α) * t^α := by
  let s := R*t/2
  have hs : 0 < s := by unfold s; positivity
  have hst : s ≤ R/2 := by unfold s; gcongr; exact mul_le_of_le_one_right hr.le ht'
  have sub : closedBall x s ⊆ closedBall x (R/2) := closedBall_subset_closedBall hst
  have H : 0 ≤ affineCost C α := cost_nonneg hc hα
  have h0 := hf x (mem_closedBall_self (half_pos hr).le)
  have htα : t ≤ t^α := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht ht' hα'.le
  rw [add_mul,show 4*A*t^α=2*(2*A*t^α) by ring]
  apply derivative_estimate hs (by positivity) (by positivity) (fun _ hy => (hf _ (sub hy)).1)
  · intro y hy
    have a := hf y (sub hy)
    have hdist := mem_closedBall.mp hy
    have h := derivative_holder_of_affine_values f y x (div_nonneg hc (Real.rpow_nonneg hr.le _))
      hα (by linarith only [hdist,hst]) a.1 h0.1 a.2.1 h0.2.1
    have hcost : affineCost (C/R^α) α = affineCost C α / R^α := by
      unfold affineCost
      ring
    change _ ≤ affineCost (C/R^α) α * dist y x ^ α at h
    rw [hcost] at h
    refine h.trans ?_
    calc
      _ ≤ affineCost C α / R^α * (R*t)^α := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow dist_nonneg _ hα.le
        exact hdist.trans (half_le_self (mul_pos hr ht).le)
      _ = _ := by rw [Real.mul_rpow hr.le ht.le,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  intro y hy
  refine (hf y (sub hy)).2.2.trans ?_
  calc
    _ = (2*A*t)*s := by unfold s; ring
    _ ≤ _ := by gcongr

end JSPPenrose.FixedProfileJet.EndBarrier
