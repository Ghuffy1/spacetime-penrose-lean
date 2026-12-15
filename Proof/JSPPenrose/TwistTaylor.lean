import JSPPenrose.EndDualEnergy

/-! The local gradient estimate for a nonnegative twice differentiable function in a real Hilbert space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open ContinuousLinearMap
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {s : Set E} {x : E} {r B : ℝ}

set_option maxHeartbeats 2200000

omit [CompleteSpace E] in
lemma quadratic_error (hB : 0 ≤ B) (hy : x ∈ s) (hs : Convex ℝ s)
    (h1 : ∀ z ∈ s, DifferentiableAt ℝ f z)
    (h2 : ∀ z ∈ s, DifferentiableAt ℝ (fderiv ℝ f) z)
    (hb : ∀ z ∈ s, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ B) {v : E} (hv : x + v ∈ s) :
    f (x+v) - f x - fderiv ℝ f x v ≤ B * ‖v‖^2 := by
  let t := s ∩ closedBall x ‖v‖
  have ht : Convex ℝ t := hs.inter (convex_closedBall _ _)
  have hx : x ∈ t := ⟨hy,mem_closedBall_self (norm_nonneg _)⟩
  have hw : x+v ∈ t := ⟨hv,by simp [mem_closedBall,dist_eq_norm]⟩
  have hd (z) (hz : z ∈ t) : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ B * ‖v‖ :=
    (hs.norm_image_sub_le_of_norm_fderiv_le h2 hb hy hz.1).trans
      (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_eq_norm] using hz.2) hB)
  have he := ht.norm_image_sub_le_of_norm_fderiv_le' (fun z (hz : z ∈ t) => h1 z hz.1) hd hx hw
  rw [add_sub_cancel_left] at he
  rw [sq,← mul_assoc]
  exact (Real.le_norm_self _).trans he

lemma descent (hB : 0 < B) (hn : ∀ y, 0 ≤ f y)
    (hx : x ∈ s) (hs : Convex ℝ s) (h1 : ∀ z ∈ s, DifferentiableAt ℝ f z)
    (h2 : ∀ z ∈ s, DifferentiableAt ℝ (fderiv ℝ f) z)
    (hb : ∀ z ∈ s, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ B)
    (hball : ∀ v, ‖v‖ = ‖fderiv ℝ f x‖ / (2*B) → x+v ∈ s) :
    ‖fderiv ℝ f x‖^2 ≤ 4*B*f x := by
  let v := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)
  let w := -(1/(2*B)) • v
  have hv : ‖v‖ = ‖fderiv ℝ f x‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map _
  have he : fderiv ℝ f x v = ‖fderiv ℝ f x‖^2 := by
    calc
      _ = inner ℝ v v := InnerProductSpace.toDual_symm_apply.symm
      _ = _ := by rw [real_inner_self_eq_norm_sq,hv]
  have hw : ‖w‖ = ‖fderiv ℝ f x‖ / (2*B) := by
    unfold w
    rw [norm_smul,norm_neg,Real.norm_of_nonneg (by positivity),hv]
    ring
  have ht := quadratic_error hB.le hx hs h1 h2 hb (hball w hw)
  have hz := hn (x+w)
  rw [hw,show fderiv ℝ f x w = -(1/(2*B)) * ‖fderiv ℝ f x‖^2 by
    rw [show w = -(1/(2*B)) • v from rfl,map_smul,smul_eq_mul,he]] at ht
  field_simp at ht
  nlinarith [mul_nonneg hB.le hz]

lemma gradient_estimate (hn : ∀ y, 0 ≤ f y) (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ‖fderiv ℝ f y‖^2 ≤ C * f y := by
  let A := ‖fderiv ℝ f x‖ + 1
  let B := ‖fderiv ℝ (fderiv ℝ f) x‖ + 1
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hd := h.self_of_nhds.fderiv_right (m := ∞) (by simp)
  have h1 : ∀ᶠ z in 𝓝 x, ‖fderiv ℝ f z‖ < A :=
    hd.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  have h2 : ∀ᶠ z in 𝓝 x, ‖fderiv ℝ (fderiv ℝ f) z‖ < B :=
    (hd.fderiv_right (m := ∞) (by simp)).continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_one _))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (h.and (h1.and h2))
  let C := B + A/r
  have hc : 0 < C := by unfold C; positivity
  have hs : B ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [ball_mem_nhds x (half_pos hr)] with y hy
  have hy' : y ∈ ball x r := ball_subset_ball (half_lt_self hr).le hy
  refine descent hc hn hy' (convex_ball _ _)
    (fun z hz => (show ContDiffAt ℝ ∞ f z from (hb hz).1).differentiableAt (by simp))
    (fun z hz => (((show ContDiffAt ℝ ∞ f z from (hb hz).1).fderiv_right
      (m := ∞) (by simp)).differentiableAt (by simp)))
    (fun z hz => (le_of_lt (hb hz).2.2).trans hs) ?_
  intro v hv
  have he : ‖v‖ < r/2 := by
    rw [hv,div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hh : A ≤ r*C := by
      unfold C
      rw [mul_add,mul_div_cancel₀ _ hr.ne']
      exact le_add_of_nonneg_left (by positivity)
    linarith only [(show ‖fderiv ℝ f y‖ < A from (hb hy').2.1),hh]
  rw [mem_ball]
  have hj : dist (y+v) y < r/2 := by simpa [dist_eq_norm] using he
  exact (dist_triangle _ y _).trans_lt (by linarith only [hj,mem_ball.mp hy])

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
