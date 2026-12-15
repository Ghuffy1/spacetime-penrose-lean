import JSPPenrose.ExteriorSlowComponents

/-! Transfer a radial little-o estimate to the full ball of half the center radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian Bornology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d : SpatialPoint → ℝ} {p q : ℝ}
variable {f : SpatialPoint → E} {g : SpatialPoint → F}
  {a : E} {b : F}

theorem half_norm {x y : SpatialPoint} (hy : y ∈ closedBall x (‖x‖/2)) :
    ‖x‖ ≤ 2 * ‖y‖ := by
  have h := norm_sub_norm_le x y
  rw [norm_sub_rev] at h
  linarith only [h,mem_closedBall_iff_norm.mp hy]

theorem far_ball {u : SpatialPoint → Prop} (h : ∀ᶠ x in cocompact SpatialPoint, u x) :
    ∀ᶠ x in cocompact SpatialPoint, ∀ y ∈ closedBall x (‖x‖/2), u y := by
  obtain ⟨K,hK,hu⟩ := mem_cocompact.mp h
  obtain ⟨R,_,hr⟩ := hK.isBounded.exists_pos_norm_le
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (2*R)] with x hx
  intro y hy
  exact hu (show y ∉ K from fun a => by linarith only [hr y a,hx,half_norm hy])

theorem EndSmall.half_bound (h : EndSmall p f) (hp : 0 ≤ p) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x in cocompact SpatialPoint, ∀ y ∈ closedBall x (‖x‖/2), ‖f y‖ ≤ δ / ‖x‖^p := by
  have hh := (small_iff.mp h).eventually (gt_mem_nhds
    (show 0 < δ/(2:ℝ)^p by positivity))
  filter_upwards [far_ball hh,tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx hx₀
  intro y hy
  apply (le_div_iff₀' (by positivity : 0 < ‖x‖^p)).mpr
  calc
    _ ≤ (2*‖y‖)^p * ‖f y‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact Real.rpow_le_rpow (norm_nonneg _) (half_norm hy) hp
    _ ≤ δ := by
      rw [Real.mul_rpow (by norm_num) (norm_nonneg _),mul_assoc]
      exact le_of_lt ((lt_div_iff₀' (by positivity : 0 < (2:ℝ)^p)).mp (hx y hy))

theorem small_by_rate
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ x in cocompact SpatialPoint, ‖f x‖ ≤ δ / ‖x‖^p) :
    EndSmall p f := by
  apply small_iff.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε/2) (half_pos hε),
    tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx hx₀
  rw [dist_zero_right,Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖^p * ‖f x‖)]
  exact lt_of_le_of_lt ((le_div_iff₀' (by positivity : 0 < ‖x‖^p)).mp hx) (half_lt_self hε)

end JSPPenrose.FixedProfileJet.Exterior
