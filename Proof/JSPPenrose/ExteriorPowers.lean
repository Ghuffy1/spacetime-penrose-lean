import JSPPenrose.ExteriorRadialScale

/-! Polynomially weighted decay of exponentially small fields and of the prescribed end weights. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology

theorem grad_norm (f : SpatialPoint → ℝ) (x : SpatialPoint) :
    ‖grad f x‖ ≤ ‖fderiv ℝ f x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro k
  exact (fderiv ℝ f x).unit_le_opNorm (spatialDirection k)
    (by simp [spatialDirection,PiLp.norm_single])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : ℕ → SpatialPoint} {f : ℕ → E} {d C : ℝ}

theorem faster_than_power (hx : Tendsto x atTop (cocompact SpatialPoint)) (hd : 0 < d)
    (h : ∀ᶠ i in atTop, ‖f i‖ ≤ C * Real.exp (-(d*‖x i‖))) (a : ℝ) :
    Tendsto (fun i => ‖x i‖^a • f i) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have lim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a d hd).comp
    (tendsto_norm_cocompact_atTop.comp hx)).const_mul C
  rw [mul_zero] at lim
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [h] with i hi
  have hp := Real.rpow_nonneg (norm_nonneg (x i)) a
  rw [norm_smul,Real.norm_of_nonneg hp]
  simp only [Function.comp_apply,neg_mul]
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hi hp

theorem small_coefficient {m : ℕ → ℝ} (hx : Tendsto x atTop (cocompact SpatialPoint))
    (hd : 0 < d) (h : ∀ᶠ i in atTop, ‖f i‖ ≤ C * Real.exp (-(d*‖x i‖)))
    (hm : ∀ i, 0 < m i) (hu : ∀ i, m i ≤ ‖x i‖) :
    Tendsto (fun i => m i • f i) atTop (𝓝 0) := by
  have lim := (faster_than_power hx hd h 1).norm
  rw [norm_zero] at lim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ lim
  intro i
  rw [Real.rpow_one,norm_smul,norm_smul,Real.norm_of_nonneg (hm i).le,
    Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hu i) (norm_nonneg _)

theorem weight_lower_order {a : ℝ} (ha : a < 2) {q : ℕ → ℝ}
    (hx : Tendsto x atTop (cocompact SpatialPoint))
    (h : ∀ᶠ i in atTop, 0 ≤ q i ∧ q i ≤ radial 4 (x i)) :
    Tendsto (fun i => q i / (radial a (x i))^2) atTop (𝓝 0) := by
  have lim := (radial_zero (show 0 < 4-2*a by linarith)).comp hx
  refine squeeze_zero' (h.mono fun i hi => div_nonneg hi.1 (sq_nonneg _)) ?_ lim
  filter_upwards [h,(tendsto_norm_cocompact_atTop.comp hx).eventually_gt_atTop 0] with i hi hp
  change 0 < ‖x i‖ at hp
  apply (div_le_div_of_nonneg_right hi.2 (sq_nonneg _)).trans_eq
  rw [radial_sq]
  change ‖x i‖^(-(4:ℝ)) / ‖x i‖^(-(2*a)) = ‖x i‖^(-(4-2*a))
  rw [← Real.rpow_sub hp]
  congr 1
  ring

end JSPPenrose.FixedProfileJet.Exterior
