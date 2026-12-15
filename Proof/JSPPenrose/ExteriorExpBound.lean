import JSPPenrose.ExteriorAnnulus
import JSPPenrose.ExteriorComparison
import JSPPenrose.ExteriorRadialTrace

/-! Elementary bounds converting between the exponential comparison function and the second field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {f z : SpatialPoint → ℝ} {x : SpatialPoint} {s m d C : ℝ}

theorem W_nonneg (f : SpatialPoint → ℝ) (x : SpatialPoint) : 0 ≤ W f x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem W_bound (f : SpatialPoint → ℝ) (x : SpatialPoint) :
    W f x ≤ 3 * ‖grad f x‖^2 := by
  calc
    _ ≤ ∑ _ : SpatialIndex, ‖grad f x‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      have a : |partialD i f x| ≤ ‖grad f x‖ := norm_le_pi_norm (grad f x) i
      rw [← sq,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) a _
    _ = _ := by simp [SpatialIndex]

theorem W_small (C : ℝ) {k : ℝ} (hk : 0 < k) (d : ℝ) :
    ∃ r > (1:ℝ), ∀ y : SpatialPoint, r ≤ ‖y‖ → ∀ u : SpatialPoint → ℝ,
      ‖grad u y‖ ≤ C * Real.exp (-(k*‖y‖)) → W u y ≤ radial d y := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d (2*k) (by positivity)).const_mul
    (3*C^2)
  rw [mul_zero] at h
  obtain ⟨r,hr⟩ := eventually_atTop.1 (h.eventually_lt_const zero_lt_one)
  refine ⟨max 2 r,by linarith [le_max_left (2:ℝ) r],?_⟩
  intro y hy u hu
  have hp : 0 < ‖y‖ := lt_of_lt_of_le (by norm_num) (max_le_iff.mp hy).1
  apply (W_bound _ _).trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    (by norm_num : (0:ℝ) ≤ 3)).trans
  rw [radial,Real.rpow_neg hp.le,← one_div,le_div_iff₀ (Real.rpow_pos_of_pos hp d)]
  apply le_trans _ (hr _ (max_le_iff.mp hy).2).le
  rw [mul_pow,sq (Real.exp _),← Real.exp_add]
  have he : -(k * ‖y‖) + -(k * ‖y‖) = -(2 * k) * ‖y‖ := by ring
  rw [he]
  exact le_of_eq (by ring)

def cap (s m C : ℝ) := Real.exp (m * (|s| * C + m))

theorem comparison_bound (hm : 0 < m) (hz : |z x| ≤ C) (hw : W f x ≤ 1) :
    comparison f z s m x ≤ cap s m C := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hm.le
  apply add_le_add
  · exact (le_abs_self _).trans ((abs_mul s (z x)).le.trans
      (mul_le_mul_of_nonneg_left hz (abs_nonneg _)))
  · exact mul_le_of_le_one_right hm.le hw

theorem comparison_difference (hm : 0 < m) (hz : |z x| ≤ C) (hw : W f x ≤ 1) (s : ℝ) :
    comparison f z s m x - Real.exp (m * (s * z x)) ≤ cap s m C * m^2 * W f x := by
  let a := m * test f z s m x
  let b := m * (s * z x)
  have eq : b - a = -(m^2 * W f x) := by unfold a b test; ring
  have h := Real.add_one_le_exp (b-a)
  rw [Real.exp_sub,eq,le_div_iff₀ (Real.exp_pos a)] at h
  have hc : Real.exp a ≤ cap s m C := comparison_bound hm hz hw
  have hW := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg m)) (W_nonneg f x)
  change Real.exp a - Real.exp b ≤ _
  linarith only [h,hW]

theorem comparison_lower :
    1 + m * (s * z x) ≤ comparison f z s m x := by
  apply le_trans _ (Real.add_one_le_exp _)
  unfold test
  linarith only [mul_nonneg (sq_nonneg m) (W_nonneg f x)]

end JSPPenrose.FixedProfileJet.Exterior
