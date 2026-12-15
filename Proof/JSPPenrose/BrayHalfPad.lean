import JSPPenrose.BrayHalfUpper
import JSPPenrose.BrayHalfRise

/-! Smoothly pad a potential to one on a fixed coordinate core.
The square of the cutoff makes its extension energy linear in the truncation level. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000

open scoped ContDiff
namespace Diffuse

variable {η v : Profile} {z : SpatialPoint} {R ε t : ℝ}

def padded (η v : Profile) (z : SpatialPoint) : ℝ :=
  1 - (1 - η z ^ 2) * v z

theorem padded_range (hη : η z ∈ Icc (0:ℝ) 1) (hv : v z ∈ Icc (0:ℝ) 1) :
    padded η v z ∈ Icc (0:ℝ) 1 ∧ 1 - v z ≤ padded η v z ∧ η z ^ 2 ≤ padded η v z := by
  have h : 0 ≤ 1 - η z ^ 2 := sub_nonneg.mpr (pow_le_one₀ hη.1 hη.2)
  have hl := mul_le_of_le_one_right h hv.2
  have hr := mul_le_of_le_one_left hv.1 (sub_le_self 1 (sq_nonneg (η z)))
  unfold padded
  exact ⟨⟨sub_nonneg.mpr (hr.trans hv.2),sub_le_self _ (mul_nonneg h hv.1)⟩,
    sub_le_sub_left hr _,by linarith only [hl]⟩

theorem padded_derivative (hη : η z ∈ Icc (0:ℝ) 1) (hv : v z ∈ Icc (0:ℝ) 1)
    (he : DifferentiableAt ℝ η z) (hw : DifferentiableAt ℝ v z) :
    ‖fderiv ℝ (padded η v) z‖ ≤
      ‖fderiv ℝ v z‖ + 2 * η z * ‖fderiv ℝ η z‖ := by
  have h : 0 ≤ 1 - η z ^ 2 := sub_nonneg.mpr (pow_le_one₀ hη.1 hη.2)
  have hk : DifferentiableAt ℝ (fun y => 1 - η y ^ 2) z :=
    (differentiableAt_const _).sub (he.pow 2)
  have ha : DifferentiableAt ℝ (fun y => (1-η y^2)*v y) z := hk.mul hw
  have hb : DifferentiableAt ℝ (fun y => η y^2) z := he.pow 2
  unfold padded
  rw [fderiv_fun_sub (differentiableAt_const _) ha,fderiv_const_apply,zero_sub,norm_neg,
    fderiv_fun_mul hk hw]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_of_nonneg h]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (sq_nonneg _))
  rw [norm_smul,Real.norm_of_nonneg hv.1,
    fderiv_fun_sub (differentiableAt_const _) hb,fderiv_const_apply,zero_sub,norm_neg,
    fderiv_fun_pow 2 he,norm_smul]
  simp only [Nat.reduceSub,pow_one,nsmul_eq_mul,Nat.cast_ofNat,
    Real.norm_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hη.1)]
  exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by norm_num) hη.1) (norm_nonneg _)) hv.2

theorem young_square {x y : ℝ} (he : 0 < ε) :
    (x+y)^2 ≤ (1+ε)*x^2 + (1+ε⁻¹)*y^2 := by
  apply le_of_mul_le_mul_left _ he
  have h := mul_inv_cancel₀ he.ne'
  linarith only [sq_nonneg (ε*x-y),congrArg (fun r => r*y^2) h]

theorem padded_energy (hη : η z ∈ Icc (0:ℝ) 1) (hv : v z ∈ Icc (0:ℝ) 1)
    (he : DifferentiableAt ℝ η z) (hw : DifferentiableAt ℝ v z)
    (hε : 0 < ε) (ht : padded η v z ≤ t) :
    ‖fderiv ℝ (padded η v) z‖^2 ≤
      (1+ε) * ‖fderiv ℝ v z‖^2 + (4*(1+ε⁻¹)*t) * ‖fderiv ℝ η z‖^2 := by
  have hh := (padded_range hη hv).2.2.trans ht
  refine ((pow_le_pow_left₀ (norm_nonneg _) (padded_derivative hη hv he hw) 2).trans
    (young_square hε)).trans ?_
  refine add_le_add_right ?_ _
  rw [mul_pow,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hh
    (show 0 ≤ 4*(1+ε⁻¹)*‖fderiv ℝ η z‖^2 by positivity)]

def guard (R : ℝ) (z : SpatialPoint) : ℝ := 1 - rise (R+1) 1 ‖z‖

theorem guard_smooth (hR : 0 < R) : ContDiff ℝ ∞ (guard R) :=
  contDiff_const.sub (rise_radial_smooth (by linarith) zero_lt_one)

theorem guard_range (R : ℝ) (z : SpatialPoint) : guard R z ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem guard_one (hz : ‖z‖ ≤ R+1) : guard R z = 1 := by
  rw [guard,rise_low zero_lt_one hz,sub_zero]

theorem guard_zero (hz : R+1+1 ≤ ‖z‖) : guard R z = 0 := by
  rw [guard,rise_high zero_lt_one hz,sub_self]

theorem guard_compact (R : ℝ) : HasCompactSupport (guard R) := by
  apply (isCompact_closedBall (0:SpatialPoint) (R+1+1)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun hh => hz (guard_zero hh.le))
end Diffuse

end JSPPenrose.BrayHalf

