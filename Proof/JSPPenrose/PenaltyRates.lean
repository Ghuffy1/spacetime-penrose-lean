import JSPPenrose.PenaltyFloor

/-! The floor penalty costs tend to zero for the capillarity exp(-3 ε n / 2) and the prescribed quadratic penalty size. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

def capillarity (ε n : ℝ) := Real.exp (-(3*ε*n/2))

theorem capillarity_pos (ε n : ℝ) : 0 < capillarity ε n := Real.exp_pos _

theorem capillarity_floor (ε n : ℝ) :
    capillarity ε n = (Real.exp (-(ε*n)))^((3:ℝ)/2) := by
  rw [← Real.exp_mul,capillarity]
  congr 1
  ring

theorem polynomial_exp (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℝ => (1+n)^k * Real.exp (-a*n)) atTop (𝓝 0) := by
  have e : Tendsto (fun n : ℝ => 1+n) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) a ha).comp e).mul_const (Real.exp a)
  rw [zero_mul] at h
  apply h.congr
  intro n
  simp only [Function.comp_apply,Real.rpow_natCast,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem firstCost_zero {ε : ℝ} (he : 0 < ε) (C : ℝ) :
    Tendsto (fun n : ℝ => firstCost n ε (C*(1+n)^2)) atTop (𝓝 0) := by
  have h := (polynomial_exp 2 he).const_mul (Real.exp 1 * C)
  rw [mul_zero] at h
  apply h.congr
  intro n
  unfold firstCost floorScale
  rw [sub_eq_add_neg,Real.exp_add,show -(n*ε) = -ε*n by ring]
  ring

theorem squareCost_zero {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) (C : ℝ) :
    Tendsto (fun n : ℝ => squareCost n ε (C*(1+n)^2) δ (capillarity ε n)) atTop (𝓝 0) := by
  have h := (polynomial_exp 4 (half_pos he)).const_mul (2*Real.exp 2*(C:ℝ)^2/δ)
  rw [mul_zero] at h
  apply h.congr
  intro n
  have eq : Real.exp 2 * Real.exp (-(ε/2)*n) * capillarity ε n =
      (Real.exp (1-n*ε))^2 := by
    rw [capillarity,pow_two,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  unfold squareCost firstCost floorScale
  rw [mul_pow,← eq]
  have ht := capillarity_pos ε n
  field_simp

theorem capillarity_ratio (ε n : ℝ) :
    capillarity ε n / Real.exp (-(ε*n)) = Real.exp (-(ε/2)*n) := by
  rw [capillarity,← Real.exp_sub]
  congr 1
  ring

theorem capillarity_ratio_zero {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n : ℝ => capillarity ε n / Real.exp (-(ε*n))) atTop (𝓝 0) := by
  simpa only [capillarity_ratio,pow_zero,one_mul] using polynomial_exp 0 (half_pos he)

end JSPPenrose.Deformation
