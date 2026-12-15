import JSPPenrose.ExhaustionHeightLimit

/-! The difference between the prescribed field and the implicit height is nonnegative and controlled quadratically by the slope. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.EndBarrier
open Set Filter Metric Elliptic
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open CoupledWarp

theorem height_gap {n : ℝ} (hn : 0 < n) (Z v : ℝ) (hv : 0 ≤ v) :
    let h := profileHeight n hn (Z,v)
    0 ≤ Z-h ∧ Z-h ≤ (Real.exp 1)^2*v^2/8 := by
  intro h
  let l := profileLapse n h
  have eq := profileHeight_equation n hn (Z,v)
  change h + Real.log (1+l^2*‖v‖^2)/8 = Z at eq
  rw [Real.norm_eq_abs,abs_of_nonneg hv] at eq
  have sq := mul_nonneg (sq_nonneg l) (sq_nonneg v)
  have a := Real.log_nonneg (le_add_of_nonneg_right sq : 1 ≤ 1+l^2*v^2)
  have b := Real.log_le_sub_one_of_pos (show 0 < 1+l^2*v^2 by positivity)
  have c : l^2*v^2 ≤ (Real.exp 1)^2*v^2 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (profileLapse_pos n h).le (profileLapse_le_exp_one hn h) 2) (sq_nonneg _)
  constructor <;> linarith only [eq,a,b,c]

theorem height_gap_exponential {n : ℝ} (hn : 0 < n) (Z v : ℝ) (hv : 0 ≤ v)
    {C d r : ℝ} (hs : v ≤ C*Real.exp (-(d*r))) :
    Z - profileHeight n hn (Z,v) ∈ Icc (0:ℝ)
      ((Real.exp 1)^2*C^2/8 * Real.exp (-(2*d*r))) := by
  obtain ⟨a,b⟩ := height_gap hn Z v hv
  refine ⟨a,b.trans ?_⟩
  have eq : Real.exp (-(2*d*r)) = (Real.exp (-(d*r)))^2 := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  rw [eq]
  calc
    _ ≤ (Real.exp 1)^2*(C*Real.exp (-(d*r)))^2/8 := by
      gcongr
    _ = _ := by ring

end JSPPenrose.FixedProfileJet.EndBarrier
