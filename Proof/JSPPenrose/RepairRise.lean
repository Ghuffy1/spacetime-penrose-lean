import JSPPenrose.RepairClock

/-! The rising numerator in the radial flux. Its growth rate on the bend can be chosen arbitrarily. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal


variable {B C t : ℝ}

def repairGate (t : ℝ) := Real.smoothTransition (4*t-3)

def repairRise (B C t : ℝ) := repairGate t * Real.exp (C * repairClock B t)

theorem repairGate_smooth : ContDiff ℝ ∞ repairGate :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem repairGate_deriv (t : ℝ) : 0 ≤ deriv repairGate t := by
  have hm : Monotone repairGate := fun a b hab => Real.smoothTransition.monotone
    (by linarith : 4*a - 3 ≤ 4*b - 3)
  exact hm.deriv_nonneg

theorem repairRise_smooth (B C : ℝ) : ContDiff ℝ ∞ (repairRise B C) :=
  repairGate_smooth.mul (contDiff_const.mul (repairClock_smooth _)).exp

theorem repairRise_early (B C : ℝ) (ht : t ≤ 3/4) : repairRise B C t = 0 := by
  rw [repairRise,repairGate,Real.smoothTransition.zero_of_nonpos (by linarith : 4*t-3 ≤ 0),
    zero_mul]

theorem repairRise_late (C : ℝ) (hB : 0 ≤ B) (ht : B+1 ≤ t) : repairRise B C t = 1 := by
  rw [repairRise,repairGate,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4*t-3),
    repairClock_after ht,mul_zero,Real.exp_zero,mul_one]

theorem repairRise_nonneg (B C t : ℝ) : 0 ≤ repairRise B C t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.exp_pos _).le

theorem repairRise_deriv (B C t : ℝ) :
    deriv (repairRise B C) t =
      deriv repairGate t * Real.exp (C * repairClock B t) +
        repairGate t * (Real.exp (C * repairClock B t) * (C * deriv (repairClock B) t)) := by
  have h := ((repairGate_smooth.differentiable (by simp) t).hasDerivAt).mul
    (((((repairClock_smooth B).differentiable (by simp) t).hasDerivAt).const_mul C).exp)
  exact h.deriv

theorem repairRise_increasing (hC : 0 ≤ C) (B t : ℝ) : 0 ≤ deriv (repairRise B C) t := by
  rw [repairRise_deriv]
  exact add_nonneg (mul_nonneg (repairGate_deriv t) (Real.exp_pos _).le)
    (mul_nonneg (Real.smoothTransition.nonneg _) (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg hC (repairClock_increasing _ _))))

theorem repairRise_fast (C : ℝ) (ht : t < B) :
    C * repairRise B C t ≤ deriv (repairRise B C) t := by
  rw [repairRise_deriv,repairClock_start ht,repairRise]
  linarith only [mul_nonneg (repairGate_deriv t) (Real.exp_pos (C * repairClock B t)).le]

end JSPPenrose.RestCorrection
