module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The positive cutoff radius that balances a near/far potential estimate. -/

@[expose] public section

namespace JSPPenrose

theorem balanced_potential_cutoff
    (radius coefficient power threshold : ℝ)
    (hradius : 0 < radius) (hcoefficient : 0 < coefficient) (hpower : 0 < power)
    (hthreshold : 0 < threshold)
    (hlarge : coefficient * radius ^ (-power) ≤ threshold ^ (2 : ℕ)) :
    let cutoff := (coefficient / threshold ^ (2 : ℕ)) ^ (power⁻¹)
    0 < cutoff ∧ cutoff ≤ radius ∧
      coefficient * cutoff ^ (-power) = threshold ^ (2 : ℕ) := by
  let base := coefficient / threshold ^ (2 : ℕ)
  have hbase : 0 < base := div_pos hcoefficient (sq_pos_of_pos hthreshold)
  have hsmallBase : base ≤ radius ^ power := by
    rw [Real.rpow_neg hradius.le] at hlarge
    have hscaled := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hradius.le power)
    have hcancel : coefficient * (radius ^ power)⁻¹ * radius ^ power = coefficient := by
      field_simp [(Real.rpow_pos_of_pos hradius power).ne']
    rw [hcancel] at hscaled
    exact (div_le_iff₀ (sq_pos_of_pos hthreshold)).mpr (by simpa only [mul_comm] using hscaled)
  have hcutoffSmall : base ^ (power⁻¹) ≤ radius := by
    have h := Real.rpow_le_rpow hbase.le hsmallBase (inv_nonneg.mpr hpower.le)
    rw [← Real.rpow_mul hradius.le, mul_inv_cancel₀ hpower.ne', Real.rpow_one] at h
    exact h
  have hnegativePower : (base ^ (power⁻¹)) ^ (-power) = base⁻¹ := by
    rw [← Real.rpow_mul hbase.le]
    have hexponent : power⁻¹ * -power = -1 := by field_simp [hpower.ne']
    rw [hexponent, Real.rpow_neg_one]
  refine ⟨Real.rpow_pos_of_pos hbase _, hcutoffSmall, ?_⟩
  rw [hnegativePower]
  dsimp only [base]
  field_simp [hcoefficient.ne']

theorem balanced_cutoff_power
    (coefficient threshold power exponent : ℝ)
    (hcoefficient : 0 < coefficient) (hthreshold : 0 < threshold) :
    ((coefficient / threshold ^ (2 : ℕ)) ^ power⁻¹) ^ exponent =
      coefficient ^ (exponent / power) * threshold ^ (-2 * exponent / power) := by
  rw [← Real.rpow_mul (div_nonneg hcoefficient.le (sq_nonneg _)),
    Real.div_rpow hcoefficient.le (sq_nonneg _)]
  have hexponent : power⁻¹ * exponent = exponent / power := by ring
  rw [hexponent]
  have hdenominator : (threshold ^ (2 : ℕ)) ^ (exponent / power) =
      threshold ^ (2 * exponent / power) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hthreshold.le]
    congr 1
    ring
  rw [hdenominator, div_eq_mul_inv, ← Real.rpow_neg hthreshold.le]
  apply congrArg (fun value : ℝ => coefficient ^ (exponent / power) * value)
  apply congrArg (fun value : ℝ => threshold ^ value)
  ring

theorem exists_potential_tail_threshold
    (radius coefficient power : ℝ) (hradius : 0 < radius) (hcoefficient : 0 < coefficient) :
    ∃ threshold > 0, ∀ level : ℝ, threshold ≤ level →
      0 < level ∧ coefficient * radius ^ (-power) ≤ level ^ (2 : ℕ) := by
  let threshold := max 1 (coefficient * radius ^ (-power))
  have hpositive : 0 < threshold := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)
  refine ⟨threshold, hpositive, ?_⟩
  intro level hlevel
  have hone : 1 ≤ level := (le_max_left _ _).trans hlevel
  have hbase : coefficient * radius ^ (-power) ≤ level := (le_max_right _ _).trans hlevel
  refine ⟨hpositive.trans_le hlevel, hbase.trans ?_⟩
  nlinarith

end JSPPenrose
