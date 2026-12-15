module

public import JSPPenrose.StampacchiaIteration
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The extinction height in terms of the weighted Sobolev constant and total source mass. -/

@[expose] public section

namespace JSPPenrose

theorem stampacchia_sobolev_height
    (coefficient ellipticity power mass : ℝ)
    (hcoefficient : 0 < coefficient) (hellipticity : 0 < ellipticity)
    (hpower : 2 < power) (hmass : 0 < mass) :
    let growth := (2 : ℝ) ^ power
    let excess := power - 2
    let factor := (mass * growth ^ (1 / excess ^ (2 : ℕ))) ^ (-excess)
    2 * (((coefficient ^ (2 / power) / ellipticity) ^ power) / factor) ^ power⁻¹ =
      (2 * (2 : ℝ) ^ (1 / (power - 2)) / ellipticity) *
        coefficient ^ (2 / power) * mass ^ (1 - 2 / power) := by
  have hpowerPositive : 0 < power := by linarith
  have hexcess : 0 < power - 2 := sub_pos.mpr hpower
  have hroot : 0 < coefficient ^ (2 / power) / ellipticity :=
    div_pos (Real.rpow_pos_of_pos hcoefficient _) hellipticity
  have hbase : 0 < mass * ((2 : ℝ) ^ power) ^ (1 / (power - 2) ^ (2 : ℕ)) := by
    positivity
  dsimp only
  rw [Real.rpow_neg hbase.le, div_inv_eq_mul,
    Real.mul_rpow (Real.rpow_nonneg hroot.le _) (Real.rpow_nonneg hbase.le _),
    ← Real.rpow_mul hroot.le,
    show power * power⁻¹ = (1 : ℝ) by field_simp [hpowerPositive.ne'], Real.rpow_one,
    ← Real.rpow_mul hbase.le,
    show (power - 2) * power⁻¹ = 1 - 2 / power by
      field_simp [hpowerPositive.ne']
      <;> ring,
    Real.mul_rpow hmass.le (Real.rpow_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) _),
    ← Real.rpow_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show power * (1 / (power - 2) ^ (2 : ℕ) * (1 - 2 / power)) =
        1 / (power - 2) by
      field_simp [hpowerPositive.ne', hexcess.ne']
      <;> ring]
  ring

end JSPPenrose
