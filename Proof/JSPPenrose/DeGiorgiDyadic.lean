module

public import JSPPenrose.DeGiorgiSmallIteration

/-!
Dyadic radii and levels, with the exact arithmetic needed for the
dimension-three level-energy recurrence.
-/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter
open scoped Topology

def dyadicTail (index : ℕ) : ℝ := (1 / 2 : ℝ) ^ index

theorem dyadicTail_pos (index : ℕ) : 0 < dyadicTail index := by
  dsimp only [dyadicTail]
  positivity

theorem dyadicTail_le_one (index : ℕ) : dyadicTail index ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem dyadicTail_succ (index : ℕ) : dyadicTail (index + 1) = dyadicTail index / 2 := by
  simp only [dyadicTail, pow_succ]
  ring

theorem dyadicTail_lt (index : ℕ) : dyadicTail (index + 1) < dyadicTail index := by
  rw [dyadicTail_succ]
  linarith [dyadicTail_pos index]

theorem dyadicTail_tendsto : Tendsto dyadicTail atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def dyadicRadius (inner outer : ℝ) (index : ℕ) : ℝ :=
  inner + (outer - inner) * dyadicTail index

def dyadicLevel (base : ℝ) (index : ℕ) : ℝ := base + 1 - dyadicTail index

theorem dyadicRadius_zero (inner outer : ℝ) : dyadicRadius inner outer 0 = outer := by
  simp only [dyadicRadius, dyadicTail, pow_zero]
  ring

theorem dyadicLevel_zero (base : ℝ) : dyadicLevel base 0 = base := by
  simp only [dyadicLevel, dyadicTail, pow_zero]
  ring

theorem dyadicRadius_bounds {inner outer : ℝ} (hgap : inner < outer) (index : ℕ) :
    inner < dyadicRadius inner outer index ∧ dyadicRadius inner outer index ≤ outer := by
  have hpositive := dyadicTail_pos index
  have hle := dyadicTail_le_one index
  constructor
  · dsimp only [dyadicRadius]
    nlinarith [mul_pos (sub_pos.mpr hgap) hpositive]
  · dsimp only [dyadicRadius]
    nlinarith

theorem dyadicRadius_gap (inner outer : ℝ) (index : ℕ) :
    dyadicRadius inner outer index - dyadicRadius inner outer (index + 1) =
      (outer - inner) * dyadicTail (index + 1) := by
  simp only [dyadicRadius, dyadicTail_succ]
  ring

theorem dyadicLevel_gap (base : ℝ) (index : ℕ) :
    dyadicLevel base (index + 1) - dyadicLevel base index = dyadicTail (index + 1) := by
  simp only [dyadicLevel, dyadicTail_succ]
  ring

theorem dyadicLevel_lt (base : ℝ) (index : ℕ) :
    dyadicLevel base index < dyadicLevel base (index + 1) := by
  have hgap := dyadicLevel_gap base index
  linarith [dyadicTail_pos (index + 1)]

theorem dyadicLevel_le_limit (base : ℝ) (index : ℕ) : dyadicLevel base index ≤ base + 1 := by
  dsimp only [dyadicLevel]
  linarith [dyadicTail_pos index]

theorem dyadicTail_inverse_pow (index : ℕ) : (dyadicTail index)⁻¹ = (2 : ℝ) ^ index := by
  simp only [dyadicTail, inv_pow, one_div, inv_inv]

theorem dyadic_energy_coefficient
    {cutoffBound radiusGap : ℝ} (hradiusGap : 0 < radiusGap) (index : ℕ) :
    (cutoffBound / (radiusGap * dyadicTail (index + 1))) ^ 2 /
        (dyadicTail (index + 1)) ^ 2 +
      1 / ((dyadicTail (index + 1) / 2) ^ 2 * (dyadicTail (index + 1)) ^ 2) =
      16 * ((cutoffBound / radiusGap) ^ 2 + 4) * (16 : ℝ) ^ index := by
  have htail : dyadicTail (index + 1) ≠ 0 := (dyadicTail_pos _).ne'
  calc
    _ = ((cutoffBound / radiusGap) ^ 2 + 4) * ((dyadicTail (index + 1))⁻¹) ^ 4 := by
      field_simp [htail, hradiusGap.ne']
      <;> ring
    _ = ((cutoffBound / radiusGap) ^ 2 + 4) * ((2 : ℝ) ^ (index + 1)) ^ 4 := by
      rw [dyadicTail_inverse_pow]
    _ = 16 * ((cutoffBound / radiusGap) ^ 2 + 4) * (16 : ℝ) ^ index := by
      have hpower : ((2 : ℝ) ^ (index + 1)) ^ 4 = (16 : ℝ) ^ index * 16 := by
        calc
          _ = (2 : ℝ) ^ ((index + 1) * 4) := (pow_mul (2 : ℝ) (index + 1) 4).symm
          _ = (2 : ℝ) ^ (4 * (index + 1)) := by rw [Nat.mul_comm (index + 1) 4]
          _ = ((2 : ℝ) ^ 4) ^ (index + 1) := pow_mul (2 : ℝ) 4 (index + 1)
          _ = (16 : ℝ) ^ (index + 1) := by norm_num
          _ = (16 : ℝ) ^ index * 16 := pow_succ (16 : ℝ) index
      rw [hpower]
      ring

theorem dyadic_iteration_threshold_le_one {constant : ℝ} (hconstant : 1 ≤ constant) :
    constant ^ (-1 / (1 / 3 : ℝ)) * (16 : ℝ) ^ (-1 / (1 / 3 : ℝ) ^ 2) ≤ 1 := by
  have hfirst : constant ^ (-1 / (1 / 3 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hconstant (by norm_num)
  have hsecond : (16 : ℝ) ^ (-1 / (1 / 3 : ℝ) ^ 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ constant) (-1 / (1 / 3 : ℝ)),
    Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 16) (-1 / (1 / 3 : ℝ) ^ 2)]

end

end JSPPenrose.DeGiorgi
