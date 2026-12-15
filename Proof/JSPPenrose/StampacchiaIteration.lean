module

public import JSPPenrose.DeGiorgiIteration
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Finite extinction of a nonincreasing distribution with a superlinear level estimate. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter
open scoped Topology

theorem stampacchia_extinction_of_mass_bound
    (distribution : ℝ → ℝ) (coefficient power exponent massBound : ℝ)
    (hnonnegative : ∀ level ≥ 0, 0 ≤ distribution level)
    (hmonotone : AntitoneOn distribution (Set.Ici 0))
    (hcoefficient : 0 < coefficient) (hpower : 0 < power) (hexponent : 1 < exponent)
    (hmassBound : 0 < massBound) (hinitial : distribution 0 ≤ massBound)
    (hstep : ∀ lower upper : ℝ, 0 ≤ lower → lower < upper →
      distribution upper ≤ coefficient * (upper - lower) ^ (-power) *
        distribution lower ^ exponent) :
    let growth := (2 : ℝ) ^ power
    let excess := exponent - 1
    let factor := (massBound * growth ^ (1 / excess ^ (2 : ℕ))) ^ (-excess)
    let height := 2 * (coefficient / factor) ^ power⁻¹
    0 < height ∧ distribution height = 0 := by
  let growth := (2 : ℝ) ^ power
  let excess := exponent - 1
  have hgrowth : 1 < growth := Real.one_lt_rpow (by norm_num) hpower
  have hexcess : 0 < excess := sub_pos.mpr hexponent
  let factor := (massBound * growth ^ (1 / excess ^ (2 : ℕ))) ^ (-excess)
  have hfactor : 0 < factor := Real.rpow_pos_of_pos
    (mul_pos hmassBound (Real.rpow_pos_of_pos (zero_lt_one.trans hgrowth) _)) _
  let height := 2 * (coefficient / factor) ^ power⁻¹
  have hheight : 0 < height := mul_pos (by norm_num)
    (Real.rpow_pos_of_pos (div_pos hcoefficient hfactor) _)
  let level := fun index : ℕ => height * (1 - (1 / 2 : ℝ) ^ index)
  have hlevelNonnegative (index : ℕ) : 0 ≤ level index := by
    apply mul_nonneg hheight.le
    exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have hlevelBelow (index : ℕ) : level index ≤ height := by
    dsimp only [level]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) index]
  have hgap (index : ℕ) : level (index + 1) - level index =
      (height / 2) * (1 / 2 : ℝ) ^ index := by
    dsimp only [level]
    rw [pow_succ]
    ring
  have hlevelIncreasing (index : ℕ) : level index < level (index + 1) := by
    apply sub_pos.mp
    rw [hgap]
    positivity
  have hbalance : coefficient * (height / 2) ^ (-power) = factor := by
    have hheightHalf : height / 2 = (coefficient / factor) ^ power⁻¹ := by
      dsimp only [height]
      ring
    rw [hheightHalf, ← Real.rpow_mul (div_pos hcoefficient hfactor).le,
      show power⁻¹ * -power = (-1 : ℝ) by field_simp [hpower.ne'], Real.rpow_neg_one]
    field_simp [hfactor.ne']
  have hgeometricFactor (index : ℕ) :
      ((1 / 2 : ℝ) ^ index) ^ (-power) = growth ^ index := by
    rw [← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hbase : (1 / 2 : ℝ) ^ (-power) = growth := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        inv_inv]
    rw [hbase]
  have hrecurrence (index : ℕ) : distribution (level (index + 1)) ≤
      factor * growth ^ index * distribution (level index) ^ (1 + excess) := by
    have h := hstep (level index) (level (index + 1)) (hlevelNonnegative index) (hlevelIncreasing index)
    rw [hgap, Real.mul_rpow (div_pos hheight (by norm_num)).le
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) index),
      hgeometricFactor] at h
    rw [show coefficient * ((height / 2) ^ (-power) * growth ^ index) =
        (coefficient * (height / 2) ^ (-power)) * growth ^ index by ring, hbalance] at h
    simpa only [show 1 + excess = exponent by dsimp only [excess]; ring] using h
  have hthreshold : factor ^ (-1 / excess) * growth ^ (-1 / excess ^ (2 : ℕ)) =
      massBound := by
    rw [show factor = (massBound * growth ^ (1 / excess ^ (2 : ℕ))) ^ (-excess) by rfl,
      ← Real.rpow_mul (mul_pos hmassBound (Real.rpow_pos_of_pos (zero_lt_one.trans hgrowth) _)).le,
      show -excess * (-1 / excess) = (1 : ℝ) by field_simp [hexcess.ne'], Real.rpow_one,
      mul_assoc, ← Real.rpow_add (zero_lt_one.trans hgrowth)]
    simp only [neg_div, add_neg_cancel, Real.rpow_zero, mul_one]
  have hdecay := DeGiorgi.geometric_superlinear_iteration
    (fun index => hnonnegative _ (hlevelNonnegative index)) hfactor hgrowth hexcess
    hrecurrence (by
      rw [hthreshold]
      simpa only [level, pow_zero, sub_self, mul_zero] using hinitial)
  refine ⟨hheight, le_antisymm ?_ (hnonnegative height hheight.le)⟩
  apply ge_of_tendsto hdecay.2
  exact Eventually.of_forall fun index =>
    hmonotone (hlevelNonnegative index) hheight.le (hlevelBelow index)

theorem stampacchia_extinction
    (distribution : ℝ → ℝ) (coefficient power exponent : ℝ)
    (hnonnegative : ∀ level ≥ 0, 0 ≤ distribution level)
    (hmonotone : AntitoneOn distribution (Set.Ici 0))
    (hcoefficient : 0 < coefficient) (hpower : 0 < power) (hexponent : 1 < exponent)
    (hstep : ∀ lower upper : ℝ, 0 ≤ lower → lower < upper →
      distribution upper ≤ coefficient * (upper - lower) ^ (-power) *
        distribution lower ^ exponent) :
    ∃ height > 0, distribution height = 0 := by
  have h := stampacchia_extinction_of_mass_bound distribution coefficient power exponent
    (max 1 (distribution 0)) hnonnegative hmonotone hcoefficient hpower hexponent
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (le_max_right _ _) hstep
  exact ⟨_, h.1, h.2⟩

end

end JSPPenrose
