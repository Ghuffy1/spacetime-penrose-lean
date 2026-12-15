module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.OrderClosed

/-! Absorbing an increasing-radius integral bound without a uniform pointwise maximum. -/

@[expose] public section

namespace JSPPenrose.GeometricAbsorption

open Filter
open scoped Topology BigOperators

theorem first_value_le_geometric_bound
    (value : ℕ → ℝ) (coefficient ratio maximum : ℝ)
    (hcoefficient : 0 ≤ coefficient) (hratio : 0 ≤ ratio) (hratioSmall : ratio < 1)
    (hmaximum : 0 ≤ maximum) (hbounded : ∀ index, value index ≤ maximum)
    (hstep : ∀ index, value index ≤ ratio * value (index + 1) + coefficient) :
    value 0 ≤ coefficient / (1 - ratio) := by
  have hfinite : ∀ index : ℕ,
      value 0 ≤ ratio ^ index * value index +
        coefficient * ∑ previous ∈ Finset.range index, ratio ^ previous := by
    intro index
    induction index with
    | zero => simp
    | succ index hinduction =>
      calc
        value 0 ≤ ratio ^ index * value index +
            coefficient * ∑ previous ∈ Finset.range index, ratio ^ previous := hinduction
        _ ≤ ratio ^ index * (ratio * value (index + 1) + coefficient) +
            coefficient * ∑ previous ∈ Finset.range index, ratio ^ previous :=
          add_le_add (mul_le_mul_of_nonneg_left (hstep index) (pow_nonneg hratio index)) le_rfl
        _ = _ := by rw [Finset.sum_range_succ, pow_succ]; ring
  have hbound : ∀ index : ℕ,
      value 0 ≤ ratio ^ index * maximum + coefficient / (1 - ratio) := by
    intro index
    apply (hfinite index).trans
    have hsum : (∑ previous ∈ Finset.range index, ratio ^ previous) ≤ (1 - ratio)⁻¹ := by
      have h := (summable_geometric_of_lt_one hratio hratioSmall).sum_le_tsum
        (Finset.range index) (fun previous _ => pow_nonneg hratio previous)
      simpa only [tsum_geometric_of_lt_one hratio hratioSmall] using h
    simpa only [div_eq_mul_inv] using add_le_add
      (mul_le_mul_of_nonneg_left (hbounded index) (pow_nonneg hratio index))
      (mul_le_mul_of_nonneg_left hsum hcoefficient)
  have hlimit : Tendsto
      (fun index : ℕ => ratio ^ index * maximum + coefficient / (1 - ratio))
      atTop (𝓝 (coefficient / (1 - ratio))) := by
    simpa only [zero_mul, zero_add] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hratio hratioSmall).mul_const maximum).add_const
        (coefficient / (1 - ratio))
  exact ge_of_tendsto' hlimit hbound

theorem first_value_le_geometric_forcing
    (value : ℕ → ℝ) (coefficient ratio growth maximum : ℝ)
    (hcoefficient : 0 ≤ coefficient) (hratio : 0 ≤ ratio)
    (hgrowth : 1 ≤ growth) (hcontraction : ratio * growth < 1)
    (hmaximum : 0 ≤ maximum) (hbounded : ∀ index, value index ≤ maximum)
    (hstep : ∀ index, value index ≤ ratio * value (index + 1) + coefficient * growth ^ index) :
    value 0 ≤ coefficient / (1 - ratio * growth) := by
  have hgrowthPositive : 0 < growth := zero_lt_one.trans_le hgrowth
  let scaled : ℕ → ℝ := fun index => value index / growth ^ index
  have hscaledBound : ∀ index, scaled index ≤ maximum := by
    intro index
    have hone : 1 ≤ growth ^ index := one_le_pow₀ hgrowth
    apply (div_le_iff₀ (pow_pos hgrowthPositive index)).mpr
    exact (hbounded index).trans (by nlinarith)
  have hscaledStep : ∀ index, scaled index ≤ (ratio * growth) * scaled (index + 1) + coefficient := by
    intro index
    calc
      scaled index ≤ (ratio * value (index + 1) + coefficient * growth ^ index) /
          growth ^ index :=
        div_le_div_of_nonneg_right (hstep index) (pow_nonneg hgrowthPositive.le index)
      _ = (ratio * growth) * scaled (index + 1) + coefficient := by
        dsimp only [scaled]
        rw [pow_succ]
        field_simp [hgrowthPositive.ne', pow_ne_zero index hgrowthPositive.ne'] <;> ring
  have h := first_value_le_geometric_bound scaled coefficient (ratio * growth) maximum hcoefficient
    (mul_nonneg hratio hgrowthPositive.le) hcontraction hmaximum hscaledBound hscaledStep
  simpa only [scaled, pow_zero, div_one] using h

end JSPPenrose.GeometricAbsorption
