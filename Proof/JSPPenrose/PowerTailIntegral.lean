module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! A finite-measure function with a power tail has a lower power integral bound. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

theorem power_integral_le_of_power_tail
    {X : Type*} [MeasurableSpace X] (measure : Measure X) [IsFiniteMeasure measure]
    (function : X → ℝ) (hfunction : Measurable function)
    (hnonnegative : ∀ᵐ point ∂measure, 0 ≤ function point)
    (threshold constant exponent power : ℝ)
    (hthreshold : 0 < threshold) (hconstant : 0 ≤ constant)
    (hpower : 0 < power) (hgap : power < exponent)
    (htail : ∀ level : ℝ, threshold ≤ level →
      measure {point | level ≤ function point} ≤ ENNReal.ofReal (constant * level ^ (-exponent))) :
    (∫⁻ point, ENNReal.ofReal (function point ^ power) ∂measure) ≤
      ENNReal.ofReal (threshold ^ power) * measure univ +
        ENNReal.ofReal (power * constant * threshold ^ (power - exponent) / (exponent - power)) := by
  let tail := fun level : ℝ => measure {point | level ≤ function point} *
    ENNReal.ofReal (level ^ (power - 1))
  have hlow : (∫⁻ level in Ioc (0 : ℝ) threshold, tail level) ≤
      measure univ * ENNReal.ofReal (threshold ^ power / power) := by
    calc
      _ ≤ ∫⁻ level in Ioc (0 : ℝ) threshold,
          measure univ * ENNReal.ofReal (level ^ (power - 1)) := by
        apply lintegral_mono
        intro level
        exact mul_le_mul_left (measure_mono (subset_univ _)) _
      _ = measure univ * ∫⁻ level in Ioc (0 : ℝ) threshold,
          ENNReal.ofReal (level ^ (power - 1)) :=
        lintegral_const_mul _ ((measurable_id.pow_const _).ennreal_ofReal)
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal]
        · rw [← intervalIntegral.integral_of_le hthreshold.le,
            integral_rpow (Or.inl (by linarith : (-1 : ℝ) < power - 1))]
          simp only [sub_add_cancel, Real.zero_rpow hpower.ne', sub_zero]
        · exact (intervalIntegral.intervalIntegrable_rpow'
            (a := 0) (b := threshold) (by linarith : (-1 : ℝ) < power - 1)).1
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with level hlevel
          exact Real.rpow_nonneg hlevel.1.le _
  have hhigh : (∫⁻ level in Ioi threshold, tail level) ≤
      ENNReal.ofReal (constant * threshold ^ (power - exponent) / (exponent - power)) := by
    have hproduct (level : ℝ) (hlevel : threshold < level) :
        ENNReal.ofReal (constant * level ^ (-exponent)) *
            ENNReal.ofReal (level ^ (power - 1)) =
          ENNReal.ofReal (constant * level ^ (power - exponent - 1)) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hconstant (Real.rpow_nonneg (hthreshold.trans hlevel).le _))]
      congr 1
      rw [mul_assoc, ← Real.rpow_add (hthreshold.trans hlevel)]
      congr 1
      ring
    calc
      _ ≤ ∫⁻ level in Ioi threshold, ENNReal.ofReal (constant * level ^ (power - exponent - 1)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with level hlevel
        exact (mul_le_mul_left (htail level hlevel.le) _).trans_eq (hproduct level hlevel)
      _ = ENNReal.ofReal (∫ level in Ioi threshold, constant * level ^ (power - exponent - 1)) := by
        symm
        apply ofReal_integral_eq_lintegral_ofReal
        · exact (integrableOn_Ioi_rpow_of_lt (by linarith : power - exponent - 1 < -1) hthreshold).const_mul constant
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with level hlevel
          exact mul_nonneg hconstant (Real.rpow_nonneg (hthreshold.trans hlevel).le _)
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : power - exponent - 1 < -1) hthreshold]
        congr 1
        rw [show power - exponent - 1 + 1 = power - exponent by ring]
        simp only [show power - exponent = -(exponent - power) by ring, neg_div_neg_eq]
        ring
  rw [lintegral_rpow_eq_lintegral_meas_le_mul measure hnonnegative hfunction.aemeasurable hpower]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 threshold ∪ Ioi threshold := by
    ext level
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hlevel
      by_cases hsmall : level ≤ threshold
      · exact Or.inl ⟨hlevel, hsmall⟩
      · exact Or.inr (lt_of_not_ge hsmall)
    · rintro (hlevel | hlevel)
      · exact hlevel.1
      · exact hthreshold.trans hlevel
  change ENNReal.ofReal power * (∫⁻ level in Ioi (0 : ℝ), tail level) ≤ _
  rw [hsplit, lintegral_union measurableSet_Ioi (by
    apply Set.disjoint_left.mpr
    intro level hlow hhigh
    exact (not_lt_of_ge hlow.2) hhigh)]
  have hcombined := mul_le_mul_right (add_le_add hlow hhigh) (ENNReal.ofReal power)
  apply hcombined.trans_eq
  rw [mul_add]
  congr 1
  · rw [show ENNReal.ofReal power * (measure univ * ENNReal.ofReal (threshold ^ power / power)) =
        (ENNReal.ofReal power * ENNReal.ofReal (threshold ^ power / power)) * measure univ by ac_rfl,
      ← ENNReal.ofReal_mul hpower.le]
    have hcancel : power * (threshold ^ power / power) = threshold ^ power := by
      field_simp [hpower.ne']
    rw [hcancel]
  · rw [← ENNReal.ofReal_mul hpower.le]
    congr 1
    ring

end

end JSPPenrose
