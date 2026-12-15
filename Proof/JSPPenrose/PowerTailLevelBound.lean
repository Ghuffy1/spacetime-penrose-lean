module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The level-set inequalities used with a weighted Sobolev estimate. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

theorem lintegral_le_power_moment_times_support
    {X : Type*} [MeasurableSpace X] (measure : Measure X)
    (function : X → ℝ≥0∞) (hfunction : AEMeasurable function measure)
    (support : Set X) (hsupport : MeasurableSet support)
    (hzero : ∀ᵐ point ∂measure, point ∉ support → function point = 0)
    (power : ℝ) (hpower : 1 < power) :
    (∫⁻ point, function point ∂measure) ≤
      (∫⁻ point, function point ^ power ∂measure) ^ (1 / power) *
        (measure support) ^ (1 - 1 / power) := by
  let indicator := support.indicator (fun _ : X => (1 : ℝ≥0∞))
  have hconjugate : power.HolderConjugate (power / (power - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hpower, ?_⟩
    field_simp [(zero_lt_one.trans hpower).ne', (sub_pos.mpr hpower).ne']
    <;> ring
  have hproduct : (fun point => function point * indicator point) =ᵐ[measure] function := by
    filter_upwards [hzero] with point hpoint
    by_cases hin : point ∈ support
    · simp only [indicator, hin, indicator_of_mem, mul_one]
    · simp [indicator, hin, hpoint hin]
  have hindicator : Measurable indicator := measurable_const.indicator hsupport
  have hpowerIndicator : (fun point => indicator point ^ (power / (power - 1))) = indicator := by
    funext point
    by_cases hin : point ∈ support
    · simp only [indicator, hin, indicator_of_mem, ENNReal.one_rpow]
    · simp [indicator, hin,
        ENNReal.zero_rpow_of_pos (div_pos (zero_lt_one.trans hpower) (sub_pos.mpr hpower))]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq measure hconjugate hfunction hindicator.aemeasurable
  have hconjugateInverse : 1 / (power / (power - 1)) = 1 - 1 / power := by
    field_simp [(zero_lt_one.trans hpower).ne']
    <;> ring
  have hi : (∫⁻ x, indicator x ∂measure) = measure support := lintegral_indicator_one hsupport
  simpa only [Pi.mul_apply, lintegral_congr_ae hproduct, hpowerIndicator,
    hi, hconjugateInverse] using h

theorem measure_level_le_power_moment
    {X : Type*} [MeasurableSpace X] (measure : Measure X)
    (function : X → ℝ≥0∞) (hfunction : AEMeasurable function measure)
    (level power : ℝ) (hlevel : 0 < level) (hpower : 0 < power) :
    measure {point | ENNReal.ofReal level ≤ function point} ≤
      (∫⁻ point, function point ^ power ∂measure) / ENNReal.ofReal (level ^ power) := by
  have h := meas_ge_le_lintegral_div (μ := measure) ((measurable_id.pow measurable_const).comp_aemeasurable hfunction : AEMeasurable (fun x => function x ^ power) measure)
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hlevel power)).ne'
    ENNReal.ofReal_ne_top
  have hset : {point | ENNReal.ofReal level ≤ function point} =
      {point | ENNReal.ofReal (level ^ power) ≤ function point ^ power} := by
    ext point
    simp only [Set.mem_setOf_eq]
    rw [← ENNReal.ofReal_rpow_of_nonneg hlevel.le hpower.le,
      ENNReal.rpow_le_rpow_iff hpower]
  rw [hset]
  exact h

theorem lintegral_real_le_power_moment_times_support
    {X : Type*} [MeasurableSpace X] (measure : Measure X) [IsFiniteMeasure measure]
    (function : X → ℝ) (hfunction : Measurable function)
    (hnonnegative : ∀ᵐ point ∂measure, 0 ≤ function point)
    (hintegrable : Integrable function measure)
    (power : ℝ) (hpower : 1 < power)
    (hfiniteMoment : (∫⁻ point, ENNReal.ofReal (function point ^ power) ∂measure) ≠ ∞)
    (support : Set X) (hsupport : MeasurableSet support)
    (hzero : ∀ᵐ point ∂measure, point ∉ support → function point = 0) :
    (∫ point, function point ∂measure) ≤
      (∫⁻ point, ENNReal.ofReal (function point ^ power) ∂measure).toReal ^ (1 / power) *
        (measure.real support) ^ (1 - 1 / power) := by
  let moment := ∫⁻ point, ENNReal.ofReal (function point ^ power) ∂measure
  have hnonnegativePower := zero_lt_one.trans hpower
  have hzeroExtended : ∀ᵐ point ∂measure,
      point ∉ support → ENNReal.ofReal (function point) = 0 := by
    filter_upwards [hzero] with point hpoint
    intro hp
    rw [hpoint hp, ENNReal.ofReal_zero]
  have h := lintegral_le_power_moment_times_support measure
    (fun point => ENNReal.ofReal (function point)) hfunction.ennreal_ofReal.aemeasurable
    support hsupport hzeroExtended power hpower
  have hequal : (∫⁻ point, (ENNReal.ofReal (function point)) ^ power ∂measure) = moment := by
    apply lintegral_congr_ae
    filter_upwards [hnonnegative] with point hpoint
    exact ENNReal.ofReal_rpow_of_nonneg hpoint hnonnegativePower.le
  rw [hequal, ← ofReal_integral_eq_lintegral_ofReal hintegrable hnonnegative] at h
  have hright : moment ^ (1 / power) * (measure support) ^ (1 - 1 / power) ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfiniteMoment)
      (ENNReal.rpow_ne_top_of_nonneg (by
        have hinverse : 1 / power < 1 := (div_lt_one hnonnegativePower).mpr hpower
        linarith) (measure_ne_top measure support))
  have hreal := ENNReal.toReal_mono hright h
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonnegative),
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, measureReal_def] using hreal

end

end JSPPenrose
