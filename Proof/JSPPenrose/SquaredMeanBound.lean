module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-! The squared mean of an actual L2 function is controlled by its squared integral. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open MeasureTheory

theorem sq_average_le_integral_sq
    {X : Type*} [MeasurableSpace X] (measure : Measure X) [IsFiniteMeasure measure]
    (function : X → ℝ) (hfunction : MemLp function 2 measure)
    (hpositive : 0 < measure.real Set.univ) :
    (⨍ point, function point ∂measure) ^ (2 : ℕ) ≤
      (measure.real Set.univ)⁻¹ * ∫ point, function point ^ (2 : ℕ) ∂measure := by
  let mean := ⨍ point, function point ∂measure
  have hfunctionIntegral : Integrable function measure := MemLp.integrable (by norm_num) hfunction
  have hsquare : Integrable (fun point => function point ^ (2 : ℕ)) measure :=
    (memLp_two_iff_integrable_sq hfunction.aestronglyMeasurable).mp hfunction
  have hvarianceIntegral :
      (∫ point, (function point - mean) ^ (2 : ℕ) ∂measure) =
        (∫ point, function point ^ (2 : ℕ) ∂measure) -
          mean ^ (2 : ℕ) * measure.real Set.univ := by
    have hexpression : (fun point => (function point - mean) ^ (2 : ℕ)) =
        fun point => function point ^ (2 : ℕ) - (2 * mean) * function point + mean ^ (2 : ℕ) := by
      funext point
      ring
    have hlinear : Integrable (fun point => (2 * mean) * function point) measure :=
      hfunctionIntegral.const_mul (2 * mean)
    have hquadratic : Integrable
        (fun point => function point ^ (2 : ℕ) - (2 * mean) * function point) measure :=
      hsquare.sub hlinear
    rw [hexpression, integral_add hquadratic (integrable_const _),
      integral_sub hsquare hlinear, integral_const_mul, integral_const]
    have hmean : (∫ point, function point ∂measure) = measure.real Set.univ * mean := by
      dsimp only [mean]
      rw [average_eq, smul_eq_mul]
      field_simp [hpositive.ne']
    rw [hmean]
    simp only [smul_eq_mul]
    ring
  have hnonnegative : 0 ≤ (∫ point, function point ^ (2 : ℕ) ∂measure) -
      mean ^ (2 : ℕ) * measure.real Set.univ := by
    rw [← hvarianceIntegral]
    exact integral_nonneg fun point => sq_nonneg _
  change mean ^ (2 : ℕ) ≤ _
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ hpositive).mpr (by linarith only [hnonnegative])

end

end JSPPenrose
