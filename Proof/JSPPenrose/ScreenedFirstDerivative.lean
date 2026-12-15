module

public import JSPPenrose.ScreenedLaplacianInverse

/-! Quantitative first derivatives of the screened inverse. -/

@[expose] public section

noncomputable section

namespace JSPPenrose.ScreenedLaplacian

open Filter MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def screenedFirstSymbol (direction frequency : E) : ℂ :=
  (2 * Real.pi * Complex.I) *
    (inner ℝ frequency direction * (1 + ‖frequency‖ ^ 2)⁻¹ : ℝ)

theorem screenedFirstSymbol_temperate (direction : E) :
    (screenedFirstSymbol direction).HasTemperateGrowth := by
  have hinverse : (fun frequency : E => (1 + ‖frequency‖ ^ 2)⁻¹).HasTemperateGrowth := by
    simpa only [Real.rpow_neg_one] using
      Function.hasTemperateGrowth_one_add_norm_sq_rpow E (-1)
  have hconstant : (fun _frequency : E => 2 * Real.pi * Complex.I).HasTemperateGrowth := by
    fun_prop
  exact hconstant.mul
    (Complex.hasTemperateGrowth_ofReal.comp
      ((Function.hasTemperateGrowth_inner_left direction).mul hinverse))

theorem screenedFirstSymbol_bound (direction frequency : E) :
    ‖screenedFirstSymbol direction frequency‖ ≤ (2 * Real.pi) * ‖direction‖ := by
  have hpositive : 0 < 1 + ‖frequency‖ ^ 2 := by positivity
  have hquotient : ‖frequency‖ / (1 + ‖frequency‖ ^ 2) ≤ 1 :=
    (div_le_one hpositive).mpr (by nlinarith only [sq_nonneg (‖frequency‖ - 1)])
  have hpair : |inner ℝ frequency direction * (1 + ‖frequency‖ ^ 2)⁻¹| ≤ ‖direction‖ := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hpositive.le)]
    calc
      _ ≤ (‖frequency‖ * ‖direction‖) * (1 + ‖frequency‖ ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (inv_nonneg.mpr hpositive.le)
      _ = (‖frequency‖ / (1 + ‖frequency‖ ^ 2)) * ‖direction‖ := by ring
      _ ≤ ‖direction‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hquotient (norm_nonneg _)
  simp only [screenedFirstSymbol, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one, Complex.norm_ofNat, abs_of_pos Real.pi_pos]
  exact mul_le_mul_of_nonneg_left (by simpa only [abs_mul] using hpair)
    (show 0 ≤ 2 * Real.pi by positivity)

theorem first_derivative_screened_inverse (direction : E)
    (source : Lp ℂ 2 (volume : Measure E)) :
    ∂_{direction} (besselPotential E ℂ (-2) (source : 𝓢'(E, ℂ))) =
      fourierMultiplierCLM ℂ (screenedFirstSymbol direction) (source : 𝓢'(E, ℂ)) := by
  have hdirection : (fun frequency : E => (inner ℝ frequency direction : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hbase : (fun frequency : E => (((1 + ‖frequency‖ ^ 2) ^ (-2 / 2 : ℝ) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  rw [lineDeriv_eq_fourierMultiplierCLM]
  unfold besselPotential
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply hbase hdirection,
    ← ContinuousLinearMap.smul_apply, ← fourierMultiplierCLM_smul (hbase.mul hdirection)]
  congr 2
  funext frequency
  simp only [screenedFirstSymbol, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  norm_num [Real.rpow_neg_one]
  push_cast
  ring

theorem exists_screened_first_derivative (direction : E)
    (source : Lp ℂ 2 (volume : Measure E)) :
    ∃ derivative : Lp ℂ 2 (volume : Measure E),
      (derivative : 𝓢'(E, ℂ)) =
        ∂_{direction} (besselPotential E ℂ (-2) (source : 𝓢'(E, ℂ))) ∧
      ‖derivative‖ ≤ (2 * Real.pi) * ‖direction‖ * ‖source‖ := by
  obtain ⟨derivative, hderivative, hnorm⟩ := exists_bounded_multiplier
    (screenedFirstSymbol direction) (screenedFirstSymbol_temperate direction)
    ((2 * Real.pi) * ‖direction‖) (by positivity) (screenedFirstSymbol_bound direction) source
  exact ⟨derivative, hderivative.trans (first_derivative_screened_inverse direction source).symm, hnorm⟩

end JSPPenrose.ScreenedLaplacian
