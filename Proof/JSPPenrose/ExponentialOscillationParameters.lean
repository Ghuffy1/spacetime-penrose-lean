module

public import JSPPenrose.ExponentialGapBounds

/-! Scalar choices for the paired exponential oscillation reduction. -/

@[expose] public section

namespace JSPPenrose

theorem exponential_oscillation_gain
    (rate bound reduction : ℝ) (hrate : 0 < rate) (hbound : 0 ≤ bound)
    (hreduction : 0 < reduction) (hsmall : reduction < 1) :
    let lowerSlope := rate * Real.exp (-rate * bound) / 2
    let upperSlope := rate * Real.exp (rate * bound)
    0 < lowerSlope * reduction / (2 * upperSlope) ∧
      lowerSlope * reduction / (2 * upperSlope) < 1 := by
  dsimp only
  have hlower : 0 < rate * Real.exp (-rate * bound) / 2 := by positivity
  have hupper : 0 < rate * Real.exp (rate * bound) := by positivity
  have hexponential : Real.exp (-rate * bound) ≤ Real.exp (rate * bound) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hrate.le hbound])
  have hslope : rate * Real.exp (-rate * bound) / 2 ≤ rate * Real.exp (rate * bound) := by
    have h := mul_le_mul_of_nonneg_left hexponential hrate.le
    linarith
  constructor
  · exact div_pos (mul_pos hlower hreduction) (by positivity)
  · apply (div_lt_iff₀ (by positivity : 0 < 2 * (rate * Real.exp (rate * bound)))).mpr
    rw [one_mul]
    calc
      _ < rate * Real.exp (-rate * bound) / 2 :=
        (mul_lt_mul_of_pos_left hsmall hlower).trans_eq (mul_one _)
      _ ≤ rate * Real.exp (rate * bound) := hslope
      _ < 2 * (rate * Real.exp (rate * bound)) := by linarith

theorem exists_oscillation_budget_constant
    (correctorConstant forcingConstant levelSlope reduction threshold : ℝ)
    (hcorrector : 0 ≤ correctorConstant) (hforcing : 0 ≤ forcingConstant)
    (hslope : 0 < levelSlope) (hreduction : 0 < reduction) (hthreshold : 0 < threshold) :
    ∃ constant > 0, ∀ (radiusPower radius width : ℝ),
      0 ≤ radiusPower → 0 ≤ radius → constant * (radiusPower + radius) ≤ width →
      correctorConstant * radiusPower ≤ (levelSlope * width) * reduction / 2 ∧
        forcingConstant * radius ≤ threshold * (levelSlope * width) := by
  let constant := 2 * correctorConstant / (levelSlope * reduction) +
    forcingConstant / (threshold * levelSlope) + 1
  have hfirst : 0 ≤ 2 * correctorConstant / (levelSlope * reduction) := by positivity
  have hsecond : 0 ≤ forcingConstant / (threshold * levelSlope) := by positivity
  have hconstant : 0 < constant := by dsimp only [constant]; linarith
  have hfirstBound : 2 * correctorConstant / (levelSlope * reduction) ≤ constant := by
    dsimp only [constant]
    linarith
  have hsecondBound : forcingConstant / (threshold * levelSlope) ≤ constant := by
    dsimp only [constant]
    linarith
  have hcorrectorCoefficient : 2 * correctorConstant ≤ levelSlope * reduction * constant := by
    simpa only [mul_comm constant] using
      (div_le_iff₀ (mul_pos hslope hreduction)).mp hfirstBound
  have hforcingCoefficient : forcingConstant ≤ threshold * levelSlope * constant := by
    simpa only [mul_comm constant] using
      (div_le_iff₀ (mul_pos hthreshold hslope)).mp hsecondBound
  refine ⟨constant, hconstant, ?_⟩
  intro radiusPower radius width hpower hradius hwidth
  have hpowerBound : constant * radiusPower ≤ width :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hradius) hconstant.le).trans hwidth
  have hradiusBound : constant * radius ≤ width :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hpower) hconstant.le).trans hwidth
  constructor
  · have hscaled : 2 * correctorConstant * radiusPower ≤ levelSlope * reduction * width := by
      calc
        _ ≤ (levelSlope * reduction * constant) * radiusPower :=
          mul_le_mul_of_nonneg_right hcorrectorCoefficient hpower
        _ = (levelSlope * reduction) * (constant * radiusPower) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpowerBound (mul_pos hslope hreduction).le
    nlinarith only [hscaled]
  · calc
      _ ≤ (threshold * levelSlope * constant) * radius :=
        mul_le_mul_of_nonneg_right hforcingCoefficient hradius
      _ = (threshold * levelSlope) * (constant * radius) := by ring
      _ ≤ (threshold * levelSlope) * width :=
        mul_le_mul_of_nonneg_left hradiusBound (mul_pos hthreshold hslope).le
      _ = _ := by ring

end JSPPenrose
