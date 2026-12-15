module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace JSPPenrose

noncomputable section

/-- Algebraic invariant mass of an energy and momentum magnitude. -/
def invariantMass (energy momentumMagnitude : ℝ) : ℝ :=
  Real.sqrt (energy ^ 2 - momentumMagnitude ^ 2)

/-- The area radius appearing in the three-dimensional Penrose inequality. -/
def penroseAreaRadius (area : ℝ) : ℝ :=
  Real.sqrt (area / (16 * Real.pi))

theorem chargeRadicand_nonneg {energy momentumMagnitude : ℝ}
    (hp : 0 ≤ momentumMagnitude) (he : momentumMagnitude ≤ energy) :
    0 ≤ energy ^ 2 - momentumMagnitude ^ 2 := by
  nlinarith

theorem penroseAreaRadius_nonneg (area : ℝ) : 0 ≤ penroseAreaRadius area :=
  Real.sqrt_nonneg _

theorem invariantMass_nonneg (energy momentumMagnitude : ℝ) :
    0 ≤ invariantMass energy momentumMagnitude :=
  Real.sqrt_nonneg _

theorem penrose_iff_squared_bound {energy momentumMagnitude area : ℝ}
    (hp : 0 ≤ momentumMagnitude) (he : momentumMagnitude ≤ energy) (ha : 0 ≤ area) :
    penroseAreaRadius area ≤ invariantMass energy momentumMagnitude ↔
      area ≤ 16 * Real.pi * (energy ^ 2 - momentumMagnitude ^ 2) := by
  have hconstant : 0 < (16 : ℝ) * Real.pi := by positivity
  have harea : 0 ≤ area / (16 * Real.pi) := div_nonneg ha hconstant.le
  have hcharge := chargeRadicand_nonneg hp he
  have hareaSq := Real.sq_sqrt harea
  have hmassSq := Real.sq_sqrt hcharge
  have hareaRoot := Real.sqrt_nonneg (area / (16 * Real.pi))
  have hmassRoot := Real.sqrt_nonneg (energy ^ 2 - momentumMagnitude ^ 2)
  unfold penroseAreaRadius invariantMass
  constructor
  · intro h
    have hsquared : area / (16 * Real.pi) ≤ energy ^ 2 - momentumMagnitude ^ 2 := by
      nlinarith
    simpa only [mul_comm] using (div_le_iff₀ hconstant).mp hsquared
  · intro h
    have hsquared : area / (16 * Real.pi) ≤ energy ^ 2 - momentumMagnitude ^ 2 :=
      (div_le_iff₀ hconstant).mpr (by simpa only [mul_comm] using h)
    nlinarith

end

end JSPPenrose
