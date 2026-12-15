module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
Geometric oscillation decay with an inhomogeneous forcing term. The
slower geometric rate absorbs the forcing while retaining a positive
Hölder exponent.
-/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter
open scoped Topology

theorem inhomogeneous_oscillation_iteration
    {oscillation : ℕ → ℝ} {contraction spatialRate forcingBound : ℝ}
    (hcontraction : 0 ≤ contraction) (hcontractionSmall : contraction < 1)
    (hspatial : 0 ≤ spatialRate) (hspatialSmall : spatialRate < 1)
    (hforcing : 0 ≤ forcingBound)
    (hstep : ∀ index, oscillation (index + 1) ≤
      contraction * oscillation index + forcingBound * spatialRate ^ index) :
    ∃ rate, 0 < rate ∧ rate < 1 ∧ ∃ constant ≥ 0,
      ∀ index, oscillation index ≤ constant * rate ^ index := by
  let rate := (1 + max contraction spatialRate) / 2
  have hmaximum : max contraction spatialRate < 1 := max_lt hcontractionSmall hspatialSmall
  have hrate : 0 < rate := by dsimp only [rate]; positivity
  have hrateSmall : rate < 1 := by dsimp only [rate]; linarith
  have hcontractionRate : contraction < rate := by
    dsimp only [rate]
    linarith [le_max_left contraction spatialRate]
  have hspatialRate : spatialRate ≤ rate := by
    dsimp only [rate]
    linarith [le_max_right contraction spatialRate]
  let constant := max (oscillation 0) 0 + forcingBound / (rate - contraction)
  have hconstant : 0 ≤ constant := by
    dsimp only [constant]
    exact add_nonneg (le_max_right _ _) (div_nonneg hforcing (sub_pos.mpr hcontractionRate).le)
  have hforcingAbsorb : forcingBound ≤ constant * (rate - contraction) := by
    dsimp only [constant]
    rw [add_mul, div_mul_cancel₀ _ (sub_pos.mpr hcontractionRate).ne']
    exact le_add_of_nonneg_left (mul_nonneg (le_max_right _ _) (sub_pos.mpr hcontractionRate).le)
  refine ⟨rate, hrate, hrateSmall, constant, hconstant, ?_⟩
  intro index
  induction index with
  | zero =>
      simp only [pow_zero, mul_one]
      exact (le_max_left (oscillation 0) 0).trans
        (le_add_of_nonneg_right (div_nonneg hforcing (sub_pos.mpr hcontractionRate).le))
  | succ index hinduction =>
      have hforcingPower : forcingBound * spatialRate ^ index ≤ forcingBound * rate ^ index :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hspatial hspatialRate index) hforcing
      calc
        oscillation (index + 1) ≤ contraction * oscillation index + forcingBound * spatialRate ^ index := hstep index
        _ ≤ contraction * (constant * rate ^ index) + forcingBound * rate ^ index :=
          add_le_add (mul_le_mul_of_nonneg_left hinduction hcontraction) hforcingPower
        _ ≤ contraction * (constant * rate ^ index) +
            (constant * (rate - contraction)) * rate ^ index :=
          add_le_add_right (mul_le_mul_of_nonneg_right hforcingAbsorb (pow_nonneg hrate.le index)) _
        _ = constant * rate ^ (index + 1) := by rw [pow_succ]; ring

theorem exists_geometric_holder_exponent {spatialScale rate : ℝ}
    (hspatial : 0 < spatialScale) (hspatialSmall : spatialScale < 1)
    (hrate : 0 < rate) (hrateSmall : rate < 1) :
    ∃ exponent : ℝ, 0 < exponent ∧ spatialScale ^ exponent = rate := by
  let exponent := Real.log rate / Real.log spatialScale
  have hlogSpatial : Real.log spatialScale < 0 := Real.log_neg hspatial hspatialSmall
  have hlogRate : Real.log rate < 0 := Real.log_neg hrate hrateSmall
  refine ⟨exponent, div_pos_of_neg_of_neg hlogRate hlogSpatial, ?_⟩
  rw [Real.rpow_def_of_pos hspatial]
  dsimp only [exponent]
  rw [mul_div_cancel₀ _ hlogSpatial.ne, Real.exp_log hrate]

end

end JSPPenrose.DeGiorgi
