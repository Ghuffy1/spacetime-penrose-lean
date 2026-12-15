module

public import JSPPenrose.RescaledScalarEquation

/-!
Uniform derivative estimates for the inverse-radius-normalized functions
give the required asymptotic derivative decay of the original function.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Metric Set
open scoped Topology ContDiff BigOperators

theorem first_derivative_decay_of_rescaled_bound
    (function : SpatialPoint → ℝ) (hvalue : DerivativeDecay 0 1 function)
    (smoothRadius : ℝ)
    (hsmooth : ∀ point, smoothRadius < ‖point‖ → ContDiffAt ℝ 1 function point)
    (bound radius : ℝ) (hbound : 0 ≤ bound) (hradius : 0 ≤ radius)
    (hestimate : ∀ (scale : ℝ), radius < scale →
      ∀ (center : SpatialPoint), ‖center‖ = 4 * scale →
        ‖fderiv ℝ (rescaledCoordinateScalar function center scale) 0‖ ≤ bound) :
    DerivativeDecay 1 1 function := by
  obtain ⟨valueBound, hvalueBound, valueRadius, hvalueRadius, hvalueEstimate⟩ := hvalue
  let decayRadius := max valueRadius (max smoothRadius (4 * radius))
  let decayBound := valueBound + 16 * bound
  have hdecayBound : 0 < decayBound := by dsimp only [decayBound]; positivity
  refine ⟨decayBound, hdecayBound, decayRadius,
    hvalueRadius.trans_le (le_max_left _ _), ?_⟩
  intro order horder point hpoint
  have hvaluePoint : valueRadius < ‖point‖ := (le_max_left _ _).trans_lt hpoint
  have hsmoothPoint : smoothRadius < ‖point‖ :=
    (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hpoint)
  have hlarge : 4 * radius < ‖point‖ :=
    (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hpoint)
  have hnormPositive : 0 < ‖point‖ := hvalueRadius.trans hvaluePoint
  let scale := ‖point‖ / 4
  have hscale : 0 < scale := by dsimp only [scale]; positivity
  have hscaleRadius : radius < scale := by dsimp only [scale]; linarith
  have hcenter : ‖point‖ = 4 * scale := by dsimp only [scale]; ring
  interval_cases order
  · simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero]
    have h := hvalueEstimate 0 (by rfl) point hvaluePoint
    simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [decayBound]; linarith) (Real.rpow_nonneg (norm_nonneg point) _))
  · simp only [norm_iteratedFDeriv_one, Nat.cast_one, one_add_one_eq_two]
    have h := hestimate scale hscaleRadius point hcenter
    rw [fderiv_rescaledCoordinateScalar function point scale hscale 0
      (by simpa only [smul_zero, add_zero] using hsmooth point hsmoothPoint)] at h
    simp only [smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (sq_nonneg scale)] at h
    have hderivative : ‖fderiv ℝ function point‖ ≤ bound / scale ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hscale)).mpr (by nlinarith [h])
    have hpower : bound / scale ^ 2 = (16 * bound) * ‖point‖ ^ (-2 : ℝ) := by
      dsimp only [scale]
      rw [Real.rpow_neg (norm_nonneg point), Real.rpow_two]
      field_simp [hnormPositive.ne']
      <;> ring
    rw [hpower] at hderivative
    exact hderivative.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [decayBound]; linarith) (Real.rpow_nonneg (norm_nonneg point) _))

theorem second_derivative_decay_of_rescaled_bound
    (function : SpatialPoint → ℝ) (hfirst : DerivativeDecay 1 1 function)
    (smoothRadius : ℝ)
    (hsmooth : ∀ point, smoothRadius < ‖point‖ → ContDiffAt ℝ 2 function point)
    (bound radius : ℝ) (hbound : 0 ≤ bound) (hradius : 0 ≤ radius)
    (hestimate : ∀ (scale : ℝ), radius < scale →
      ∀ (center : SpatialPoint), ‖center‖ = 4 * scale →
        ‖iteratedFDeriv ℝ 2 (rescaledCoordinateScalar function center scale) 0‖ ≤ bound) :
    DerivativeDecay 2 1 function := by
  obtain ⟨firstBound, hfirstBound, firstRadius, hfirstRadius, hfirstEstimate⟩ := hfirst
  let decayRadius := max firstRadius (max smoothRadius (4 * radius))
  let decayBound := firstBound + 64 * bound
  have hdecayBound : 0 < decayBound := by dsimp only [decayBound]; positivity
  refine ⟨decayBound, hdecayBound, decayRadius,
    hfirstRadius.trans_le (le_max_left _ _), ?_⟩
  intro order horder point hpoint
  have hfirstPoint : firstRadius < ‖point‖ := (le_max_left _ _).trans_lt hpoint
  by_cases hlow : order ≤ 1
  · exact (hfirstEstimate order hlow point hfirstPoint).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [decayBound]; linarith)
        (Real.rpow_nonneg (norm_nonneg point) _))
  have htwo : order = 2 := by omega
  subst order
  have hsmoothPoint : smoothRadius < ‖point‖ :=
    (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hpoint)
  have hlarge : 4 * radius < ‖point‖ :=
    (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hpoint)
  have hnormPositive : 0 < ‖point‖ := hfirstRadius.trans hfirstPoint
  let scale := ‖point‖ / 4
  have hscale : 0 < scale := by dsimp only [scale]; positivity
  have hscaleRadius : radius < scale := by dsimp only [scale]; linarith
  have hcenter : ‖point‖ = 4 * scale := by dsimp only [scale]; ring
  have h := hestimate scale hscaleRadius point hcenter
  rw [iteratedFDeriv_rescaledCoordinateScalar function point scale hscale 0
    (by simpa only [Nat.cast_ofNat, smul_zero, add_zero] using hsmooth point hsmoothPoint)] at h
  simp only [Nat.reduceAdd, smul_zero, add_zero, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hscale.le 3)] at h
  have hderivative : ‖iteratedFDeriv ℝ 2 function point‖ ≤ bound / scale ^ 3 :=
    (le_div_iff₀ (pow_pos hscale 3)).mpr (by nlinarith [h])
  have hpower : bound / scale ^ 3 = (64 * bound) * ‖point‖ ^ (-3 : ℝ) := by
    dsimp only [scale]
    rw [Real.rpow_neg (norm_nonneg point), Real.rpow_ofNat]
    field_simp [hnormPositive.ne']
    <;> ring
  have hexponent : -(1 + ((2 : ℕ) : ℝ)) = (-3 : ℝ) := by norm_num
  rw [hexponent]
  rw [hpower] at hderivative
  exact hderivative.trans (mul_le_mul_of_nonneg_right
    (by dsimp only [decayBound]; linarith) (Real.rpow_nonneg (norm_nonneg point) _))

end

end JSPPenrose
