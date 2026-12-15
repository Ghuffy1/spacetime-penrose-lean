module

public import JSPPenrose.MorreyMomentScale

/-! The weighted gradient Sobolev constant has its common radius dependence. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set EllipticPdes
open scoped Topology ENNReal

theorem exists_scaled_morrey_gradient_sobolev_bound
    (beta epsilon power : ℝ)
    (hepsilon : 0 < epsilon) (hepsilonSmall : epsilon < 1) (hgap : epsilon < beta)
    (hpower : 0 < power) (hpowerGap : power < 2 + 2 * beta / (1 + epsilon)) :
    ∃ constant > 0,
      ∀ (center : EuclideanSpace ℝ (Fin 3)) (radius commonRadius bound : ℝ),
        0 < radius → radius ≤ 1 → 2 * radius ≤ commonRadius → 0 < bound →
        ∀ (measure : Measure (EuclideanSpace ℝ (Fin 3))) [SFinite measure],
          measure ≪ volume →
          (∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
            measure (closedBall point size) ≤ ENNReal.ofReal (bound * size ^ (1 + beta))) →
          ∀ function : H1Graph.H01 volume (ball center radius),
            (∫⁻ point in ball center radius,
              ENNReal.ofReal (‖H1Graph.fnL function.val point‖ ^ power) ∂measure) ≤
                ENNReal.ofReal ((constant * bound * radius ^ (1 + beta - power / 2)) *
                  ‖H1Graph.gradL function.val‖ ^ power) := by
  let omega := Real.pi * 4 / 3
  let firstDenominator := 1 - (1 / 2 : ℝ) ^ epsilon
  let secondDenominator := 1 - (1 / 2 : ℝ) ^ (beta - epsilon)
  let farConstant := 32 * omega / firstDenominator
  let nearConstant := 16 * omega / (firstDenominator * secondDenominator)
  let tailExponent := 2 + 2 * beta / (1 + epsilon)
  let momentConstant := farConstant ^ (power / 2) +
    (4 * power * nearConstant * farConstant ^ (power / 2 - 1)) / (tailExponent - power)
  let valueConstant := (2 : ℝ) ^ power *
    ((8 / (3 * omega)) ^ power * momentConstant + (2 / omega) ^ (power / 2))
  let constant := valueConstant * (Real.sqrt 3) ^ power
  have homega : 0 < omega := by dsimp only [omega]; positivity
  have hfirst : 0 < firstDenominator :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hepsilon)
  have hsecond : 0 < secondDenominator :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hgap))
  have hfar : 0 < farConstant := div_pos (mul_pos (by norm_num) homega) hfirst
  have hnear : 0 < nearConstant := div_pos (mul_pos (by norm_num) homega) (mul_pos hfirst hsecond)
  have hmoment : 0 < momentConstant := by
    dsimp only [momentConstant]
    exact add_pos (Real.rpow_pos_of_pos hfar _) (div_pos (by positivity) (sub_pos.mpr hpowerGap))
  have hvalue : 0 < valueConstant := by dsimp only [valueConstant]; positivity
  have hconstant : 0 < constant := by dsimp only [constant]; positivity
  refine ⟨constant, hconstant, ?_⟩
  intro center radius commonRadius bound hradius hunit hsmall hbound measure hfinite habsolutelyContinuous hmorrey function
  let rawFar := 4 * (((2 : ℝ) ^ (3 - epsilon) * omega * (2 * radius) ^ epsilon) / firstDenominator)
  let threshold := Real.sqrt (rawFar * radius ^ (-(1 + epsilon)))
  let massBound := bound * radius ^ (1 + beta)
  let rawMoment := threshold ^ power * massBound +
    power * (4 * (nearConstant * bound) * rawFar ^ (beta / (1 + epsilon))) *
      threshold ^ (power - tailExponent) / (tailExponent - power)
  let factor := (2 * radius) ^ (3 : ℕ) / (3 * volume.real (ball center radius))
  let meanBound := Real.sqrt ((volume.real (ball center radius))⁻¹ * (2 * radius ^ (2 : ℕ)))
  let rawValueConstant := (2 : ℝ) ^ power *
    (factor ^ power * rawMoment + meanBound ^ power * massBound)
  have hfarScale : rawFar = farConstant * radius ^ epsilon :=
    raw_far_coefficient_scale radius epsilon hradius
  have hthreshold : threshold = Real.sqrt (farConstant * radius ^ (-1 : ℝ)) :=
    morrey_potential_threshold_scale radius epsilon hradius
  have hmomentScale : rawMoment = bound * radius ^ (1 + beta - power / 2) * momentConstant := by
    dsimp only [rawMoment]
    rw [hthreshold, hfarScale]
    exact balanced_morrey_moment_scale farConstant nearConstant radius bound beta epsilon power
      hfar hradius (by linarith)
  have hvolume : volume.real (ball center radius) = omega * radius ^ (3 : ℕ) := by
    simp only [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hradius.le,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    dsimp only [omega]
    ring
  have hfactor : factor = 8 / (3 * omega) := by
    dsimp only [factor]
    rw [hvolume]
    field_simp [hradius.ne', homega.ne']
    <;> ring
  have hmean : meanBound = Real.sqrt ((2 / omega) * radius ^ (-1 : ℝ)) :=
    morrey_trace_mean_bound_scale center radius hradius
  have hvalueScale : rawValueConstant = valueConstant * bound * radius ^ (1 + beta - power / 2) := by
    dsimp only [rawValueConstant]
    rw [hmomentScale, hfactor, hmean]
    exact morrey_sobolev_coefficient_scale (8 / (3 * omega)) (2 / omega) momentConstant
      radius bound beta power (div_pos (by norm_num) homega) hradius
  have hraw := (h01_morrey_sobolev_bound_with_constant center radius commonRadius bound beta epsilon power
    hradius hsmall hbound.le hepsilon hepsilonSmall hgap hpower hpowerGap).2
      measure habsolutelyContinuous hmorrey function
  have hrawBound : (∫⁻ point in ball center radius,
      ENNReal.ofReal (‖H1Graph.fnL function.val point‖ ^ power) ∂measure) ≤
      ENNReal.ofReal (rawValueConstant * ‖function.val‖ ^ power) := by
    have hnearCoefficient : 16 * omega * bound / (firstDenominator * secondDenominator) =
        nearConstant * bound := by
      dsimp only [nearConstant]
      ring
    change (∫⁻ point in ball center radius,
      ENNReal.ofReal (‖H1Graph.fnL function.val point‖ ^ power) ∂measure) ≤
      ENNReal.ofReal (((2 : ℝ) ^ power *
        (factor ^ power * (threshold ^ power * massBound +
          power * (4 * (16 * omega * bound / (firstDenominator * secondDenominator)) *
            rawFar ^ (beta / (1 + epsilon))) *
            threshold ^ (power - tailExponent) / (tailExponent - power)) +
          meanBound ^ power * massBound)) * ‖function.val‖ ^ power) at hraw
    rw [hnearCoefficient] at hraw
    exact hraw
  have hpoincare := h01_ball_poincare center radius function
  have hradiusSquare : radius ^ (2 : ℕ) ≤ 1 := by nlinarith only [mul_nonneg hradius.le (sub_nonneg.mpr hunit), hunit]
  have hnormSquare := H1Graph.norm_sq_eq function.val
  have hvalueSquare : ‖H1Graph.fnL function.val‖ ^ (2 : ℕ) ≤
      2 * ‖H1Graph.gradL function.val‖ ^ (2 : ℕ) :=
    hpoincare.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hradiusSquare (by norm_num : (0 : ℝ) ≤ 2))
        (sq_nonneg ‖H1Graph.gradL function.val‖))
  have hnormBound : ‖function.val‖ ≤ Real.sqrt 3 * ‖H1Graph.gradL function.val‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    linarith only [hnormSquare, hvalueSquare]
  apply hrawBound.trans
  apply ENNReal.ofReal_le_ofReal
  rw [hvalueScale]
  have hscaled := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) hnormBound hpower.le)
    (mul_nonneg (mul_pos hvalue hbound).le (Real.rpow_nonneg hradius.le (1 + beta - power / 2)))
  rw [Real.mul_rpow (Real.sqrt_nonneg 3) (norm_nonneg _)] at hscaled
  dsimp only [constant]
  exact hscaled.trans_eq (by ring)

end

end JSPPenrose
