module

public import JSPPenrose.MorreyWeakPotentialBound
public import JSPPenrose.PowerTailIntegral
public import JSPPenrose.MorreyRieszL2

/-! A common moment above exponent two for the actual Riesz integral. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal

theorem normalized_riesz_potential_moment_bound_with_constant
    (center : EuclideanSpace ℝ (Fin 3)) (radius commonRadius bound beta epsilon power : ℝ)
    (hradius : 0 < radius) (hsmall : 2 * radius ≤ commonRadius) (hbound : 0 ≤ bound)
    (hepsilon : 0 < epsilon) (hepsilonSmall : epsilon < 1) (hgap : epsilon < beta)
    (hpower : 0 < power) (hpowerGap : power < 2 + 2 * beta / (1 + epsilon)) :
    let rowBound := ((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) *
      (2 * radius) ^ epsilon) / (1 - (1 / 2 : ℝ) ^ epsilon)
    let farCoefficient := 4 * rowBound
    let nearCoefficient := 16 * (Real.pi * 4 / 3) * bound /
      ((1 - (1 / 2 : ℝ) ^ epsilon) * (1 - (1 / 2 : ℝ) ^ (beta - epsilon)))
    let tailExponent := 2 + 2 * beta / (1 + epsilon)
    let tailConstant := 4 * nearCoefficient * farCoefficient ^ (beta / (1 + epsilon))
    let threshold := Real.sqrt (farCoefficient * radius ^ (-(1 + epsilon)))
    let massBound := bound * radius ^ (1 + beta)
    let momentConstant := threshold ^ power * massBound +
      power * tailConstant * threshold ^ (power - tailExponent) / (tailExponent - power)
    0 ≤ momentConstant ∧
      ∀ (measure : Measure (EuclideanSpace ℝ (Fin 3))) [SFinite measure],
        (∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
          measure (closedBall point size) ≤ ENNReal.ofReal (bound * size ^ (1 + beta))) →
        ∀ value : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞, Measurable value →
          (∫⁻ point in ball center radius, value point ^ (2 : ℕ)) ≤ 1 →
          (∫⁻ point in ball center radius,
            (∫⁻ other in ball center radius, value other *
              ENNReal.ofReal ((dist point other) ^ (-2 : ℝ))) ^ power ∂measure) ≤
            ENNReal.ofReal momentConstant := by
  let rowBound := ((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) *
    (2 * radius) ^ epsilon) / (1 - (1 / 2 : ℝ) ^ epsilon)
  let farCoefficient := 4 * rowBound
  let nearCoefficient := 16 * (Real.pi * 4 / 3) * bound /
    ((1 - (1 / 2 : ℝ) ^ epsilon) * (1 - (1 / 2 : ℝ) ^ (beta - epsilon)))
  let tailExponent := 2 + 2 * beta / (1 + epsilon)
  let tailConstant := 4 * nearCoefficient * farCoefficient ^ (beta / (1 + epsilon))
  have hdenominator : 0 < 1 - (1 / 2 : ℝ) ^ epsilon :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hepsilon)
  have hgapDenominator : 0 < 1 - (1 / 2 : ℝ) ^ (beta - epsilon) :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hgap))
  have hrow : 0 < rowBound := by dsimp only [rowBound]; positivity
  have hfar : 0 < farCoefficient := by dsimp only [farCoefficient]; positivity
  have hnear : 0 ≤ nearCoefficient := by dsimp only [nearCoefficient]; positivity
  have htailConstant : 0 ≤ tailConstant := by dsimp only [tailConstant]; positivity
  let threshold := Real.sqrt (farCoefficient * radius ^ (-(1 + epsilon)))
  have hthreshold : 0 < threshold := Real.sqrt_pos.mpr
    (mul_pos hfar (Real.rpow_pos_of_pos hradius _))
  have hthresholdSquare : threshold ^ (2 : ℕ) =
      farCoefficient * radius ^ (-(1 + epsilon)) := Real.sq_sqrt (by positivity)
  have hlarge (level : ℝ) (hlevel : threshold ≤ level) :
      0 < level ∧ farCoefficient * radius ^ (-(1 + epsilon)) ≤ level ^ (2 : ℕ) := by
    refine ⟨hthreshold.trans_le hlevel, ?_⟩
    rw [← hthresholdSquare]
    nlinarith
  let massBound := bound * radius ^ (1 + beta)
  let momentConstant := threshold ^ power * massBound +
    power * tailConstant * threshold ^ (power - tailExponent) / (tailExponent - power)
  have hmassBound : 0 ≤ massBound := by dsimp only [massBound]; positivity
  have htailPart : 0 ≤ power * tailConstant * threshold ^ (power - tailExponent) /
      (tailExponent - power) :=
    div_nonneg (mul_nonneg (mul_nonneg hpower.le htailConstant)
      (Real.rpow_nonneg hthreshold.le _)) (sub_pos.mpr hpowerGap).le
  have hmoment : 0 ≤ momentConstant := by
    dsimp only [momentConstant]
    exact add_nonneg (mul_nonneg (Real.rpow_nonneg hthreshold.le _) hmassBound) htailPart
  refine ⟨hmoment, ?_⟩
  intro measure hfinite hmorrey value hvalue henergy
  let potential := fun point : EuclideanSpace ℝ (Fin 3) =>
    ∫⁻ other in ball center radius, value other *
      ENNReal.ofReal ((dist point other) ^ (-2 : ℝ))
  have hpotential : Measurable potential :=
    ((hvalue.comp measurable_snd).mul
      (((continuous_fst.dist continuous_snd).measurable.pow measurable_const).ennreal_ofReal)).lintegral_prod_right
  have hmass : measure (ball center radius) ≤ ENNReal.ofReal massBound :=
    (measure_mono ball_subset_closedBall).trans
      (hmorrey center (mem_ball_self hradius) radius hradius (by linarith))
  letI : IsFiniteMeasure (measure.restrict (ball center radius)) :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmass)
  have htail (level : ℝ) (hlevel : threshold ≤ level) :
      (measure.restrict (ball center radius)) {point | level ≤ (potential point).toReal} ≤
        ENNReal.ofReal (tailConstant * level ^ (-tailExponent)) := by
    obtain ⟨hlevelPositive, hlevelLarge⟩ := hlarge level hlevel
    have h := riesz_potential_high_level_bound measure center radius commonRadius bound beta
      epsilon level hradius (by linarith) hbound hepsilon hepsilonSmall hgap
      value hvalue hmorrey 1 (by norm_num) (by simpa only [ENNReal.ofReal_one] using henergy)
      hlevelPositive (by simpa only [farCoefficient, mul_one] using hlevelLarge)
    apply (measure_mono (t:={point | ENNReal.ofReal level ≤ potential point}) (fun point hp => ENNReal.ofReal_le_of_le_toReal hp)).trans
    simpa only [potential, tailConstant, tailExponent, farCoefficient, nearCoefficient, rowBound,
      mul_one] using h
  have hmomentBound := power_integral_le_of_power_tail
    (measure.restrict (ball center radius)) (fun point => (potential point).toReal)
    hpotential.ennreal_toReal (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    threshold tailConstant tailExponent power hthreshold htailConstant hpower hpowerGap htail
  have hsquare := riesz_two_lintegral_sq_le_of_morrey measure center radius commonRadius bound beta
    epsilon hradius hsmall hbound hepsilon hepsilonSmall hgap hmorrey value hvalue
  have henergyFinite : (∫⁻ point in ball center radius, value point ^ (2 : ℕ)) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) henergy
  have hsquareFinite : (∫⁻ point in ball center radius, potential point ^ (2 : ℕ) ∂measure) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ hsquare
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      henergyFinite
  have hpotentialFinite : ∀ᵐ point ∂measure.restrict (ball center radius), potential point ≠ ∞ := by
    filter_upwards [ae_lt_top (hpotential.pow_const (2 : ℕ)) hsquareFinite] with point hpoint
    exact ((ENNReal.pow_lt_top_iff.mp hpoint).resolve_right (by norm_num)).ne
  have hpowerIntegral : (∫⁻ point in ball center radius,
      ENNReal.ofReal ((potential point).toReal ^ power) ∂measure) =
      ∫⁻ point in ball center radius, potential point ^ power ∂measure := by
    apply lintegral_congr_ae
    filter_upwards [hpotentialFinite] with point hpoint
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hpower.le,
      ENNReal.ofReal_toReal hpoint]
  rw [hpowerIntegral, Measure.restrict_apply_univ] at hmomentBound
  apply hmomentBound.trans
  change ENNReal.ofReal (threshold ^ power) * measure (ball center radius) + _ ≤ _
  have hmassTerm := mul_le_mul_right hmass (ENNReal.ofReal (threshold ^ power))
  calc
    _ ≤ ENNReal.ofReal (threshold ^ power) * ENNReal.ofReal massBound + _ :=
      add_le_add hmassTerm le_rfl
    _ = ENNReal.ofReal momentConstant := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hthreshold.le _),
        ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hthreshold.le _) hmassBound)
          htailPart]

theorem exists_normalized_riesz_potential_moment_bound
    (center : EuclideanSpace ℝ (Fin 3)) (radius commonRadius bound beta epsilon power : ℝ)
    (hradius : 0 < radius) (hsmall : 2 * radius ≤ commonRadius) (hbound : 0 ≤ bound)
    (hepsilon : 0 < epsilon) (hepsilonSmall : epsilon < 1) (hgap : epsilon < beta)
    (hpower : 0 < power) (hpowerGap : power < 2 + 2 * beta / (1 + epsilon)) :
    ∃ momentConstant ≥ 0,
      ∀ (measure : Measure (EuclideanSpace ℝ (Fin 3))) [SFinite measure],
        (∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
          measure (closedBall point size) ≤ ENNReal.ofReal (bound * size ^ (1 + beta))) →
        ∀ value : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞, Measurable value →
          (∫⁻ point in ball center radius, value point ^ (2 : ℕ)) ≤ 1 →
          (∫⁻ point in ball center radius,
            (∫⁻ other in ball center radius, value other *
              ENNReal.ofReal ((dist point other) ^ (-2 : ℝ))) ^ power ∂measure) ≤
            ENNReal.ofReal momentConstant := by
  have h := normalized_riesz_potential_moment_bound_with_constant center radius commonRadius
    bound beta epsilon power hradius hsmall hbound hepsilon hepsilonSmall hgap hpower hpowerGap
  exact ⟨_, h.1, h.2⟩

end

end JSPPenrose
