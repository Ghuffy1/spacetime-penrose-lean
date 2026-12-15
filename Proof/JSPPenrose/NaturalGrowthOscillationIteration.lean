module

public import JSPPenrose.NaturalGrowthOscillation
public import JSPPenrose.WeakFluxEquationRestriction
public import JSPPenrose.BoundedNestedOscillation
public import JSPPenrose.EllipticOscillationIteration

/-! The original natural-growth equation gives geometrically shrinking value intervals. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set EllipticPdes
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

theorem quarterRadius_rpow (radius power : ℝ) (hradius : 0 ≤ radius) (index : ℕ) :
    DeGiorgi.quarterRadius radius index ^ power =
      radius ^ power * ((1 / 4 : ℝ) ^ power) ^ index := by
  rw [DeGiorgi.quarterRadius, Real.mul_rpow hradius (pow_nonneg (by norm_num) _),
    ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 1 / 4)]

theorem exists_geometric_natural_growth_oscillation
    (commonRadius massCoefficient beta ellipticity coefficientBound driftBound sourceBound bound : ℝ)
    (hcommonRadius : 0 < commonRadius) (hcommonUnit : commonRadius ≤ 1)
    (hmassCoefficient : 0 ≤ massCoefficient) (hbeta : 0 < beta) (hbetaUpper : beta ≤ 2)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hdriftBound : 0 ≤ driftBound) (hsourceBound : 0 ≤ sourceBound) (hbound : 0 ≤ bound) :
    ∃ rate > 0, rate < 1 ∧ ∃ boundConstant > 0,
      ∀ (center : EuclideanSpace ℝ (Fin 3)) (radius : ℝ),
        0 < radius → 4 * radius ≤ commonRadius →
      ∀ (coefficient : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
        AEStronglyMeasurable coefficient (volume.restrict (ball center radius)) →
        (∀ᵐ point ∂volume.restrict (ball center radius), ‖coefficient point‖ ≤ coefficientBound) →
        (∀ᵐ point ∂volume.restrict (ball center radius), ∀ vector,
          ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector) →
      ∀ (drift : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (ball center radius)))
        (value : EuclideanSpace ℝ (Fin 3) → ℝ)
        (derivative : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (source measureDensity : EuclideanSpace ℝ (Fin 3) → ℝ),
        HasWeakFDerivOn ⟨ball center radius, isOpen_ball⟩ value
          (fun point => innerSL ℝ (derivative point)) volume →
        Measurable value → MemLp derivative 2 (volume.restrict (ball center radius)) →
        Integrable source (volume.restrict (ball center radius)) →
        Integrable measureDensity (volume.restrict (ball center radius)) → Measurable measureDensity →
        (∀ᵐ point ∂volume.restrict (ball center radius), 0 ≤ measureDensity point) →
        (∀ test : testFunctions (ball center radius),
          (∫ point in ball center radius, inner ℝ (coefficient point (derivative point) + drift point)
            (gradient (test : EuclideanSpace ℝ (Fin 3) → ℝ) point)) =
              ∫ point in ball center radius, -source point * (test : EuclideanSpace ℝ (Fin 3) → ℝ) point) →
        (∀ᵐ point ∂volume.restrict (ball center radius), |value point| ≤ bound) →
        (∀ᵐ point ∂volume.restrict (ball center radius),
          |source point| ≤ sourceBound * (1 + ‖derivative point‖ ^ 2) + measureDensity point) →
        (∀ᵐ point ∂volume.restrict (ball center radius), ‖drift point‖ ≤ driftBound) →
        (∀ point size, 0 < size → size ≤ commonRadius →
          (∫⁻ other in ball point size, ENNReal.ofReal (measureDensity other)) ≤
            ENNReal.ofReal (massCoefficient * size ^ (1 + beta))) →
      ∀ initialLower initialUpper : ℝ,
        -bound ≤ initialLower → initialLower ≤ initialUpper → initialUpper ≤ bound →
        (∀ᵐ point ∂volume.restrict (ball center radius),
          initialLower ≤ value point ∧ value point ≤ initialUpper) →
        ∃ lower upper : ℕ → ℝ,
          lower 0 = initialLower ∧ upper 0 = initialUpper ∧ Monotone lower ∧ Antitone upper ∧
          (∀ index, lower index ≤ upper index) ∧
          (∀ index, ∀ᵐ point ∂volume.restrict (ball center (DeGiorgi.quarterRadius radius index)),
            lower index ≤ value point ∧ value point ≤ upper index) ∧
          ∀ index, upper index - lower index ≤
            boundConstant * (initialUpper - initialLower + radius ^ beta + radius) * rate ^ index := by
  obtain ⟨contraction, hcontraction, hcontractionSmall, errorConstant, herrorConstant, hcontract⟩ :=
    exists_natural_growth_interval_contraction commonRadius massCoefficient beta ellipticity
      coefficientBound driftBound sourceBound bound hcommonRadius hcommonUnit hmassCoefficient
      hbeta hbetaUpper hellipticity hcoefficientBound hdriftBound hsourceBound hbound
  let spatialRate := max ((1 / 4 : ℝ) ^ beta) (1 / 4)
  have hspatial : 0 ≤ spatialRate := (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (le_max_right _ _)
  have hspatialSmall : spatialRate < 1 := max_lt
    (Real.rpow_lt_one (by norm_num) (by norm_num) hbeta) (by norm_num)
  have hmaximumSmall : max contraction spatialRate < 1 :=
    max_lt hcontractionSmall hspatialSmall
  let rate := (1 + max contraction spatialRate) / 2
  have hrate : 0 < rate := by dsimp only [rate]; positivity
  have hrateSmall : rate < 1 := by
    dsimp only [rate]
    linarith
  have hcontractionRate : contraction < rate := by
    dsimp only [rate]
    linarith [le_max_left contraction spatialRate]
  have hspatialRate : spatialRate ≤ rate := by
    dsimp only [rate]
    linarith [le_max_right contraction spatialRate]
  let boundConstant := 1 + errorConstant / (rate - contraction)
  have hboundConstant : 0 < boundConstant := by dsimp only [boundConstant]; positivity
  refine ⟨rate, hrate, hrateSmall, boundConstant, hboundConstant, ?_⟩
  intro center radius hradius hradiusSmall coefficient hcoefficient hcoefficientNorm hcoercive
    drift value derivative source measureDensity hweak hvalue hderivative hsource hmeasure
    hmeasureMeasurable hmeasureNonnegative hequation hbounded hsourceGrowth hdrift hmorrey
    initialLower initialUpper hinitialLower hinitialOrder hinitialUpper hinitialRange
  let size := radius ^ beta + radius
  have hsize : 0 ≤ size := add_nonneg (Real.rpow_nonneg hradius.le _) hradius.le
  have hstep (index : ℕ) (lower upper : ℝ) (hlower : initialLower ≤ lower)
      (hupper : upper ≤ initialUpper) (horder : lower ≤ upper)
      (hrange : ∀ᵐ point ∂volume.restrict (ball center (DeGiorgi.quarterRadius radius index)),
        lower ≤ value point ∧ value point ≤ upper) :
      ∃ newLower newUpper, lower ≤ newLower ∧ newUpper ≤ upper ∧ newLower ≤ newUpper ∧
        (∀ᵐ point ∂volume.restrict (ball center (DeGiorgi.quarterRadius radius (index + 1))),
          newLower ≤ value point ∧ value point ≤ newUpper) ∧
        newUpper - newLower ≤ contraction * (upper - lower) +
          errorConstant * size * spatialRate ^ index := by
    have hsubset : ball center (DeGiorgi.quarterRadius radius index) ⊆ ball center radius :=
      ball_subset_ball (DeGiorgi.quarterRadius_le hradius.le index)
    have hmeasureLe : volume.restrict (ball center (DeGiorgi.quarterRadius radius index)) ≤
        volume.restrict (ball center radius) := Measure.restrict_mono hsubset le_rfl
    have hdriftLp := (Lp.memLp drift).mono_measure hmeasureLe
    let localDrift := hdriftLp.toLp drift
    have hlocalEquation := weak_flux_equation_restrict hsubset
      (fun point => coefficient point (derivative point) + drift point) (fun point => -source point) hequation
    have hlocalEquation' (test : testFunctions (ball center (DeGiorgi.quarterRadius radius index))) :
        (∫ point in ball center (DeGiorgi.quarterRadius radius index),
          inner ℝ (coefficient point (derivative point) + localDrift point)
            (gradient (test : EuclideanSpace ℝ (Fin 3) → ℝ) point)) =
          ∫ point in ball center (DeGiorgi.quarterRadius radius index), -source point * (test : EuclideanSpace ℝ (Fin 3) → ℝ) point := by
      apply (integral_congr_ae ?_).trans (hlocalEquation test)
      filter_upwards [hdriftLp.coeFn_toLp] with point hpoint
      rw [hpoint]
    have hlocalDrift : ∀ᵐ point ∂volume.restrict (ball center (DeGiorgi.quarterRadius radius index)),
        ‖localDrift point‖ ≤ driftBound := by
      filter_upwards [hdriftLp.coeFn_toLp, ae_restrict_of_ae_restrict_of_subset hsubset hdrift]
        with point hpoint hboundAt
      rwa [hpoint]
    obtain ⟨newLower, newUpper, hnewLower, hnewUpper, hnewOrder, hnewRange, hnewWidth⟩ :=
      hcontract center (DeGiorgi.quarterRadius radius index) (DeGiorgi.quarterRadius_pos hradius index)
        (by nlinarith [DeGiorgi.quarterRadius_le hradius.le index]) coefficient
        (hcoefficient.mono_measure hmeasureLe)
        (ae_restrict_of_ae_restrict_of_subset hsubset hcoefficientNorm)
        (ae_restrict_of_ae_restrict_of_subset hsubset hcoercive) localDrift value derivative source measureDensity
        (hweak.mono hsubset) hvalue (hderivative.mono_measure hmeasureLe)
        (hsource.mono_measure hmeasureLe) (hmeasure.mono_measure hmeasureLe) hmeasureMeasurable
        (ae_restrict_of_ae_restrict_of_subset hsubset hmeasureNonnegative) hlocalEquation'
        (ae_restrict_of_ae_restrict_of_subset hsubset hbounded)
        (ae_restrict_of_ae_restrict_of_subset hsubset hsourceGrowth) hlocalDrift hmorrey
        lower upper (hinitialLower.trans hlower) horder (hupper.trans hinitialUpper) hrange
    refine ⟨newLower, newUpper, hnewLower, hnewUpper, hnewOrder, ?_, ?_⟩
    · simpa only [DeGiorgi.quarterRadius_succ] using hnewRange
    · apply hnewWidth.trans
      apply add_le_add le_rfl
      have hfirst : DeGiorgi.quarterRadius radius index ^ beta ≤ radius ^ beta * spatialRate ^ index := by
        rw [quarterRadius_rpow radius beta hradius.le]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _) index)
          (Real.rpow_nonneg hradius.le _)
      have hsecond : DeGiorgi.quarterRadius radius index ≤ radius * spatialRate ^ index :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (le_max_right _ _) index) hradius.le
      calc
        _ ≤ errorConstant * (radius ^ beta * spatialRate ^ index + radius * spatialRate ^ index) :=
          mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) herrorConstant.le
        _ = _ := by dsimp only [size]; ring
  obtain ⟨lower, upper, hlowerZero, hupperZero, hlowerMono, hupperAnti, horder, hrange, hwidthStep⟩ :=
    DeGiorgi.exists_nested_oscillation_intervals_between volume
      (fun index => ball center (DeGiorgi.quarterRadius radius index)) value contraction
      (fun index => errorConstant * size * spatialRate ^ index) initialLower initialUpper hinitialOrder
      (by simpa only [DeGiorgi.quarterRadius, pow_zero, mul_one] using hinitialRange) hstep
  let widthBound := initialUpper - initialLower + errorConstant * size / (rate - contraction)
  have hwidthBound : ∀ index, upper index - lower index ≤ widthBound * rate ^ index := by
    apply DeGiorgi.geometric_oscillation_bound hcontraction.le hspatial hspatialRate hrate.le
      (mul_nonneg herrorConstant.le hsize)
    · rw [hlowerZero, hupperZero]
      dsimp only [widthBound]
      exact le_add_of_nonneg_right (div_nonneg (mul_nonneg herrorConstant.le hsize)
        (sub_pos.mpr hcontractionRate).le)
    · dsimp only [widthBound]
      rw [add_mul, div_mul_cancel₀ _ (sub_pos.mpr hcontractionRate).ne']
      exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hinitialOrder)
        (sub_pos.mpr hcontractionRate).le)
    · exact hwidthStep
  refine ⟨lower, upper, hlowerZero, hupperZero, hlowerMono, hupperAnti, horder, hrange, ?_⟩
  intro index
  apply (hwidthBound index).trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hrate.le index)
  have hconstantOne : 1 ≤ boundConstant := by
    dsimp only [boundConstant]
    exact le_add_of_nonneg_right (div_nonneg herrorConstant.le (sub_pos.mpr hcontractionRate).le)
  have hconstantError : errorConstant / (rate - contraction) ≤ boundConstant := by
    dsimp only [boundConstant]
    exact le_add_of_nonneg_left zero_le_one
  rw [add_assoc (initialUpper - initialLower)]
  change initialUpper - initialLower + errorConstant * size / (rate - contraction) ≤
    boundConstant * (initialUpper - initialLower + size)
  rw [show errorConstant * size / (rate - contraction) =
    (errorConstant / (rate - contraction)) * size by ring, mul_add boundConstant (initialUpper - initialLower) size]
  exact add_le_add
    (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hconstantOne (sub_nonneg.mpr hinitialOrder))
    (mul_le_mul_of_nonneg_right hconstantError hsize)

end

end JSPPenrose
