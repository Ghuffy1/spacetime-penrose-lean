module

public import JSPPenrose.NaturalGrowthExponentialGraph
public import JSPPenrose.PairedMorreyOscillation

/-! The actual bounded natural-growth weak equation contracts scalar value intervals. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set EllipticPdes
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

theorem exists_natural_growth_interval_contraction
    (commonRadius massCoefficient beta ellipticity coefficientBound driftBound sourceBound bound : ℝ)
    (hcommonRadius : 0 < commonRadius) (hcommonUnit : commonRadius ≤ 1)
    (hmassCoefficient : 0 ≤ massCoefficient) (hbeta : 0 < beta) (hbetaUpper : beta ≤ 2)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hdriftBound : 0 ≤ driftBound) (hsourceBound : 0 ≤ sourceBound) (hbound : 0 ≤ bound) :
    ∃ contraction > 0, contraction < 1 ∧ ∃ errorConstant > 0,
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
      ∀ lower upper : ℝ, -bound ≤ lower → lower ≤ upper → upper ≤ bound →
        (∀ᵐ point ∂volume.restrict (ball center radius), lower ≤ value point ∧ value point ≤ upper) →
        ∃ newLower newUpper, lower ≤ newLower ∧ newUpper ≤ upper ∧ newLower ≤ newUpper ∧
          (∀ᵐ point ∂volume.restrict (ball center (radius / 4)),
            newLower ≤ value point ∧ value point ≤ newUpper) ∧
          newUpper - newLower ≤ contraction * (upper - lower) + errorConstant * (radius ^ beta + radius) := by
  let rate := 2 * sourceBound / ellipticity + 1
  have hrate : 0 < rate := by dsimp only [rate]; positivity
  have hrateBound : 2 * sourceBound ≤ rate * ellipticity := by
    dsimp only [rate]
    rw [add_mul, div_mul_cancel₀ _ hellipticity.ne', one_mul]
    linarith
  let sourceConstant := Real.exp (rate * bound) *
    (rate * sourceBound + rate ^ 2 * driftBound ^ 2 / (2 * ellipticity))
  let sourceCoefficient := Real.exp (rate * bound) * rate
  let forcingBound := rate * Real.exp (rate * bound) * driftBound
  let sourceMass := (sourceConstant * (Real.pi * 4 / 3) + sourceCoefficient * massCoefficient) *
    (2 : ℝ) ^ (1 + beta)
  have hsourceConstant : 0 ≤ sourceConstant := by dsimp only [sourceConstant]; positivity
  have hsourceCoefficient : 0 ≤ sourceCoefficient := by dsimp only [sourceCoefficient]; positivity
  have hforcingBound : 0 ≤ forcingBound := by dsimp only [forcingBound]; positivity
  have hsourceMass : 0 ≤ sourceMass := by
    dsimp only [sourceMass]
    positivity
  obtain ⟨contraction, hcontraction, hcontractionSmall, errorConstant, herrorConstant, hcontract⟩ :=
    exists_paired_morrey_interval_contraction (commonRadius / 2) sourceMass beta ellipticity
      coefficientBound forcingBound rate bound (by linarith) hsourceMass hbeta hellipticity
      hcoefficientBound hforcingBound hrate hbound
  refine ⟨contraction, hcontraction, hcontractionSmall, errorConstant, herrorConstant, ?_⟩
  intro center radius hradius hradiusBound coefficient hcoefficient hcoefficientNorm hcoercive
    drift value derivative source measureDensity hweak hvalue hderivative hsource hmeasure
    hmeasureMeasurable hmeasureNonnegative hequation hbounded hsourceGrowth hdrift hmorrey
    lower upper hlower horder hupper hrange
  have hcoerciveRight : ∀ᵐ point ∂volume.restrict (ball center radius), ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ vector (coefficient point vector) := by
    filter_upwards [hcoercive] with point hpoint
    intro vector
    rw [real_inner_comm]
    exact hpoint vector
  obtain ⟨positive, positiveFlux, positiveForcing, hpositive, hpositiveValue,
      _hpositiveForcing, hpositiveFlux, hpositiveWeak, hpositiveBound⟩ :=
    exists_natural_growth_exponential_graph bound ellipticity driftBound sourceBound rate
      hbound hellipticity hsourceBound (by simpa only [abs_of_pos hrate] using hrateBound)
      center radius coefficient hcoefficient coefficientBound hcoefficientNorm drift value derivative
      source measureDensity hweak hvalue hderivative hsource hmeasure hmeasureMeasurable
      hmeasureNonnegative hequation hbounded hsourceGrowth hcoerciveRight hdrift
  obtain ⟨negative, negativeFlux, negativeForcing, hnegative, hnegativeValue,
      _hnegativeForcing, hnegativeFlux, hnegativeWeak, hnegativeBound⟩ :=
    exists_natural_growth_exponential_graph bound ellipticity driftBound sourceBound (-rate)
      hbound hellipticity hsourceBound
      (by simpa only [abs_neg, abs_of_pos hrate] using hrateBound)
      center radius coefficient hcoefficient coefficientBound hcoefficientNorm drift value derivative
      source measureDensity hweak hvalue hderivative hsource hmeasure hmeasureMeasurable
      hmeasureNonnegative hequation hbounded hsourceGrowth hcoerciveRight hdrift
  have hpositiveWeak' : ∀ test : testFunctions (ball center radius), (∀ point, 0 ≤ (test : EuclideanSpace ℝ (Fin 3) → ℝ) point) →
      (∫ point in ball center radius, inner ℝ (positiveFlux point)
        (gradient (test : EuclideanSpace ℝ (Fin 3) → ℝ) point)) ≤
          ∫ point in ball center radius, (test : EuclideanSpace ℝ (Fin 3) → ℝ) point
            ∂naturalGrowthSourceMeasure sourceConstant sourceCoefficient measureDensity := by
    simpa only [sourceConstant, sourceCoefficient, abs_of_pos hrate] using hpositiveWeak
  have hnegativeWeak' : ∀ test : testFunctions (ball center radius), (∀ point, 0 ≤ (test : EuclideanSpace ℝ (Fin 3) → ℝ) point) →
      (∫ point in ball center radius, inner ℝ (negativeFlux point)
        (gradient (test : EuclideanSpace ℝ (Fin 3) → ℝ) point)) ≤
          ∫ point in ball center radius, (test : EuclideanSpace ℝ (Fin 3) → ℝ) point
            ∂naturalGrowthSourceMeasure sourceConstant sourceCoefficient measureDensity := by
    simpa only [sourceConstant, sourceCoefficient, abs_neg, abs_of_pos hrate, neg_sq] using hnegativeWeak
  have hpositiveBound' : ∀ᵐ point ∂volume.restrict (ball center radius),
      ‖positiveForcing point‖ ≤ forcingBound := by
    simpa only [forcingBound, abs_of_pos hrate] using hpositiveBound
  have hnegativeBound' : ∀ᵐ point ∂volume.restrict (ball center radius),
      ‖negativeForcing point‖ ≤ forcingBound := by
    simpa only [forcingBound, abs_neg, abs_of_pos hrate] using hnegativeBound
  have hsourceMorrey := naturalGrowthSourceMeasure_closedBall_bound sourceConstant sourceCoefficient
    commonRadius massCoefficient beta hsourceConstant hsourceCoefficient hcommonUnit hmassCoefficient
    hbetaUpper measureDensity hmorrey
  exact hcontract center radius hradius (by linarith) (by linarith)
    (naturalGrowthSourceMeasure sourceConstant sourceCoefficient measureDensity)
    (naturalGrowthSourceMeasure_absolutelyContinuous _ _ _) (fun point _ size hsize hsmall =>
      hsourceMorrey point size hsize hsmall) coefficient hcoefficient hcoefficientNorm hcoercive
    value positive negative positiveFlux negativeFlux positiveForcing negativeForcing hpositive hnegative
    hpositiveValue hnegativeValue hpositiveFlux hnegativeFlux hpositiveWeak' hnegativeWeak'
    hpositiveBound' hnegativeBound' lower upper hlower horder hupper hrange

end

end JSPPenrose
