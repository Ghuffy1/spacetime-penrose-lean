module

public import JSPPenrose.PairedMorreyExponential
public import JSPPenrose.ExponentialOscillationParameters
public import JSPPenrose.IntervalOscillationContraction

/-! Actual paired exponential subsolutions give a uniform interval contraction with Morrey error. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set EllipticPdes
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

theorem exists_paired_morrey_interval_contraction
    (commonRadius massCoefficient beta ellipticity coefficientBound forcingBound rate bound : ℝ)
    (hcommonRadius : 0 < commonRadius) (hmassCoefficient : 0 ≤ massCoefficient)
    (hbeta : 0 < beta) (hellipticity : 0 < ellipticity)
    (hcoefficientBound : 0 ≤ coefficientBound) (hforcingBound : 0 ≤ forcingBound)
    (hrate : 0 < rate) (hbound : 0 ≤ bound) :
    ∃ contraction > 0, contraction < 1 ∧ ∃ errorConstant > 0,
      ∀ (center : EuclideanSpace ℝ (Fin 3)) (radius : ℝ),
        0 < radius → radius ≤ 1 → 2 * radius ≤ commonRadius →
      ∀ (measure : Measure (EuclideanSpace ℝ (Fin 3))) [SFinite measure],
        measure ≪ volume →
        (∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
          measure (closedBall point size) ≤ ENNReal.ofReal (massCoefficient * size ^ (1 + beta))) →
      ∀ (coefficient : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
        AEStronglyMeasurable coefficient (volume.restrict (ball center radius)) →
        (∀ᵐ point ∂volume.restrict (ball center radius), ‖coefficient point‖ ≤ coefficientBound) →
        (∀ᵐ point ∂volume.restrict (ball center radius), ∀ vector,
          ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector) →
      ∀ (value : EuclideanSpace ℝ (Fin 3) → ℝ)
        (positive negative : H1amb (ball center radius))
        (positiveFlux negativeFlux positiveForcing negativeForcing :
          Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (ball center radius))),
        positive ∈ W12 (ball center radius) → negative ∈ W12 (ball center radius) →
        ((positive 0 : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (ball center radius)]
          fun point => Real.exp (rate * value point)) →
        ((negative 0 : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (ball center radius)]
          fun point => Real.exp (-rate * value point)) →
        (positiveFlux =ᵐ[volume.restrict (ball center radius)] fun point =>
          coefficient point (vectorOfClasses (fun index => positive index.succ) point) + positiveForcing point) →
        (negativeFlux =ᵐ[volume.restrict (ball center radius)] fun point =>
          coefficient point (vectorOfClasses (fun index => negative index.succ) point) + negativeForcing point) →
        (∀ test : testFunctions (ball center radius), (∀ point, 0 ≤ (test : EuclideanSpace ℝ (Fin 3) → ℝ) point) →
          (∫ point in ball center radius, inner ℝ (positiveFlux point)
            (gradient (test : EuclideanSpace ℝ (Fin 3) → ℝ) point)) ≤
              ∫ point in ball center radius, (test : EuclideanSpace ℝ (Fin 3) → ℝ) point ∂measure) →
        (∀ test : testFunctions (ball center radius), (∀ point, 0 ≤ (test : EuclideanSpace ℝ (Fin 3) → ℝ) point) →
          (∫ point in ball center radius, inner ℝ (negativeFlux point)
            (gradient (test : EuclideanSpace ℝ (Fin 3) → ℝ) point)) ≤
              ∫ point in ball center radius, (test : EuclideanSpace ℝ (Fin 3) → ℝ) point ∂measure) →
        (∀ᵐ point ∂volume.restrict (ball center radius), ‖positiveForcing point‖ ≤ forcingBound) →
        (∀ᵐ point ∂volume.restrict (ball center radius), ‖negativeForcing point‖ ≤ forcingBound) →
      ∀ lower upper : ℝ, -bound ≤ lower → lower ≤ upper → upper ≤ bound →
        (∀ᵐ point ∂volume.restrict (ball center radius), lower ≤ value point ∧ value point ≤ upper) →
        ∃ newLower newUpper, lower ≤ newLower ∧ newUpper ≤ upper ∧ newLower ≤ newUpper ∧
          (∀ᵐ point ∂volume.restrict (ball center (radius / 4)),
            newLower ≤ value point ∧ value point ≤ newUpper) ∧
          newUpper - newLower ≤ contraction * (upper - lower) + errorConstant * (radius ^ beta + radius) := by
  obtain ⟨correctorConstant, hcorrectorConstant, sourceThreshold, hsourceThreshold,
      reduction, hreduction, hsmall, hpaired⟩ :=
    exists_paired_morrey_exponential_constants commonRadius massCoefficient beta ellipticity
      coefficientBound forcingBound hcommonRadius hmassCoefficient hbeta hellipticity
      hcoefficientBound hforcingBound
  let lowerSlope := rate * Real.exp (-rate * bound) / 2
  let upperSlope := rate * Real.exp (rate * bound)
  let gain := lowerSlope * reduction / (2 * upperSlope)
  have hlowerSlope : 0 < lowerSlope := by dsimp only [lowerSlope]; positivity
  have hgain : 0 < gain ∧ gain < 1 :=
    exponential_oscillation_gain rate bound reduction hrate hbound hreduction hsmall
  let forcingConstant := (Real.pi * 4 / 3) ^ (1 / 6 : ℝ) * forcingBound
  have hforcingConstant : 0 ≤ forcingConstant :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) hforcingBound
  obtain ⟨errorConstant, herrorConstant, hbudgets⟩ := exists_oscillation_budget_constant
    correctorConstant forcingConstant lowerSlope reduction sourceThreshold hcorrectorConstant.le
      hforcingConstant hlowerSlope hreduction hsourceThreshold
  refine ⟨1 - gain, by linarith [hgain.2], by linarith [hgain.1],
    errorConstant, herrorConstant, ?_⟩
  intro center radius hradius hunit hsmallRadius measure hfinite hmeasure hmorrey coefficient
    hmeasurable hcoefficientNorm hcoercive value positive negative positiveFlux negativeFlux
    positiveForcing negativeForcing hpositive hnegative hpositiveValue hnegativeValue
    hpositiveFlux hnegativeFlux hpositiveWeak hnegativeWeak hpositiveBound hnegativeBound
    lower upper hlower horder hupper hvalue
  have hinnerRange := ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (by linarith : radius / 4 ≤ radius)) hvalue
  apply interval_contraction_of_large_width_improvement
    (volume.restrict (ball center (radius / 4))) value lower upper gain errorConstant
    (radius ^ beta + radius) horder hgain.1 hgain.2 herrorConstant
    (add_nonneg (Real.rpow_nonneg hradius.le _) hradius.le) hinnerRange
  intro hwidth hlarge
  let level := lowerSlope * (upper - lower)
  have hlevel : 0 < level := mul_pos hlowerSlope hwidth
  have hlevelGap : level ≤ rate * Real.exp (-rate * bound) * (upper - lower) / 2 := by
    exact le_of_eq (by dsimp only [level, lowerSlope]; ring)
  obtain ⟨hcorrectorBudget, hforcingBudget⟩ :=
    hbudgets (radius ^ beta) radius (upper - lower) (Real.rpow_nonneg hradius.le _) hradius.le hlarge
  have himproved := hpaired center radius rate bound lower upper level hradius hunit hsmallRadius
    hrate hlower horder hupper hlevel hlevelGap hcorrectorBudget hforcingBudget
    measure hmeasure hmorrey coefficient hmeasurable hcoefficientNorm hcoercive value positive negative
    positiveFlux negativeFlux positiveForcing negativeForcing hpositive hnegative hvalue
    hpositiveValue hnegativeValue hpositiveFlux hnegativeFlux hpositiveWeak hnegativeWeak
    hpositiveBound hnegativeBound
  have hdecrement : (level * reduction / 2) / (rate * Real.exp (rate * bound)) =
      gain * (upper - lower) := by
    dsimp only [level, gain, upperSlope]
    ring
  simpa only [hdecrement] using himproved

end

end JSPPenrose
