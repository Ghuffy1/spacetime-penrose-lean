module

public import JSPPenrose.PairedCorrectedExponential
public import JSPPenrose.MorreyBoundedCorrector
public import JSPPenrose.BoundedForcingDilation

/-! Common Morrey correctors give an endpoint improvement at every admissible radius. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set EllipticPdes
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

theorem exists_paired_morrey_exponential_constants
    (commonRadius massCoefficient beta ellipticity coefficientBound forcingBound : ℝ)
    (hcommonRadius : 0 < commonRadius) (hmassCoefficient : 0 ≤ massCoefficient)
    (hbeta : 0 < beta) (hellipticity : 0 < ellipticity)
    (hcoefficientBound : 0 ≤ coefficientBound) (hforcingBound : 0 ≤ forcingBound) :
    ∃ correctorConstant > 0, ∃ sourceThreshold > 0, ∃ reduction > 0, reduction < 1 ∧
      ∀ (center : EuclideanSpace ℝ (Fin 3)) (radius rate bound lower upper level : ℝ),
        0 < radius → radius ≤ 1 → 2 * radius ≤ commonRadius →
        0 < rate → -bound ≤ lower → lower ≤ upper → upper ≤ bound → 0 < level →
        level ≤ rate * Real.exp (-rate * bound) * (upper - lower) / 2 →
        correctorConstant * radius ^ beta ≤ level * reduction / 2 →
        (Real.pi * 4 / 3) ^ (1 / 6 : ℝ) * forcingBound * radius ≤ sourceThreshold * level →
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
        (∀ᵐ point ∂volume.restrict (ball center radius), lower ≤ value point ∧ value point ≤ upper) →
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
        (∀ᵐ point ∂volume.restrict (ball center (radius / 4)),
          value point ≤ upper - (level * reduction / 2) / (rate * Real.exp (rate * bound))) ∨
        (∀ᵐ point ∂volume.restrict (ball center (radius / 4)),
          lower + (level * reduction / 2) / (rate * Real.exp (rate * bound)) ≤ value point) := by
  obtain ⟨correctorConstant, hcorrectorConstant, hcorrectors⟩ :=
    exists_common_bounded_morrey_corrector commonRadius massCoefficient beta ellipticity
      hcommonRadius hmassCoefficient hbeta hellipticity
  obtain ⟨sourceThreshold, hsourceThreshold, reduction, hreduction, hsmall, hpaired⟩ :=
    exists_paired_corrected_exponential_constants ellipticity coefficientBound
      hellipticity hcoefficientBound
  refine ⟨correctorConstant, hcorrectorConstant, sourceThreshold, hsourceThreshold,
    reduction, hreduction, hsmall, ?_⟩
  intro center radius rate bound lower upper level hradius hunit hsmallRadius hrate hlower horder
    hupper hlevel hlevelGap hcorrectorSmall hforcingSmall measure hfinite hmeasure hmorrey coefficient
    hmeasurable hcoefficientNorm hcoercive value positive negative positiveFlux negativeFlux
    positiveForcing negativeForcing hpositive hnegative hvalue hpositiveValue hnegativeValue
    hpositiveFlux hnegativeFlux hpositiveWeak hnegativeWeak hpositiveBound hnegativeBound
  obtain ⟨corrector, hcorrector, hcorrectorBound⟩ :=
    hcorrectors center radius hradius hunit hsmallRadius measure hmeasure hmorrey coefficient
      hmeasurable coefficientBound hcoefficientNorm hcoercive
  obtain ⟨hpositiveSix, hpositiveScale⟩ := bounded_forcing_scaled_six_norm center radius forcingBound
    hradius hforcingBound positiveForcing (Lp.memLp positiveForcing).aestronglyMeasurable hpositiveBound
  obtain ⟨hnegativeSix, hnegativeScale⟩ := bounded_forcing_scaled_six_norm center radius forcingBound
    hradius hforcingBound negativeForcing (Lp.memLp negativeForcing).aestronglyMeasurable hnegativeBound
  exact hpaired center radius rate bound lower upper level hradius hrate hlower horder hupper hlevel
    hlevelGap coefficient hmeasurable hcoefficientNorm hcoercive
    (measure.restrict (ball center radius)) (hmeasure.restrict _) value positive negative
    positiveFlux negativeFlux positiveForcing negativeForcing hpositive hnegative hvalue
    hpositiveValue hnegativeValue hpositiveFlux hnegativeFlux hpositiveWeak hnegativeWeak
    hpositiveSix hnegativeSix (hpositiveScale.trans hforcingSmall) (hnegativeScale.trans hforcingSmall)
    corrector hcorrector (hcorrectorBound.mono fun _ hpoint =>
      ⟨hpoint.1, hpoint.2.trans hcorrectorSmall⟩)

end

end JSPPenrose
