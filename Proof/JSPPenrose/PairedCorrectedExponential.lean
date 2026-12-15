module

public import JSPPenrose.CorrectedSubsolutionPhase
public import JSPPenrose.PairedExponentialPhase
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Two actual scalar-source subsolutions force an improved endpoint for the original bounded scalar. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set EllipticPdes
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

theorem exists_paired_corrected_exponential_constants
    (ellipticity coefficientBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound) :
    ∃ sourceThreshold > 0, ∃ reduction > 0, reduction < 1 ∧
      ∀ (center : EuclideanSpace ℝ (Fin 3)) (radius rate bound lower upper level : ℝ),
        0 < radius → 0 < rate → -bound ≤ lower → lower ≤ upper → upper ≤ bound → 0 < level →
        level ≤ rate * Real.exp (-rate * bound) * (upper - lower) / 2 →
      ∀ (coefficient : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
        AEStronglyMeasurable coefficient (volume.restrict (ball center radius)) →
        (∀ᵐ point ∂volume.restrict (ball center radius), ‖coefficient point‖ ≤ coefficientBound) →
        (∀ᵐ point ∂volume.restrict (ball center radius), ∀ vector,
          ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector) →
      ∀ (measure : Measure (EuclideanSpace ℝ (Fin 3))),
        measure ≪ volume.restrict (ball center radius) →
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
            (gradient (test : EuclideanSpace ℝ (Fin 3) → ℝ) point)) ≤ ∫ point, (test : EuclideanSpace ℝ (Fin 3) → ℝ) point ∂measure) →
        (∀ test : testFunctions (ball center radius), (∀ point, 0 ≤ (test : EuclideanSpace ℝ (Fin 3) → ℝ) point) →
          (∫ point in ball center radius, inner ℝ (negativeFlux point)
            (gradient (test : EuclideanSpace ℝ (Fin 3) → ℝ) point)) ≤ ∫ point, (test : EuclideanSpace ℝ (Fin 3) → ℝ) point ∂measure) →
        MemLp positiveForcing 6 (volume.restrict (ball center radius)) →
        MemLp negativeForcing 6 (volume.restrict (ball center radius)) →
        radius ^ (1 / 2 : ℝ) * (eLpNorm positiveForcing 6 (volume.restrict (ball center radius))).toReal ≤
          sourceThreshold * level →
        radius ^ (1 / 2 : ℝ) * (eLpNorm negativeForcing 6 (volume.restrict (ball center radius))).toReal ≤
          sourceThreshold * level →
      ∀ corrector : H1Graph.H01 volume (ball center radius),
        (∀ test : H1Graph.H01 volume (ball center radius),
          (∫ point in ball center radius,
            inner ℝ (coefficient point (H1Graph.gradL corrector.val point)) (H1Graph.gradL test.val point)) =
              ∫ point, H1Graph.fnL test.val point ∂measure) →
        (∀ᵐ point ∂volume.restrict (ball center radius),
          0 ≤ H1Graph.fnL corrector.val point ∧ H1Graph.fnL corrector.val point ≤ level * reduction / 2) →
        (∀ᵐ point ∂volume.restrict (ball center (radius / 4)),
          value point ≤ upper - (level * reduction / 2) / (rate * Real.exp (rate * bound))) ∨
        (∀ᵐ point ∂volume.restrict (ball center (radius / 4)),
          lower + (level * reduction / 2) / (rate * Real.exp (rate * bound)) ≤ value point) := by
  let phaseMass := (Real.pi * 4 / 3) / 16
  have hphaseMass : 0 < phaseMass := by dsimp only [phaseMass]; positivity
  obtain ⟨sourceThreshold, hsourceThreshold, reduction, hreduction, hsmall, hphase⟩ :=
    exists_corrected_subsolution_phase_constants ellipticity coefficientBound phaseMass
      hellipticity hcoefficientBound hphaseMass
  refine ⟨sourceThreshold, hsourceThreshold, reduction, hreduction, hsmall, ?_⟩
  intro center radius rate bound lower upper level hradius hrate hlower horder hupper hlevel
    hlevelGap coefficient hmeasurable hcoefficientNorm hcoercive measure habsolutelyContinuous
    value positive negative positiveFlux negativeFlux positiveForcing negativeForcing
    hpositive hnegative hvalue hpositiveValue hnegativeValue hpositiveFlux hnegativeFlux
    hpositiveWeak hnegativeWeak hpositiveSix hnegativeSix hpositiveSmall hnegativeSmall
    corrector hcorrector hcorrectorBound
  letI : IsFiniteMeasure (volume.restrict (ball center (radius / 2))) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hpositiveUpper : ∀ᵐ point ∂volume.restrict (ball center radius),
      positive 0 point ≤ Real.exp (rate * upper) := by
    filter_upwards [hpositiveValue, hvalue] with point hformula hpoint
    rw [hformula]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpoint.2 hrate.le)
  have hnegativeUpper : ∀ᵐ point ∂volume.restrict (ball center radius),
      negative 0 point ≤ Real.exp (-rate * lower) := by
    filter_upwards [hnegativeValue, hvalue] with point hformula hpoint
    rw [hformula]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hpoint.1 (neg_nonpos.mpr hrate.le))
  have hpositivePhase := hphase center radius level (Real.exp (rate * upper)) hradius hlevel
    coefficient hmeasurable hcoefficientNorm hcoercive measure habsolutelyContinuous
    positive hpositive positiveFlux positiveForcing hpositiveFlux hpositiveWeak hpositiveSix
    hpositiveSmall hpositiveUpper corrector hcorrector hcorrectorBound
  have hnegativePhase := hphase center radius level (Real.exp (-rate * lower)) hradius hlevel
    coefficient hmeasurable hcoefficientNorm hcoercive measure habsolutelyContinuous
    negative hnegative negativeFlux negativeForcing hnegativeFlux hnegativeWeak hnegativeSix
    hnegativeSmall hnegativeUpper corrector hcorrector hcorrectorBound
  have htotal : 2 * (phaseMass * radius ^ (3 : ℕ)) ≤
      (volume.restrict (ball center (radius / 2))).real univ := by
    simp only [measureReal_def, Measure.restrict_apply_univ, EuclideanSpace.volume_ball_fin_three,
      ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ radius / 2),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    dsimp only [phaseMass]
    exact le_of_eq (by ring)
  have hpositivePhaseValue := ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (by linarith : radius / 2 ≤ radius)) hpositiveValue
  have hnegativePhaseValue := ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (by linarith : radius / 2 ≤ radius)) hnegativeValue
  have himproved := paired_exponential_phase_improvement
    (volume.restrict (ball center (radius / 2))) (volume.restrict (ball center (radius / 4)))
    value (positive 0) (negative 0) rate bound lower upper level (level * reduction / 2)
    (phaseMass * radius ^ (3 : ℕ)) hrate hlower horder hupper hlevelGap
    hpositivePhaseValue hnegativePhaseValue htotal hpositivePhase hnegativePhase
  exact signed_exponential_improvement_value (volume.restrict (ball center (radius / 4)))
    value (positive 0) (negative 0) rate bound lower upper (level * reduction / 2)
    hrate hlower hupper
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith : radius / 4 ≤ radius)) hvalue)
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith : radius / 4 ≤ radius)) hpositiveValue)
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith : radius / 4 ≤ radius)) hnegativeValue)
    himproved

end

end JSPPenrose
