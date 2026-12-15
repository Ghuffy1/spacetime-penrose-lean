module

public import JSPPenrose.CorrectedWeakSubsolution
public import JSPPenrose.SupersolutionAmplitude

/-! A small actual Dirichlet correction transfers the supersolution phase estimate to the original graph. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set EllipticPdes
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

theorem exists_corrected_subsolution_phase_constants
    (ellipticity coefficientBound phaseMass : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hphaseMass : 0 < phaseMass) :
    ∃ sourceThreshold > 0, ∃ reduction > 0, reduction < 1 ∧
      ∀ (center : EuclideanSpace ℝ (Fin 3)) (radius level ceiling : ℝ),
        0 < radius → 0 < level →
        ∀ (coefficient : EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
          AEStronglyMeasurable coefficient (volume.restrict (ball center radius)) →
          (∀ᵐ point ∂volume.restrict (ball center radius), ‖coefficient point‖ ≤ coefficientBound) →
          (∀ᵐ point ∂volume.restrict (ball center radius), ∀ vector,
            ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector) →
        ∀ (measure : Measure (EuclideanSpace ℝ (Fin 3))),
          measure ≪ volume.restrict (ball center radius) →
        ∀ graph : H1amb (ball center radius), graph ∈ W12 (ball center radius) →
        ∀ flux forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (ball center radius)),
          (flux =ᵐ[volume.restrict (ball center radius)] fun point =>
            coefficient point (vectorOfClasses (fun index => graph index.succ) point) + forcing point) →
          (∀ test : EllipticPdes.testFunctions (ball center radius), (∀ point, 0 ≤ (test : EuclideanSpace ℝ (Fin 3) → ℝ) point) →
            (∫ point in ball center radius, inner ℝ (flux point)
              (gradient (test : EuclideanSpace ℝ (Fin 3) → ℝ) point)) ≤
                ∫ point, (test : EuclideanSpace ℝ (Fin 3) → ℝ) point ∂measure) →
          MemLp forcing 6 (volume.restrict (ball center radius)) →
          radius ^ (1 / 2 : ℝ) * (eLpNorm forcing 6 (volume.restrict (ball center radius))).toReal ≤
            sourceThreshold * level →
          (∀ᵐ point ∂volume.restrict (ball center radius), graph 0 point ≤ ceiling) →
        ∀ corrector : H1Graph.H01 volume (ball center radius),
          (∀ test : H1Graph.H01 volume (ball center radius),
            (∫ point in ball center radius,
              inner ℝ (coefficient point (H1Graph.gradL corrector.val point))
                (H1Graph.gradL test.val point)) = ∫ point, H1Graph.fnL test.val point ∂measure) →
          (∀ᵐ point ∂volume.restrict (ball center radius),
            0 ≤ H1Graph.fnL corrector.val point ∧
              H1Graph.fnL corrector.val point ≤ level * reduction / 2) →
          (¬ ∀ᵐ point ∂volume.restrict (ball center (radius / 4)),
            graph 0 point ≤ ceiling - level * reduction / 2) →
          (volume.restrict (ball center (radius / 2))).real
            {point | graph 0 point ≤ ceiling - level} < phaseMass * radius ^ (3 : ℕ) := by
  obtain ⟨sourceThreshold, hsourceThreshold, reduction, hreduction, hsmall, hphase⟩ :=
    DeGiorgi.exists_scale_uniform_small_phase ellipticity coefficientBound phaseMass
      hellipticity hcoefficientBound hphaseMass
  refine ⟨sourceThreshold, hsourceThreshold, reduction, hreduction, hsmall, ?_⟩
  intro center radius level ceiling hradius hlevel coefficient hmeasurable hbound hcoercive
    measure habsolutelyContinuous graph hgraph flux forcing hflux hsubsolution hforcing
    hforcingSmall hupper corrector hcorrector hcorrectorBound hnearMaximum
  letI : IsFiniteMeasure (volume.restrict (ball center (radius / 2))) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  obtain ⟨corrected, hcorrected, hcorrectedValue, hcorrectedNonnegative,
      correctedFlux, hcorrectedFlux, hcorrectedWeak⟩ :=
    corrected_subsolution_data center radius coefficient hmeasurable coefficientBound hbound
      measure habsolutelyContinuous graph hgraph flux forcing hflux hsubsolution corrector
      hcorrector ceiling hupper (hcorrectorBound.mono fun _ hpoint => hpoint.1)
  have hnegativeFlux : correctedFlux =ᵐ[volume.restrict (ball center radius)] fun point =>
      coefficient point (vectorOfClasses (fun index => corrected index.succ) point) +
        (-forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (ball center radius))) point := by
    filter_upwards [hcorrectedFlux, Lp.coeFn_neg forcing] with point hfluxPoint hnegative
    rw [hfluxPoint, hnegative, Pi.neg_apply, sub_eq_add_neg]
  have hnegativeSix : MemLp (-forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2
      (volume.restrict (ball center radius))) 6 (volume.restrict (ball center radius)) :=
    hforcing.neg.ae_eq (Lp.coeFn_neg forcing).symm
  have hnegativeNorm : (eLpNorm (-forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2
      (volume.restrict (ball center radius))) 6 (volume.restrict (ball center radius))).toReal =
      (eLpNorm forcing 6 (volume.restrict (ball center radius))).toReal := by
    rw [eLpNorm_congr_ae (Lp.coeFn_neg forcing), eLpNorm_neg]
  have hnegativeSmall : radius ^ (1 / 2 : ℝ) *
      (eLpNorm (-forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (ball center radius)))
        6 (volume.restrict (ball center radius))).toReal ≤ sourceThreshold * level := by
    rw [hnegativeNorm]
    exact hforcingSmall
  have hfailure : ¬ ∀ᵐ point ∂volume.restrict (ball center (radius / 4)),
      level * reduction ≤ corrected 0 point := by
    intro hlower
    apply hnearMaximum
    filter_upwards [hlower,
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith : radius / 4 ≤ radius))
        hcorrectedValue,
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith : radius / 4 ≤ radius))
        hcorrectorBound] with point hlowerPoint hvaluePoint hboundPoint
    rw [hvaluePoint] at hlowerPoint
    linarith [hboundPoint.2]
  have hsmallPhase := hphase center radius level hradius hlevel corrected hcorrected coefficient
    correctedFlux (-forcing) hcoercive hbound hnegativeFlux hcorrectedWeak hnegativeSix
    hnegativeSmall hcorrectedNonnegative hfailure
  have hphaseInclusion : {point | graph 0 point ≤ ceiling - level}
      ≤ᵐ[volume.restrict (ball center (radius / 2))] {point | level ≤ corrected 0 point} := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (by linarith : radius / 2 ≤ radius)) hcorrectedValue,
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith : radius / 2 ≤ radius))
        hcorrectorBound] with point hvaluePoint hboundPoint
    intro hpoint
    change graph 0 point ≤ ceiling - level at hpoint
    change level ≤ corrected 0 point
    rw [hvaluePoint]
    linarith [hboundPoint.1]
  exact (ENNReal.toReal_mono
    (measure_ne_top (volume.restrict (ball center (radius / 2)))
      {point | level ≤ corrected 0 point})
    (measure_mono_ae hphaseInclusion)).trans_lt hsmallPhase

end

end JSPPenrose
