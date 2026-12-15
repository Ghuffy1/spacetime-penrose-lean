module

public import JSPPenrose.NaturalGrowthHolderRepresentative
public import JSPPenrose.LocalizedHessianMass

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace JSPPenrose
noncomputable section
open Filter MeasureTheory Metric Set EllipticPdes
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

/-- On a coordinate ball a bounded continuous weak solution has a common Hölder
estimate from the Hessian forcing mass at interior centers. All bounds in the
conclusion are for the original field and independent of its gradient norm. -/
theorem exists_uniform_holder_from_local_hessian_mass
    (commonRadius massCoefficient beta ellipticity coefficientBound driftBound sourceBound bound radius : ℝ)
    (hcommonRadius : 0 < commonRadius) (hcommonUnit : commonRadius ≤ 1)
    (hmassCoefficient : 0 ≤ massCoefficient) (hbeta : 0 < beta) (hbetaUpper : beta ≤ 2)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hdriftBound : 0 ≤ driftBound) (hsourceBound : 0 ≤ sourceBound) (hbound : 0 ≤ bound)
    (hradius : 0 < radius) (hradiusSmall : 4 * radius ≤ commonRadius) :
    ∃ exponent > (0 : ℝ), ∃ constant ≥ (0 : ℝ),
      ∀ (center : EuclideanSpace ℝ (Fin 3))
        (coefficient : EuclideanSpace ℝ (Fin 3) →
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
        ContinuousOn value (ball center radius) → MemLp derivative 2 (volume.restrict (ball center radius)) →
        Integrable source (volume.restrict (ball center radius)) →
        Integrable measureDensity (volume.restrict (ball center radius)) → Measurable ((ball center radius).indicator measureDensity) →
        (∀ᵐ point ∂volume.restrict (ball center radius), 0 ≤ measureDensity point) →
        (∀ test : testFunctions (ball center radius),
          (∫ point in ball center radius, inner ℝ (coefficient point (derivative point) + drift point)
            (gradient (test : EuclideanSpace ℝ (Fin 3) → ℝ) point)) =
              ∫ point in ball center radius, -source point * (test : EuclideanSpace ℝ (Fin 3) → ℝ) point) →
        (∀ᵐ point ∂volume.restrict (ball center radius), |value point| ≤ bound) →
        (∀ᵐ point ∂volume.restrict (ball center radius),
          |source point| ≤ sourceBound * (1 + ‖derivative point‖ ^ 2) + measureDensity point) →
        (∀ᵐ point ∂volume.restrict (ball center radius), ‖drift point‖ ≤ driftBound) →
        (∀ point ∈ ball center radius, ∀ size, 0 < size → size ≤ 2 * commonRadius →
          (∫⁻ other in closedBall point size, ENNReal.ofReal (measureDensity other)) ≤
            ENNReal.ofReal (massCoefficient * size ^ (1 + beta))) →
      ∀ x ∈ ball center (radius / 2), ∀ y ∈ ball center (radius / 2),
        |value y - value x| ≤ constant * dist y x ^ exponent := by
  obtain ⟨exponent, he, C, hC, hholder⟩ := exists_uniform_natural_growth_holder_representative
    commonRadius (massCoefficient * (2 : ℝ) ^ (1 + beta)) beta ellipticity coefficientBound
    driftBound sourceBound bound radius hcommonRadius hcommonUnit (by positivity) hbeta hbetaUpper
    hellipticity hcoefficientBound hdriftBound hsourceBound hbound hradius hradiusSmall
  refine ⟨exponent, he, C, hC, ?_⟩
  intro center coefficient hcoeff hcoeffNorm hcoercive drift value derivative source density
    hweak hcont hgrad hsource hdensity hmeas hpos heq hbounded hgrowth hdrift hmass
  classical
  let region := ball center radius
  let cutoff := region.indicator density
  let z₀ := region.indicator value
  have hz₀ : z₀ =ᵐ[volume.restrict region] value := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact indicator_of_mem hx value
  have hval : Measurable z₀ := hcont.measurable_piecewise continuousOn_const measurableSet_ball
  have hbounded' : ∀ᵐ x ∂volume.restrict region, |z₀ x| ≤ bound := by
    filter_upwards [hz₀,hbounded] with x hx hB
    rwa [hx]
  have hagr : cutoff =ᵐ[volume.restrict region] density := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact indicator_of_mem hx density
  have hcutPos : ∀ᵐ x ∂volume.restrict region, 0 ≤ cutoff x := by
    filter_upwards [hagr, hpos] with x heq hp
    rwa [heq]
  have hcutGrowth : ∀ᵐ x ∂volume.restrict region,
      |source x| ≤ sourceBound * (1 + ‖derivative x‖ ^ 2) + cutoff x := by
    filter_upwards [hagr, hgrowth] with x heq hg
    rwa [heq]
  obtain ⟨rep, hrep, hagrees, _, hmodulus⟩ := hholder center coefficient hcoeff hcoeffNorm
    hcoercive drift z₀ derivative source cutoff (hweak.congr_ae hz₀.symm EventuallyEq.rfl) hval
    hgrad hsource (hdensity.congr hagr.symm) hmeas hcutPos heq hbounded' hcutGrowth hdrift
    (morrey_of_zero_extension region measurableSet_ball density commonRadius massCoefficient beta hmassCoefficient hmass)
  have hsame := Measure.eqOn_open_of_ae_eq (hagrees.trans (ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (show radius / 2 ≤ radius by linarith)) hz₀)) isOpen_ball hrep
    (hcont.mono (ball_subset_ball (show radius / 2 ≤ radius by linarith)))
  intro x hx y hy
  simpa only [← hsame hy, ← hsame hx] using hmodulus x hx y hy

end
end JSPPenrose
