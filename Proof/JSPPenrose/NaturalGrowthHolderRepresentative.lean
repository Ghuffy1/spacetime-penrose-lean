module

public import JSPPenrose.NaturalGrowthOscillationIteration
public import JSPPenrose.EssentialOscillationRepresentative
public import JSPPenrose.UniformGeometricModulus

/-! A common Holder representative follows from the original natural-growth equation. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set EllipticPdes
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

theorem exists_uniform_natural_growth_holder_representative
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
      ∃ representative : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContinuousOn representative (ball center (radius / 2)) ∧
        (representative =ᵐ[volume.restrict (ball center (radius / 2))] value) ∧
        (∀ point ∈ ball center (radius / 2), |representative point| ≤ bound) ∧
        ∀ x ∈ ball center (radius / 2), ∀ y ∈ ball center (radius / 2),
          |representative y - representative x| ≤ constant * dist y x ^ exponent := by
  obtain ⟨rate, hrate, hrateSmall, boundConstant, hboundConstant, hiteration⟩ :=
    exists_geometric_natural_growth_oscillation commonRadius massCoefficient beta ellipticity
      coefficientBound driftBound sourceBound bound hcommonRadius hcommonUnit hmassCoefficient
      hbeta hbetaUpper hellipticity hcoefficientBound hdriftBound hsourceBound hbound
  let innerRadius := radius / 2
  have hinnerRadius : 0 < innerRadius := half_pos hradius
  let uniformBound := boundConstant * (bound - (-bound) + innerRadius ^ beta + innerRadius)
  have huniformBound : 0 ≤ uniformBound := by
    apply mul_nonneg hboundConstant.le
    exact add_nonneg (add_nonneg (sub_nonneg.mpr (neg_le_self hbound))
      (Real.rpow_nonneg hinnerRadius.le _)) hinnerRadius.le
  obtain ⟨exponent, hexponent, constant, hconstant, hholder⟩ :=
    DeGiorgi.exists_uniform_holder_bound_of_geometric_modulus innerRadius (1 / 4) rate
      uniformBound (bound - (-bound)) hinnerRadius (by norm_num) (by norm_num)
      hrate hrateSmall huniformBound (sub_nonneg.mpr (neg_le_self hbound))
  refine ⟨exponent, hexponent, constant, hconstant, ?_⟩
  intro center coefficient hcoefficient hcoefficientNorm hcoercive drift value derivative source
    measureDensity hweak hvalue hderivative hsource hmeasure hmeasureMeasurable hmeasureNonnegative
    hequation hbounded hsourceGrowth hdrift hmorrey
  have hintervals (point : EuclideanSpace ℝ (Fin 3)) (hpoint : point ∈ ball center innerRadius) :
      ∃ low high : ℕ → ℝ, Monotone low ∧ Antitone high ∧ (∀ index, low index ≤ high index) ∧
        (∀ index, ∀ᵐ other ∂volume.restrict (ball point (DeGiorgi.quarterRadius innerRadius index)),
          low index ≤ value other ∧ value other ≤ high index) ∧
        ∀ index, high index - low index ≤ uniformBound * rate ^ index := by
    have hsubset : ball point innerRadius ⊆ ball center radius := by
      apply ball_subset_ball'
      change radius / 2 + dist point center ≤ radius
      have hdist : dist point center < radius / 2 := hpoint
      linarith
    have hmeasureLe : volume.restrict (ball point innerRadius) ≤ volume.restrict (ball center radius) :=
      Measure.restrict_mono hsubset le_rfl
    have hdriftLp := (Lp.memLp drift).mono_measure hmeasureLe
    let localDrift := hdriftLp.toLp drift
    have hlocalEquation := weak_flux_equation_restrict hsubset
      (fun other => coefficient other (derivative other) + drift other) (fun other => -source other)
      hequation
    have hlocalEquation' (test : testFunctions (ball point innerRadius)) :
        (∫ other in ball point innerRadius, inner ℝ (coefficient other (derivative other) + localDrift other)
          (gradient (test : EuclideanSpace ℝ (Fin 3) → ℝ) other)) =
            ∫ other in ball point innerRadius, -source other * (test : EuclideanSpace ℝ (Fin 3) → ℝ) other := by
      apply (integral_congr_ae ?_).trans (hlocalEquation test)
      filter_upwards [hdriftLp.coeFn_toLp] with other hequal
      rw [hequal]
    have hlocalBounded : ∀ᵐ other ∂volume.restrict (ball point innerRadius), |value other| ≤ bound :=
      ae_restrict_of_ae_restrict_of_subset hsubset hbounded
    have hlocalRange : ∀ᵐ other ∂volume.restrict (ball point innerRadius),
        -bound ≤ value other ∧ value other ≤ bound :=
      hlocalBounded.mono (fun _ h => abs_le.mp h)
    have hlocalDrift : ∀ᵐ other ∂volume.restrict (ball point innerRadius), ‖localDrift other‖ ≤ driftBound := by
      filter_upwards [hdriftLp.coeFn_toLp, ae_restrict_of_ae_restrict_of_subset hsubset hdrift]
        with other hequal hboundAt
      rwa [hequal]
    obtain ⟨low, high, _hlowZero, _hhighZero, hlowMono, hhighAnti, horder, hrange, hwidth⟩ :=
      hiteration point innerRadius hinnerRadius (by dsimp only [innerRadius]; linarith)
        coefficient (hcoefficient.mono_measure hmeasureLe)
        (ae_restrict_of_ae_restrict_of_subset hsubset hcoefficientNorm)
        (ae_restrict_of_ae_restrict_of_subset hsubset hcoercive) localDrift value derivative source measureDensity
        (hweak.mono hsubset) hvalue (hderivative.mono_measure hmeasureLe)
        (hsource.mono_measure hmeasureLe) (hmeasure.mono_measure hmeasureLe) hmeasureMeasurable
        (ae_restrict_of_ae_restrict_of_subset hsubset hmeasureNonnegative) hlocalEquation' hlocalBounded
        (ae_restrict_of_ae_restrict_of_subset hsubset hsourceGrowth) hlocalDrift hmorrey
        (-bound) bound le_rfl (neg_le_self hbound) le_rfl hlocalRange
    exact ⟨low, high, hlowMono, hhighAnti, horder, hrange, hwidth⟩
  have hradiiLimit : Tendsto (DeGiorgi.quarterRadius innerRadius) atTop (𝓝 0) := by
    change Tendsto (fun i : ℕ => innerRadius * (1 / 4 : ℝ) ^ i) atTop (𝓝 0)
    simpa only [DeGiorgi.quarterRadius, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul innerRadius
  obtain ⟨representative, hcontinuous, hequal, hmodulus⟩ :=
    DeGiorgi.continuous_representative_of_shrinking_intervals volume (ball center innerRadius)
      isOpen_ball value (DeGiorgi.quarterRadius innerRadius) (DeGiorgi.quarterRadius_pos hinnerRadius)
      hradiiLimit uniformBound rate huniformBound hrate.le hrateSmall hintervals
  have hrepRange : ∀ point ∈ ball center innerRadius,
      -bound ≤ representative point ∧ representative point ≤ bound := by
    have hclamp : (fun point => max (-bound) (min bound (representative point)))
        =ᵐ[volume.restrict (ball center innerRadius)] representative := by
      filter_upwards [hequal, ae_restrict_of_ae_restrict_of_subset
        (ball_subset_ball (show innerRadius ≤ radius by dsimp only [innerRadius]; linarith)) hbounded]
        with point hequal hboundAt
      rw [hequal, min_eq_right (abs_le.mp hboundAt).2, max_eq_right (abs_le.mp hboundAt).1]
    have heqOn := Measure.eqOn_open_of_ae_eq hclamp isOpen_ball
      (continuousOn_const.sup (continuousOn_const.inf hcontinuous)) hcontinuous
    intro point hpoint
    have hlower : -bound ≤ max (-bound) (min bound (representative point)) := le_max_left _ _
    have hupper : max (-bound) (min bound (representative point)) ≤ bound :=
      max_le (neg_le_self hbound) (min_le_left _ _)
    have heqPoint : max (-bound) (min bound (representative point)) = representative point := heqOn hpoint
    rw [heqPoint] at hlower hupper
    exact ⟨hlower, hupper⟩
  refine ⟨representative, hcontinuous, hequal, (fun point hpoint => abs_le.mpr (hrepRange point hpoint)), ?_⟩
  apply hholder (ball center innerRadius) representative
  · intro x hx y hy
    exact abs_le.mpr ⟨by linarith [(hrepRange x hx).2, (hrepRange y hy).1],
      by linarith [(hrepRange x hx).1, (hrepRange y hy).2]⟩
  · intro x hx y hy index hdist
    exact hmodulus x hx index y hy hdist

end

end JSPPenrose
