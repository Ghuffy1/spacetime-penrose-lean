module

public import JSPPenrose.EllipticWeakLimitHolder
public import JSPPenrose.InteriorDifferenceWeakLimit
public import JSPPenrose.TranslatedForcingBound
public import JSPPenrose.TranslatedUniformValueBound

/-!
The original weak gradient acquires a Holder representative from its
actual translated equations. Uniform quotient bounds and L6 forcing
bounds pass through weak L2 convergence without differentiating a
measurable coefficient field.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem gradient_holder_of_bounded_interior_differences
    {domain controlled : Set (EuclideanSpace ℝ (Fin 3))}
    (hdomain : IsOpen domain)
    (center : EuclideanSpace ℝ (Fin 3)) (radius : ℝ) (hradius : 0 < radius)
    (hsubset : ball center radius ⊆ domain) (hcontrolled : ball center radius ⊆ controlled)
    (graph : H1amb domain) (hgraph : graph ∈ W12 domain)
    {cutoff : EuclideanSpace ℝ (Fin 3) → ℝ} (hcutoff : IsTestFn domain cutoff)
    (hone : ∀ᶠ point in 𝓝ˢ controlled, cutoff point = 1)
    (flux : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hflux : Measurable (Function.uncurry flux))
    (originalFlux : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict domain))
    (horiginalFlux : originalFlux =ᵐ[volume.restrict domain] fun point =>
      flux point (vectorOfClasses (fun index => graph index.succ) point))
    (source : EuclideanSpace ℝ (Fin 3) → ℝ) (hsource : Measurable source)
    (sourceBound : ℝ) (hsourceBound : 0 ≤ sourceBound)
    (hsourcePointwise : ∀ point, |source point| ≤ sourceBound)
    (hweak : ∀ test : EuclideanSpace ℝ (Fin 3) → ℝ, IsTestFn domain test →
      (∫ point in domain, inner ℝ (originalFlux point) (gradient test point)) =
        ∫ point in domain, source point * test point)
    (ellipticity coefficientBound spatialBound : ℝ) (hellipticity : 0 < ellipticity)
    (hcoefficientBound : 0 ≤ coefficientBound) (hellipticityBound : ellipticity ≤ coefficientBound)
    (hspatialBound : 0 ≤ spatialBound)
    (direction : Fin 3) (margin : ℝ) (hmargin : 0 < margin)
    (hshiftInside : ∀ step, |step| < margin →
      ∀ point ∈ ball center radius, point + hshift direction step ∈ domain)
    (hshiftControlled : ∀ step, |step| < margin →
      ∀ point ∈ ball center radius, point + hshift direction step ∈ controlled)
    (hmonotone : ∀ step, |step| < margin → ∀ point ∈ ball center radius, ∀ first second,
      ellipticity * ‖first - second‖ ^ 2 ≤ inner ℝ
        (flux (point + hshift direction step) first - flux (point + hshift direction step) second)
        (first - second))
    (hlipschitz : ∀ step, |step| < margin → ∀ point ∈ ball center radius, ∀ first second,
      ‖flux (point + hshift direction step) first - flux (point + hshift direction step) second‖ ≤
        coefficientBound * ‖first - second‖)
    (hspatial : ∀ step, |step| < margin → ∀ point ∈ ball center radius,
      ‖flux (point + hshift direction step) (vectorOfClasses (fun index => graph index.succ) point) -
        flux point (vectorOfClasses (fun index => graph index.succ) point)‖ ≤
          spatialBound * |step| * ‖vectorOfClasses (fun index => graph index.succ) point‖)
    (hgradientSix : MemLp (vectorOfClasses (fun index => graph index.succ)) 6
      (volume.restrict (ball center radius)))
    (valueBound : ℝ) (hvalueBound : 0 ≤ valueBound)
    (hquotient : ∀ step, step ≠ 0 → |step| < margin →
      ∀ᵐ point ∂volume.restrict (ball center radius),
        |interiorDifferenceGraph hdomain.measurableSet (show MeasurableSet (ball center radius) from isOpen_ball.measurableSet)
          direction step graph 0 point| ≤ valueBound) :
    ∃ representative : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContinuousOn representative (ball center (radius / 2)) ∧
      (representative =ᵐ[volume.restrict (ball center (radius / 2))] graph direction.succ) ∧
      ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
        ∀ x ∈ ball center (radius / 2), ∀ y ∈ ball center (radius / 2),
          |representative y - representative x| ≤ constant * dist y x ^ exponent := by
  classical
  let region := ball center radius
  obtain ⟨steps, _, hsteps, hstepsLimit⟩ := exists_seq_strictAnti_tendsto' hmargin
  have hsmall (number : ℕ) : |steps number| < margin := by
    rw [abs_of_pos (hsteps number).1]
    exact (hsteps number).2
  let graphs : ℕ → H1amb region := fun number =>
    interiorDifferenceGraph hdomain.measurableSet (show MeasurableSet (ball center radius) from isOpen_ball.measurableSet) direction (steps number) graph
  let coefficients := fun number => translatedSecantMatrix ellipticity flux
    (vectorOfClasses (fun index => graph index.succ)) (hshift direction (steps number))
  have hmodel (number : ℕ) := translated_elliptic_weak_model hdomain isOpen_ball hsubset graph hgraph
    flux hflux originalFlux horiginalFlux source hsource sourceBound hsourcePointwise hweak
    direction (steps number) (hsteps number).1.ne' (hshiftInside _ (hsmall number))
    ellipticity coefficientBound spatialBound hellipticity hcoefficientBound hellipticityBound
    (hmonotone _ (hsmall number)) (hlipschitz _ (hsmall number)) (hspatial _ (hsmall number)) hgradientSix
  dsimp only at hmodel
  have hgraphs (number : ℕ) : graphs number ∈ W12 region := (hmodel number).1
  have hcoercive (number : ℕ) : ∀ᵐ point ∂volume.restrict region, ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficients number point vector) vector :=
    (hmodel number).2.2.1
  have hbounds (number : ℕ) : ∀ᵐ point ∂volume.restrict region,
      ‖coefficients number point‖ ≤ 3 * coefficientBound := (hmodel number).2.2.2.1
  choose forcings fluxes hforcing hforcingAE hresult hresultWeak using
    fun number => (hmodel number).2.2.2.2
  let forcingBound := spatialBound *
      (eLpNorm (vectorOfClasses (fun index => graph index.succ)) 6 (volume.restrict region)).toReal +
    (measureUnivNNReal (volume.restrict region) : ℝ) ^ (1 / 6 : ℝ) * sourceBound
  have hforcingBound : 0 ≤ forcingBound := by dsimp only [forcingBound]; positivity
  have hextended : Measurable (domain.indicator source) := hsource.indicator hdomain.measurableSet
  have hextendedBound (point : EuclideanSpace ℝ (Fin 3)) :
      |domain.indicator source point| ≤ sourceBound := by
    by_cases hpoint : point ∈ domain
    · rw [Set.indicator_of_mem hpoint]
      exact hsourcePointwise point
    · rw [Set.indicator_of_notMem hpoint, abs_zero]
      exact hsourceBound
  have hforcingNorm (number : ℕ) :
      (eLpNorm (forcings number) 6 (volume.restrict region)).toReal ≤ forcingBound := by
    apply translated_forcing_six_norm_le flux hflux _ (Lp.stronglyMeasurable _).measurable
      hgradientSix (domain.indicator source) hextended sourceBound hsourceBound hextendedBound
      direction (steps number) (hsteps number).1.ne' spatialBound _
      (forcings number) (hforcing number) (hforcingAE number)
    exact (ae_restrict_mem isOpen_ball.measurableSet).mono fun point hpoint =>
      hspatial (steps number) (hsmall number) point hpoint
  let limit : L2D region := restrictL2 (Ω := region) (extendL2 hdomain.measurableSet (graph direction.succ))
  have hweakLimit := interior_differences_tendsto_weak_derivative hdomain isOpen_ball.measurableSet
    hsubset hcontrolled graph hgraph hcutoff hone direction steps (fun number => (hsteps number).1.ne')
    hstepsLimit (fun number => hshiftInside _ (hsmall number))
    (fun number => hshiftControlled _ (hsmall number))
  have hrange (number : ℕ) : ∀ᵐ point ∂volume.restrict region,
      -valueBound ≤ graphs number 0 point ∧ graphs number 0 point ≤ valueBound := by
    filter_upwards [hquotient (steps number) (hsteps number).1.ne' (hsmall number)] with point hpoint
    exact abs_le.mp hpoint
  obtain ⟨representative, hcontinuous, hequal, exponent, hexponent, constant, hconstant, hholder⟩ :=
    DeGiorgi.exists_holder_representative_of_weak_elliptic_limit center radius hradius
      graphs hgraphs limit hweakLimit coefficients fluxes forcings ellipticity (3 * coefficientBound)
      forcingBound hellipticity (by positivity) hforcingBound hcoercive hbounds hresult hresultWeak
      hforcing hforcingNorm (-valueBound) valueBound (by linarith) hrange
  refine ⟨representative, hcontinuous, ?_, exponent, hexponent, constant, hconstant, hholder⟩
  have hlimitOriginal := ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (by linarith : radius / 2 ≤ radius))
    (coeFn_restrictL2_extendL2_of_subset hdomain.measurableSet isOpen_ball.measurableSet
      hsubset (graph direction.succ))
  exact Filter.EventuallyEq.trans hequal hlimitOriginal

theorem gradient_holder_of_measurable_flux_bounds
    {domain controlled : Set (EuclideanSpace ℝ (Fin 3))}
    (hdomain : IsOpen domain)
    (center : EuclideanSpace ℝ (Fin 3)) (radius : ℝ) (hradius : 0 < radius)
    (hsubset : ball center radius ⊆ domain) (hcontrolled : ball center radius ⊆ controlled)
    (graph : H1amb domain) (hgraph : graph ∈ W12 domain)
    {cutoff : EuclideanSpace ℝ (Fin 3) → ℝ} (hcutoff : IsTestFn domain cutoff)
    (hone : ∀ᶠ point in 𝓝ˢ controlled, cutoff point = 1)
    (flux : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hflux : Measurable (Function.uncurry flux))
    (originalFlux : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict domain))
    (horiginalFlux : originalFlux =ᵐ[volume.restrict domain] fun point =>
      flux point (vectorOfClasses (fun index => graph index.succ) point))
    (source : EuclideanSpace ℝ (Fin 3) → ℝ) (hsource : Measurable source)
    (sourceBound : ℝ) (hsourceBound : 0 ≤ sourceBound)
    (hsourcePointwise : ∀ point, |source point| ≤ sourceBound)
    (hweak : ∀ test : EuclideanSpace ℝ (Fin 3) → ℝ, IsTestFn domain test →
      (∫ point in domain, inner ℝ (originalFlux point) (gradient test point)) =
        ∫ point in domain, source point * test point)
    (ellipticity coefficientBound spatialBound : ℝ) (hellipticity : 0 < ellipticity)
    (hcoefficientBound : 0 ≤ coefficientBound) (hellipticityBound : ellipticity ≤ coefficientBound)
    (hspatialBound : 0 ≤ spatialBound)
    (margin : ℝ) (hmargin : 0 < margin)
    (hshiftInside : ∀ direction step, |step| < margin →
      ∀ point ∈ ball center radius, point + hshift direction step ∈ domain)
    (hshiftControlled : ∀ direction step, |step| < margin →
      ∀ point ∈ ball center radius, point + hshift direction step ∈ controlled)
    (hmonotone : ∀ direction step, |step| < margin → ∀ point ∈ ball center radius, ∀ first second,
      ellipticity * ‖first - second‖ ^ 2 ≤ inner ℝ
        (flux (point + hshift direction step) first - flux (point + hshift direction step) second)
        (first - second))
    (hlipschitz : ∀ direction step, |step| < margin → ∀ point ∈ ball center radius, ∀ first second,
      ‖flux (point + hshift direction step) first - flux (point + hshift direction step) second‖ ≤
        coefficientBound * ‖first - second‖)
    (hspatial : ∀ direction step, |step| < margin → ∀ point ∈ ball center radius,
      ‖flux (point + hshift direction step) (vectorOfClasses (fun index => graph index.succ) point) -
        flux point (vectorOfClasses (fun index => graph index.succ) point)‖ ≤
          spatialBound * |step| * ‖vectorOfClasses (fun index => graph index.succ) point‖)
    (hgradientSix : MemLp (vectorOfClasses (fun index => graph index.succ)) 6
      (volume.restrict (ball center radius))) :
    ∀ direction : Fin 3, ∃ representative : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContinuousOn representative (ball center (radius / 4)) ∧
      (representative =ᵐ[volume.restrict (ball center (radius / 4))] graph direction.succ) ∧
      ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
        ∀ x ∈ ball center (radius / 4), ∀ y ∈ ball center (radius / 4),
          |representative y - representative x| ≤ constant * dist y x ^ exponent := by
  have hhalf : 0 < radius / 2 := half_pos hradius
  have hhalfSmall : radius / 2 < radius := by linarith
  obtain ⟨bound, hbound, hquotient⟩ := exists_uniform_interior_difference_bound
    hdomain isOpen_ball hsubset hcontrolled graph hgraph hcutoff hone
    flux hflux originalFlux horiginalFlux source hsource sourceBound hsourceBound hsourcePointwise hweak
    ellipticity coefficientBound spatialBound hellipticity hcoefficientBound hellipticityBound
    hspatialBound margin hmargin hshiftInside hshiftControlled hmonotone hlipschitz hspatial
    hgradientSix center (radius / 2) radius hhalf.le hhalfSmall Subset.rfl
  have hsmallSubset : ball center (radius / 2) ⊆ ball center radius := ball_subset_ball hhalfSmall.le
  intro direction
  have hinnerQuotient (step : ℝ) (hstep : step ≠ 0) (hsmall : |step| < margin) :
      ∀ᵐ point ∂volume.restrict (ball center (radius / 2)),
        |interiorDifferenceGraph hdomain.measurableSet (show MeasurableSet (ball center (radius / 2)) from isOpen_ball.measurableSet)
          direction step graph 0 point| ≤ bound := by
    have hinnerFormula := interiorDifferenceComponent_ae hdomain.measurableSet isOpen_ball.measurableSet
      (hsmallSubset.trans hsubset) direction step
      (fun point hpoint => hshiftInside direction step hsmall point (hsmallSubset hpoint)) (graph 0)
    have houterFormula := ae_restrict_of_ae_restrict_of_subset hsmallSubset
      (interiorDifferenceComponent_ae hdomain.measurableSet isOpen_ball.measurableSet
        hsubset direction step (hshiftInside direction step hsmall) (graph 0))
    filter_upwards [hquotient direction step hstep hsmall, hinnerFormula, houterFormula]
      with point hpoint hinnerValue houterValue
    change |interiorDifferenceComponent hdomain.measurableSet (show MeasurableSet (ball center (radius / 2)) from isOpen_ball.measurableSet) direction step (graph 0) point| ≤ bound
    change |interiorDifferenceComponent hdomain.measurableSet (show MeasurableSet (ball center radius) from isOpen_ball.measurableSet) direction step (graph 0) point| ≤ bound at hpoint
    rw [hinnerValue]
    rw [houterValue] at hpoint
    exact hpoint
  obtain ⟨representative, hcontinuous, hequal, exponent, hexponent, constant, hconstant, hholder⟩ :=
    gradient_holder_of_bounded_interior_differences hdomain center (radius / 2) hhalf
      (hsmallSubset.trans hsubset) (hsmallSubset.trans hcontrolled) graph hgraph hcutoff hone
      flux hflux originalFlux horiginalFlux source hsource sourceBound hsourceBound hsourcePointwise hweak
      ellipticity coefficientBound spatialBound hellipticity hcoefficientBound hellipticityBound hspatialBound
      direction margin hmargin
      (fun step hstep point hpoint => hshiftInside direction step hstep point (hsmallSubset hpoint))
      (fun step hstep point hpoint => hshiftControlled direction step hstep point (hsmallSubset hpoint))
      (fun step hstep point hpoint => hmonotone direction step hstep point (hsmallSubset hpoint))
      (fun step hstep point hpoint => hlipschitz direction step hstep point (hsmallSubset hpoint))
      (fun step hstep point hpoint => hspatial direction step hstep point (hsmallSubset hpoint))
      (hgradientSix.mono_measure (Measure.restrict_mono hsmallSubset le_rfl)) bound hbound.le
      hinnerQuotient
  refine ⟨representative, ?_, ?_, exponent, hexponent, constant, hconstant, ?_⟩
  · simpa only [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hcontinuous
  · simpa only [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hequal
  · simpa only [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hholder

end

end JSPPenrose.NonlinearEvans
