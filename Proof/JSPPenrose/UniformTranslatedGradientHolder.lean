module

public import JSPPenrose.TranslatedGradientHolder
public import JSPPenrose.UniformEllipticWeakLimitHolder

/-! Common translated-equation bounds give one gradient Holder modulus across a solution family. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem exists_uniform_translated_gradient_holder
    (center : EuclideanSpace ℝ (Fin 3))
    (radius ellipticity coefficientBound spatialBound sourceBound gradientNormBound valueBound : ℝ)
    (hradius : 0 < radius) (hellipticity : 0 < ellipticity)
    (hcoefficientBound : 0 ≤ coefficientBound) (hellipticityBound : ellipticity ≤ coefficientBound)
    (hspatialBound : 0 ≤ spatialBound) (hsourceBound : 0 ≤ sourceBound)
    (hgradientNormBound : 0 ≤ gradientNormBound) (hvalueBound : 0 ≤ valueBound) :
    ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ (0 : ℝ),
      ∀ (domain controlled : Set (EuclideanSpace ℝ (Fin 3))) (hdomain : IsOpen domain),
      ball center radius ⊆ domain → ball center radius ⊆ controlled →
      ∀ (graph : H1amb domain), graph ∈ W12 domain →
      ∀ (cutoff : EuclideanSpace ℝ (Fin 3) → ℝ) (_hcutoff : IsTestFn domain cutoff),
      (∀ᶠ point in 𝓝ˢ controlled, cutoff point = 1) →
      ∀ flux : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      Measurable (Function.uncurry flux) →
      ∀ originalFlux : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict domain),
      (originalFlux =ᵐ[volume.restrict domain] fun point =>
        flux point (vectorOfClasses (fun index => graph index.succ) point)) →
      ∀ source : EuclideanSpace ℝ (Fin 3) → ℝ, Measurable source →
      (∀ point, |source point| ≤ sourceBound) →
      (∀ test : EuclideanSpace ℝ (Fin 3) → ℝ, IsTestFn domain test →
        (∫ point in domain, inner ℝ (originalFlux point) (gradient test point)) =
          ∫ point in domain, source point * test point) →
      ∀ (direction : Fin 3) (margin : ℝ), 0 < margin →
      (∀ step, |step| < margin → ∀ point ∈ ball center radius,
        point + hshift direction step ∈ domain) →
      (∀ step, |step| < margin → ∀ point ∈ ball center radius,
        point + hshift direction step ∈ controlled) →
      (∀ step, |step| < margin → ∀ point ∈ ball center radius, ∀ first second,
        ellipticity * ‖first - second‖ ^ 2 ≤ inner ℝ
          (flux (point + hshift direction step) first - flux (point + hshift direction step) second)
          (first - second)) →
      (∀ step, |step| < margin → ∀ point ∈ ball center radius, ∀ first second,
        ‖flux (point + hshift direction step) first - flux (point + hshift direction step) second‖ ≤
          coefficientBound * ‖first - second‖) →
      (∀ step, |step| < margin → ∀ point ∈ ball center radius,
        ‖flux (point + hshift direction step) (vectorOfClasses (fun index => graph index.succ) point) -
          flux point (vectorOfClasses (fun index => graph index.succ) point)‖ ≤
            spatialBound * |step| * ‖vectorOfClasses (fun index => graph index.succ) point‖) →
      MemLp (vectorOfClasses (fun index => graph index.succ)) 6 (volume.restrict (ball center radius)) →
      (eLpNorm (vectorOfClasses (fun index => graph index.succ)) 6
        (volume.restrict (ball center radius))).toReal ≤ gradientNormBound →
      (∀ step, step ≠ 0 → |step| < margin →
        ∀ᵐ point ∂volume.restrict (ball center radius),
          |interiorDifferenceGraph hdomain.measurableSet (show MeasurableSet (ball center radius) from isOpen_ball.measurableSet)
            direction step graph 0 point| ≤ valueBound) →
      ∃ representative : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContinuousOn representative (ball center (radius / 2)) ∧
        (representative =ᵐ[volume.restrict (ball center (radius / 2))] graph direction.succ) ∧
        ∀ x ∈ ball center (radius / 2), ∀ y ∈ ball center (radius / 2),
          |representative y - representative x| ≤ constant * dist y x ^ exponent := by
  let : IsFiniteMeasure (volume.restrict (ball center radius)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  let forcingBound := spatialBound * gradientNormBound +
    (measureUnivNNReal (volume.restrict (ball center radius)) : ℝ) ^ (1 / 6 : ℝ) * sourceBound
  have hforcingBound : 0 ≤ forcingBound := by dsimp only [forcingBound]; positivity
  obtain ⟨exponent, hexponent, constant, hconstant, huniform⟩ :=
    DeGiorgi.exists_uniform_holder_representative_of_weak_elliptic_limit radius ellipticity
      (3 * coefficientBound) forcingBound (-valueBound) valueBound hradius hellipticity
      (by positivity) hforcingBound (by linarith)
  refine ⟨exponent, hexponent, constant, hconstant, ?_⟩
  intro domain controlled hdomain hsubset hcontrolled graph hgraph cutoff hcutoff hone
    flux hflux originalFlux horiginalFlux source hsource hsourcePointwise hweak
    direction margin hmargin hshiftInside hshiftControlled hmonotone hlipschitz hspatial
    hgradientSix hgradientNorm hquotient
  classical
  let region := ball center radius
  obtain ⟨steps, _, hsteps, hstepsLimit⟩ := exists_seq_strictAnti_tendsto' hmargin
  have hsmall (number : ℕ) : |steps number| < margin := by
    rw [abs_of_pos (hsteps number).1]
    exact (hsteps number).2
  let graphs : ℕ → H1amb region := fun number =>
    interiorDifferenceGraph hdomain.measurableSet isOpen_ball.measurableSet direction (steps number) graph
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
    have hactual := translated_forcing_six_norm_le flux hflux _ (Lp.stronglyMeasurable _).measurable
      hgradientSix (domain.indicator source) hextended sourceBound hsourceBound hextendedBound
      direction (steps number) (hsteps number).1.ne' spatialBound
      ((ae_restrict_mem (show MeasurableSet (ball center radius) from isOpen_ball.measurableSet)).mono fun point hpoint =>
        hspatial (steps number) (hsmall number) point hpoint)
      (forcings number) (hforcing number) (hforcingAE number)
    apply hactual.trans
    exact add_le_add_left (mul_le_mul_of_nonneg_left hgradientNorm hspatialBound) _
  let limit : L2D region := restrictL2 (Ω := region) (extendL2 hdomain.measurableSet (graph direction.succ))
  have hweakLimit := interior_differences_tendsto_weak_derivative hdomain isOpen_ball.measurableSet
    hsubset hcontrolled graph hgraph hcutoff hone direction steps (fun number => (hsteps number).1.ne')
    hstepsLimit (fun number => hshiftInside _ (hsmall number))
    (fun number => hshiftControlled _ (hsmall number))
  have hrange (number : ℕ) : ∀ᵐ point ∂volume.restrict region,
      -valueBound ≤ graphs number 0 point ∧ graphs number 0 point ≤ valueBound := by
    filter_upwards [hquotient (steps number) (hsteps number).1.ne' (hsmall number)] with point hpoint
    exact abs_le.mp hpoint
  obtain ⟨representative, hcontinuous, hequal, hholder⟩ :=
    huniform center graphs hgraphs limit hweakLimit coefficients fluxes forcings
      hcoercive hbounds hresult hresultWeak hforcing hforcingNorm hrange
  refine ⟨representative, hcontinuous, ?_, hholder⟩
  have hlimitOriginal := ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (by linarith : radius / 2 ≤ radius))
    (coeFn_restrictL2_extendL2_of_subset hdomain.measurableSet isOpen_ball.measurableSet
      hsubset (graph direction.succ))
  exact Filter.EventuallyEq.trans hequal hlimitOriginal

end

end JSPPenrose.NonlinearEvans
