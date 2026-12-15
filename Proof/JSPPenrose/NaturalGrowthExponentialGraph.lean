module

public import JSPPenrose.NaturalGrowthWeightedFlux
public import JSPPenrose.NaturalGrowthSourceMeasure
public import JSPPenrose.WeakGradientCoordinateGraph

/-! The actual exponential weak gradient gives a coordinate graph and a scalar-measure subsolution. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology RealInnerProductSpace
open EllipticPdes EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

theorem exists_natural_growth_exponential_graph
    (bound ellipticity driftBound sourceBound rate : ℝ)
    (hbound : 0 ≤ bound) (hellipticity : 0 < ellipticity)
    (hsourceBound : 0 ≤ sourceBound) (hrate : 2 * sourceBound ≤ |rate| * ellipticity)
    (center : EuclideanSpace ℝ (Fin 3)) (radius : ℝ)
    (coefficient : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hcoefficient : AEStronglyMeasurable coefficient (volume.restrict (ball center radius)))
    (coefficientBound : ℝ)
    (hcoefficientBound : ∀ᵐ point ∂volume.restrict (ball center radius),
      ‖coefficient point‖ ≤ coefficientBound)
    (drift : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (ball center radius)))
    (value : EuclideanSpace ℝ (Fin 3) → ℝ)
    (derivative : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (source measureDensity : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hweak : HasWeakFDerivOn ⟨ball center radius, isOpen_ball⟩ value
      (fun point => innerSL ℝ (derivative point)) volume)
    (hvalue : Measurable value) (hderivative : MemLp derivative 2 (volume.restrict (ball center radius)))
    (hsource : Integrable source (volume.restrict (ball center radius)))
    (hmeasure : Integrable measureDensity (volume.restrict (ball center radius)))
    (hmeasureMeasurable : Measurable measureDensity)
    (hmeasureNonnegative : ∀ᵐ point ∂volume.restrict (ball center radius), 0 ≤ measureDensity point)
    (hequation : ∀ test : testFunctions (ball center radius),
      (∫ point in ball center radius, inner ℝ (coefficient point (derivative point) + drift point)
        (gradient (test : EuclideanSpace ℝ (Fin 3) → ℝ) point)) =
          ∫ point in ball center radius, -source point * (test : EuclideanSpace ℝ (Fin 3) → ℝ) point)
    (hbounded : ∀ᵐ point ∂volume.restrict (ball center radius), |value point| ≤ bound)
    (hsourceGrowth : ∀ᵐ point ∂volume.restrict (ball center radius),
      |source point| ≤ sourceBound * (1 + ‖derivative point‖ ^ 2) + measureDensity point)
    (hcoercive : ∀ᵐ point ∂volume.restrict (ball center radius), ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ vector (coefficient point vector))
    (hdrift : ∀ᵐ point ∂volume.restrict (ball center radius), ‖drift point‖ ≤ driftBound) :
    let constant := Real.exp (|rate| * bound) *
      (|rate| * sourceBound + rate ^ 2 * driftBound ^ 2 / (2 * ellipticity))
    let sourceCoefficient := Real.exp (|rate| * bound) * |rate|
    ∃ (graph : H1amb (ball center radius))
      (flux forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (ball center radius))),
      graph ∈ W12 (ball center radius) ∧
      ((graph 0 : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (ball center radius)]
        fun point => Real.exp (rate * value point)) ∧
      (forcing =ᵐ[volume.restrict (ball center radius)] fun point =>
        (rate * Real.exp (rate * value point)) • drift point) ∧
      (flux =ᵐ[volume.restrict (ball center radius)] fun point =>
        coefficient point (vectorOfClasses (fun index => graph index.succ) point) + forcing point) ∧
      (∀ test : testFunctions (ball center radius), (∀ point, 0 ≤ (test : EuclideanSpace ℝ (Fin 3) → ℝ) point) →
        (∫ point in ball center radius, inner ℝ (flux point)
          (gradient (test : EuclideanSpace ℝ (Fin 3) → ℝ) point)) ≤
            ∫ point in ball center radius, (test : EuclideanSpace ℝ (Fin 3) → ℝ) point
              ∂naturalGrowthSourceMeasure constant sourceCoefficient measureDensity) ∧
      (∀ᵐ point ∂volume.restrict (ball center radius),
        ‖forcing point‖ ≤ |rate| * Real.exp (|rate| * bound) * driftBound) := by
  letI : IsFiniteMeasure (volume.restrict (ball center radius)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  dsimp only
  let exponential := fun point => Real.exp (rate * value point)
  let exponentialGradient := fun point => (rate * Real.exp (rate * value point)) • derivative point
  let exponentialForcing := fun point => (rate * Real.exp (rate * value point)) • drift point
  let sourceConstant := Real.exp (|rate| * bound) *
    (|rate| * sourceBound + rate ^ 2 * driftBound ^ 2 / (2 * ellipticity))
  let sourceCoefficient := Real.exp (|rate| * bound) * |rate|
  have hsourceConstant : 0 ≤ sourceConstant := by dsimp only [sourceConstant]; positivity
  have hsourceCoefficient : 0 ≤ sourceCoefficient := by dsimp only [sourceCoefficient]; positivity
  have hexponentialMeasurable : Measurable exponential :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hvalue)
  have hexponentialBound : ∀ᵐ point ∂volume.restrict (ball center radius),
      ‖exponential point‖ ≤ Real.exp (|rate| * bound) := by
    filter_upwards [hbounded] with point hpoint
    change ‖Real.exp (rate * value point)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hpoint (abs_nonneg _))
  have hexponentialLp : MemLp exponential 2 (volume.restrict (ball center radius)) :=
    MemLp.of_bound hexponentialMeasurable.aestronglyMeasurable _ hexponentialBound
  obtain ⟨hexponentialWeak, hexponentialGradientLp, hsubsolution⟩ :=
    natural_growth_weighted_flux_subsolution bound ellipticity driftBound sourceBound rate
      hbound hellipticity hsourceBound hrate isOpen_ball coefficient hcoefficient coefficientBound
      hcoefficientBound drift value derivative source measureDensity hweak hvalue hderivative hsource
      hmeasure hmeasureNonnegative hequation hbounded hsourceGrowth hcoercive hdrift
  obtain ⟨graph, hgraph, hgraphValue, hgraphGradient⟩ :=
    exists_coordinate_graph_of_weak_gradient isOpen_ball exponential exponentialGradient
      hexponentialWeak hexponentialLp hexponentialGradientLp
  have hfactorMeasurable : AEStronglyMeasurable (fun point => rate * exponential point)
      (volume.restrict (ball center radius)) :=
    (measurable_const.mul hexponentialMeasurable).aestronglyMeasurable
  have hfactorBound : ∀ᵐ point ∂volume.restrict (ball center radius),
      ‖rate * exponential point‖ ≤ |rate| * Real.exp (|rate| * bound) := by
    filter_upwards [hexponentialBound] with point hpoint
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hpoint (abs_nonneg _)
  have hforcingLp : MemLp exponentialForcing 2 (volume.restrict (ball center radius)) := by
    apply (Lp.memLp drift).of_le_mul
      (c := |rate| * Real.exp (|rate| * bound))
      (hfactorMeasurable.smul (Lp.memLp drift).aestronglyMeasurable)
    filter_upwards [hfactorBound] with point hpoint
    change ‖(rate * exponential point) • drift point‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hpoint (norm_nonneg _)
  have hprincipalLp : MemLp (fun point => coefficient point (exponentialGradient point))
      2 (volume.restrict (ball center radius)) := by
    apply hexponentialGradientLp.of_le_mul (c := coefficientBound)
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hcoefficient.prodMk hexponentialGradientLp.aestronglyMeasurable))
    filter_upwards [hcoefficientBound] with point hpoint
    exact ((coefficient point).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hpoint (norm_nonneg _))
  let forcing := hforcingLp.toLp exponentialForcing
  let flux := (hprincipalLp.add hforcingLp).toLp
    (fun point => coefficient point (exponentialGradient point) + exponentialForcing point)
  have hraw : flux =ᵐ[volume.restrict (ball center radius)]
      (fun point => coefficient point (exponentialGradient point) + exponentialForcing point) :=
    (hprincipalLp.add hforcingLp).coeFn_toLp
  have hforcing : forcing =ᵐ[volume.restrict (ball center radius)] exponentialForcing :=
    hforcingLp.coeFn_toLp
  have hflux : flux =ᵐ[volume.restrict (ball center radius)] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) + forcing point := by
    filter_upwards [hraw, hforcing, hgraphGradient] with point hfluxPoint hforcingPoint hgradientPoint
    rw [hfluxPoint, hforcingPoint, hgradientPoint]
  refine ⟨graph, flux, forcing, hgraph, hgraphValue, hforcingLp.coeFn_toLp, hflux, ?_, ?_⟩
  · intro test htest
    have hleft : (∫ point in ball center radius, inner ℝ (flux point)
        (gradient (test : EuclideanSpace ℝ (Fin 3) → ℝ) point)) =
        ∫ point in ball center radius,
          inner ℝ (coefficient point (exponentialGradient point) + exponentialForcing point)
            (gradient (test : EuclideanSpace ℝ (Fin 3) → ℝ) point) := by
      apply integral_congr_ae
      filter_upwards [hraw] with point hpoint
      rw [hpoint]
    rw [hleft, naturalGrowthSourceMeasure_integral_of_ae_nonnegative sourceConstant sourceCoefficient
      hsourceConstant hsourceCoefficient measureDensity hmeasureMeasurable
      (ball center radius) measurableSet_ball hmeasureNonnegative]
    exact hsubsolution test htest
  · filter_upwards [hforcing, hfactorBound, hdrift] with point hpoint hfactor hdriftPoint
    rw [hpoint]
    dsimp only [exponentialForcing]
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hdriftPoint (by positivity))

end

end JSPPenrose
