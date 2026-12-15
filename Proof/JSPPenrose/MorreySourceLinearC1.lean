module

public import JSPPenrose.PoissonMorreyCorrectorC1
public import JSPPenrose.LinearHolderWeakC1
public import JSPPenrose.WeakFluxEquationRestriction

/-! A signed Morrey source is removed from the actual weak equation before linear C1 regularity. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section
set_option maxHeartbeats 2050000

open Filter MeasureTheory Metric Set EllipticPdes
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open scoped BigOperators ContDiff ENNReal NNReal RealInnerProductSpace Topology

theorem poisson_corrected_flux_homogeneous
    {region : Set SpatialPoint}
    (flux correction : Lp SpatialPoint 2 (volume.restrict region))
    (gradientCorrection : SpatialPoint → SpatialPoint)
    (hcorrection : correction =ᵐ[volume.restrict region] gradientCorrection)
    (source : SpatialPoint → ℝ)
    (hflux : ∀ test : testFunctions region,
      (∫ point in region, inner ℝ (flux point) (gradient (test : SpatialPoint → ℝ) point)) =
        -(∫ point in region, source point * (test : SpatialPoint → ℝ) point))
    (hpoisson : ∀ test : testFunctions region,
      (∫ point in region, inner ℝ (gradientCorrection point)
        (gradient (test : SpatialPoint → ℝ) point)) =
        ∫ point in region, source point * (test : SpatialPoint → ℝ) point) :
    ∀ test : H01 region,
      inner ℝ (flux + correction) (vectorOfClasses (fun row => (test : H1amb region) row.succ)) = 0 := by
  apply vector_flux_equation_of_test_functions
  intro test htest
  let testFunction : testFunctions region := ⟨test, htest⟩
  let testGradient := H1Graph.gradCls volume region testFunction
  have htestGradient : testGradient =ᵐ[volume.restrict region] gradient test :=
    H1Graph.coeFn_gradCls testFunction
  have hfluxPair : inner ℝ flux testGradient =
      -(∫ point in region, source point * (test : SpatialPoint → ℝ) point) := by
    rw [L2.inner_def]
    apply (integral_congr_ae ?_).trans (hflux testFunction)
    filter_upwards [htestGradient] with point hp
    rw [hp]
  have hcorrectionPair : inner ℝ correction testGradient =
      ∫ point in region, source point * (test : SpatialPoint → ℝ) point := by
    rw [L2.inner_def]
    apply (integral_congr_ae ?_).trans (hpoisson testFunction)
    filter_upwards [hcorrection, htestGradient] with point hc ht
    rw [hc, ht]
  have hpair : (∫ point in region,
      inner ℝ ((flux + correction) point) (gradient test point)) =
      inner ℝ (flux + correction) testGradient := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [htestGradient] with point hp
    rw [hp]
  rw [hpair, inner_add_left, hfluxPair, hcorrectionPair]
  ring

theorem exists_c1_neighborhood_of_morrey_source
    (center : SpatialPoint) (radius commonRadius massCoefficient beta : ℝ)
    (hradius : 0 < radius) (hsmall : 16 * radius ≤ commonRadius)
    (hcommonUnit : commonRadius ≤ 1) (hmassCoefficient : 0 ≤ massCoefficient)
    (hbeta : 1 < beta) (hbetaUpper : beta ≤ 2) :
    ∃ localRadius > (0 : ℝ), localRadius < radius ∧
      ∀ (scalar : SpatialPoint → ℝ),
      ContinuousOn scalar (ball center radius) →
      ∀ (graph : H1amb (ball center radius)),
      graph ∈ W12 (ball center radius) →
      (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball center radius)] scalar →
      ∀ (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
        (drift : SpatialPoint → SpatialPoint)
        (flux driftClass : Lp SpatialPoint 2 (volume.restrict (ball center radius)))
        (source : SpatialPoint → ℝ),
      Measurable source →
      IntegrableOn source (ball center (4 * radius)) →
      (∀ point size, 0 < size → size ≤ commonRadius →
        (volume.withDensity (fun other => ENNReal.ofReal |source other|)) (closedBall point size) ≤
          ENNReal.ofReal (massCoefficient * size ^ (1 + beta))) →
      driftClass =ᵐ[volume.restrict (ball center radius)] drift →
      flux =ᵐ[volume.restrict (ball center radius)] (fun point =>
        coefficient point (vectorOfClasses (fun row => graph row.succ) point) + driftClass point) →
      (∀ test : testFunctions (ball center radius),
        (∫ point in ball center radius, inner ℝ (flux point)
          (gradient (test : SpatialPoint → ℝ) point)) =
            -(∫ point in ball center radius, source point * (test : SpatialPoint → ℝ) point)) →
      (∀ point ∈ ball center radius,
        (coefficient point : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric) →
      ∀ ellipticity : ℝ, 0 < ellipticity →
      (∀ vector : SpatialPoint,
        ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient center vector) vector) →
      ∀ coefficientConstant driftConstant coefficientExponent driftExponent : ℝ≥0,
      0 < coefficientExponent → 0 < driftExponent →
      HolderOnWith coefficientConstant coefficientExponent coefficient (ball center radius) →
      HolderOnWith driftConstant driftExponent drift (ball center radius) →
      ∃ neighborhood : Set SpatialPoint, IsOpen neighborhood ∧ center ∈ neighborhood ∧
        neighborhood ⊆ ball center localRadius ∧ ContDiffOn ℝ 1 scalar neighborhood ∧
        ∃ constant exponent : ℝ≥0, 0 < exponent ∧
          HolderOnWith constant exponent (gradient scalar) neighborhood := by
  obtain ⟨innerRadius, hinnerRadius, hinnerSmall, poissonExponent, hpoissonExponent,
      poissonBound, hpoissonBound, hcorrector⟩ :=
    CompactFlatHessian.exists_uniform_c1_poisson_morrey_corrector
      center radius commonRadius massCoefficient beta hradius hsmall hcommonUnit
      hmassCoefficient hbeta hbetaUpper
  let localRadius := min (innerRadius / 2) (1 / 2)
  have hlocalRadius : 0 < localRadius := by dsimp only [localRadius]; positivity
  have hlocalInner : localRadius < innerRadius :=
    (min_le_left _ _).trans_lt (half_lt_self hinnerRadius)
  have hlocalOriginal : localRadius < radius := hlocalInner.trans hinnerSmall
  have hlocalHalf : localRadius ≤ 1 / 2 := min_le_right _ _
  refine ⟨localRadius, hlocalRadius, hlocalOriginal, ?_⟩
  intro scalar hscalar graph hgraph hvalue coefficient drift flux driftClass source hsource
    hsourceIntegral hsourceMorrey hdrift hflux hequation hsymmetric ellipticity hellipticity
    hcoercive coefficientConstant driftConstant coefficientExponent driftExponent
    hcoefficientExponent hdriftExponent hcoefficientHolder hdriftHolder
  obtain ⟨corrector, hcorrectorC1, hcorrectorHolder, hcorrectorEquation⟩ :=
    hcorrector source hsource hsourceIntegral hsourceMorrey
  let region := ball center localRadius
  have hsubset : region ⊆ ball center radius := ball_subset_ball hlocalOriginal.le
  have hcorrectorSubset : region ⊆ ball center innerRadius := ball_subset_ball hlocalInner.le
  have hclosedSubset : closedBall center localRadius ⊆ ball center innerRadius :=
    closedBall_subset_ball hlocalInner
  let localGraph := localGraphRestriction isOpen_ball.measurableSet region graph
  have hlocalGraph : localGraph ∈ W12 region :=
    localGraphRestriction_mem_W12 isOpen_ball.measurableSet isOpen_ball.measurableSet
      hsubset graph hgraph
  have hlocalValue : (localGraph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region] scalar :=
    (localGraphRestriction_ae isOpen_ball.measurableSet isOpen_ball.measurableSet
      hsubset graph 0).trans (ae_restrict_of_ae_restrict_of_subset hsubset hvalue)
  have hlocalGradient : vectorOfClasses (fun row => localGraph row.succ)
      =ᵐ[volume.restrict region] vectorOfClasses (fun row => graph row.succ) := by
    filter_upwards [vectorOfClasses_ae (fun row => localGraph row.succ),
      ae_restrict_of_ae_restrict_of_subset hsubset (vectorOfClasses_ae (fun row => graph row.succ)),
      ae_all_iff.mpr (fun row : SpatialIndex => localGraphRestriction_ae isOpen_ball.measurableSet
        isOpen_ball.measurableSet hsubset graph row.succ)] with point hl ho hc
    rw [hl, ho]
    ext row
    exact hc row
  have hgradientContinuous : ContinuousOn (gradient corrector) (closedBall center localRadius) :=
    fun point hpoint => ((hcorrectorHolder.continuousOn
      (Real.toNNReal_pos.mpr hpoissonExponent)).mono hclosedSubset) point hpoint
  obtain ⟨gradientBound, hgradientBound⟩ :=
    (isCompact_closedBall center localRadius).exists_bound_of_continuousOn hgradientContinuous
  let : IsFiniteMeasure (volume.restrict region) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hgradientMem : MemLp (gradient corrector) 2 (volume.restrict region) :=
    MemLp.of_bound ((hgradientContinuous.mono ball_subset_closedBall).aestronglyMeasurable
      isOpen_ball.measurableSet) gradientBound
      ((ae_restrict_mem isOpen_ball.measurableSet).mono fun point hpoint =>
        hgradientBound point (ball_subset_closedBall hpoint))
  have hfluxMem : MemLp flux 2 (volume.restrict region) :=
    (Lp.memLp flux).mono_measure (Measure.restrict_mono_set volume hsubset)
  have hdriftMem : MemLp driftClass 2 (volume.restrict region) :=
    (Lp.memLp driftClass).mono_measure (Measure.restrict_mono_set volume hsubset)
  let localFlux := hfluxMem.toLp flux
  let localDrift := hdriftMem.toLp driftClass
  let gradientClass := hgradientMem.toLp (gradient corrector)
  let correctedFlux := localFlux + gradientClass
  let forcing := -(localDrift + gradientClass)
  let vectorSource := fun point => -(drift point + gradient corrector point)
  have hforcing : forcing =ᵐ[volume.restrict region] vectorSource := by
    filter_upwards [Lp.coeFn_neg (localDrift + gradientClass), Lp.coeFn_add localDrift gradientClass,
      hdriftMem.coeFn_toLp, hgradientMem.coeFn_toLp,
      ae_restrict_of_ae_restrict_of_subset hsubset hdrift] with point hn ha hd hp hb
    rw [hn, Pi.neg_apply, ha, Pi.add_apply, hd, hp, hb]
  have hcorrectedFlux : correctedFlux =ᵐ[volume.restrict region] (fun point =>
      coefficient point (vectorOfClasses (fun row => localGraph row.succ) point) - forcing point) := by
    filter_upwards [Lp.coeFn_add localFlux gradientClass,
      Lp.coeFn_neg (localDrift + gradientClass), Lp.coeFn_add localDrift gradientClass,
      hfluxMem.coeFn_toLp, hdriftMem.coeFn_toLp,
      ae_restrict_of_ae_restrict_of_subset hsubset hflux, hlocalGradient]
      with point ha hn had hf hd ho hg
    rw [ha, hn, Pi.add_apply, Pi.neg_apply, had, Pi.add_apply, hf, hd, ho, hg]
    abel
  have hlocalEquation : ∀ test : testFunctions region,
      (∫ point in region, inner ℝ (localFlux point) (gradient (test : SpatialPoint → ℝ) point)) =
        -(∫ point in region, source point * (test : SpatialPoint → ℝ) point) := by
    intro test
    have hrestricted := weak_flux_equation_restrict hsubset flux (fun point => -source point)
      (fun outerTest => by simpa only [neg_mul, integral_neg] using hequation outerTest)
    apply (integral_congr_ae ?_).trans
      (by simpa only [neg_mul, integral_neg] using hrestricted test)
    filter_upwards [hfluxMem.coeFn_toLp] with point hp
    rw [hp]
  have hpoisson : ∀ test : testFunctions region,
      (∫ point in region, inner ℝ (gradient corrector point)
        (gradient (test : SpatialPoint → ℝ) point)) =
          ∫ point in region, source point * (test : SpatialPoint → ℝ) point :=
    weak_flux_equation_restrict hcorrectorSubset (gradient corrector) source
      (fun test => hcorrectorEquation test test.property)
  have hhomogeneous := poisson_corrected_flux_homogeneous localFlux gradientClass
    (gradient corrector) hgradientMem.coeFn_toLp source hlocalEquation hpoisson
  let exponent := min coefficientExponent
    (min driftExponent (Real.toNNReal poissonExponent))
  have hexponent : 0 < exponent :=
    lt_min hcoefficientExponent (lt_min hdriftExponent (Real.toNNReal_pos.mpr hpoissonExponent))
  have hdiameter : ∀ first ∈ region, ∀ second ∈ region, edist first second ≤ (1 : ℝ≥0∞) := by
    intro first hfirst second hsecond
    have hdistance : dist first second ≤ 1 := by
      have htriangle := dist_triangle first center second
      have hfirstDistance := mem_ball.mp hfirst
      have hsecondDistance := mem_ball.mp hsecond
      rw [dist_comm center second] at htriangle
      linarith
    simpa only [edist_dist, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hdistance
  have hcoefficientLocal : HolderOnWith coefficientConstant exponent coefficient region := by
    simpa only [NNReal.one_rpow, mul_one] using
      HolderOnWith.of_le hdiameter (hcoefficientHolder.mono hsubset) (min_le_left _ _)
  have hdriftLocal : HolderOnWith driftConstant exponent drift region := by
    simpa only [NNReal.one_rpow, mul_one] using
      HolderOnWith.of_le hdiameter (hdriftHolder.mono hsubset)
        ((min_le_right _ _).trans (min_le_left _ _))
  have hcorrectorLocal : HolderOnWith (Real.toNNReal poissonBound) exponent
      (gradient corrector) region := by
    simpa only [NNReal.one_rpow, mul_one] using
      HolderOnWith.of_le hdiameter (hcorrectorHolder.mono hcorrectorSubset)
        ((min_le_right _ _).trans (min_le_right _ _))
  have hvectorSource : HolderOnWith (driftConstant + Real.toNNReal poissonBound)
      exponent vectorSource region := by
    intro first hfirst second hsecond
    change edist (-(drift first + gradient corrector first))
      (-(drift second + gradient corrector second)) ≤ _
    rw [edist_neg_neg]
    calc
      _ ≤ edist (drift first) (drift second) +
          edist (gradient corrector first) (gradient corrector second) := edist_add_add_le _ _ _ _
      _ ≤ (driftConstant : ℝ≥0∞) * edist first second ^ (exponent : ℝ) +
          (Real.toNNReal poissonBound : ℝ≥0∞) * edist first second ^ (exponent : ℝ) :=
        add_le_add (hdriftLocal first hfirst second hsecond)
          (hcorrectorLocal first hfirst second hsecond)
      _ = _ := by rw [← add_mul, ENNReal.coe_add]
  exact exists_holder_gradient_neighborhood_of_weak_divergence center localRadius center
    (mem_ball_self hlocalRadius) scalar (hscalar.mono hsubset) localGraph hlocalGraph hlocalValue
    coefficient vectorSource correctedFlux forcing hforcing hcorrectedFlux hhomogeneous
    (fun point hp => hsymmetric point (hsubset hp)) ellipticity hellipticity hcoercive
    coefficientConstant (driftConstant + Real.toNNReal poissonBound) exponent hexponent
    hcoefficientLocal hvectorSource

end

end JSPPenrose.NonlinearEvans

