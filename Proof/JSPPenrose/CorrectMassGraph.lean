import JSPPenrose.WeakMassGraph

/-! The Poisson correction changes the load to a vector with a uniform Hölder bound. The original Sobolev gradient is unchanged. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open EllipticPdes
open FixedProfileJet.PreparedHolderProblem

theorem WeakMassGraph.correct {center : SpatialPoint} {radius H C : ℝ}
    (hr : 0 < radius) (hr1 : radius ≤ 1) (hC : 0 ≤ C) :
    ∃ r > (0:ℝ), r < radius ∧ 2*r ≤ 1 ∧ ∃ K β : ℝ≥0, 0 < β ∧
      ∀ (scalar : SpatialPoint → ℝ) (A : TensorField) (source : SpatialPoint → ℝ),
      WeakMassGraph (ball center radius) scalar A source H →
      LocalMassControl source radius C →
        Nonempty (CorrectedGraph (ball center r) scalar A H K β) := by
  obtain ⟨innerRadius, hinnerRadius, hinnerSmall, poissonExponent, hpoissonExponent,
    poissonBound, _, hcorrector⟩ := exists_uniform_c1_poisson_morrey_corrector
    center (radius/16) radius C (3/2) (by positivity) (by linarith) hr1 hC (by norm_num) (by norm_num)
  let localRadius := innerRadius/2
  have hlocalInner : localRadius < innerRadius := half_lt_self hinnerRadius
  have hlocalOriginal : localRadius < radius := by linarith
  refine ⟨localRadius,half_pos hinnerRadius,hlocalOriginal,by linarith,
    Real.toNNReal poissonBound,Real.toNNReal poissonExponent,Real.toNNReal_pos.mpr hpoissonExponent,?_⟩
  intro scalar A source sol mass
  obtain ⟨⟨graph,hgraph,hscalar,hvalue,hslope⟩,flux,hflux,hequation⟩ := sol
  obtain ⟨corrector, _, hcorrectorHolder, hcorrectorEquation⟩ :=
    hcorrector source mass.measurable mass.integrable.integrableOn mass.growth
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
  let localFlux := hfluxMem.toLp flux
  let gradientClass := hgradientMem.toLp (gradient corrector)
  let correctedFlux := localFlux + gradientClass

  let forcing := -gradientClass
  let field := fun x => -gradient corrector x
  have hforcing : forcing =ᵐ[volume.restrict region] field := by
    filter_upwards [Lp.coeFn_neg gradientClass,hgradientMem.coeFn_toLp] with x hn hp
    rw [hn,Pi.neg_apply,hp]
  have hcorrectedFlux : correctedFlux =ᵐ[volume.restrict region] (fun x =>
      Elliptic.matrixCLM (A x) (vectorOfClasses (fun row => localGraph row.succ) x) - forcing x) := by
    filter_upwards [Lp.coeFn_add localFlux gradientClass,Lp.coeFn_neg gradientClass,
      hfluxMem.coeFn_toLp,ae_restrict_of_ae_restrict_of_subset hsubset hflux, hlocalGradient]
      with x ha hn hf ho hg
    rw [ha,Pi.add_apply,hn,Pi.neg_apply,hf,ho,hg,sub_neg_eq_add]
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

  have hs : ∀ᵐ x ∂volume.restrict region, ‖vectorOfClasses (fun k => localGraph k.succ) x‖ ≤ H := by
    filter_upwards [hlocalGradient,ae_restrict_of_ae_restrict_of_subset hsubset hslope] with x hx h
    rwa [hx]
  have hh : HolderOnWith (Real.toNNReal poissonBound) (Real.toNNReal poissonExponent) field region := by
    intro x hx y hy
    dsimp only [field]
    rw [edist_neg_neg]
    exact hcorrectorHolder x (hcorrectorSubset hx) y (hcorrectorSubset hy)
  exact ⟨⟨⟨localGraph,hlocalGraph,hscalar.mono hsubset,hlocalValue,hs⟩,correctedFlux,forcing,field,
    hforcing,hh,hcorrectedFlux,hhomogeneous⟩⟩

end JSPPenrose.CompactFlatHessian
