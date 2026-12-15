module

public import JSPPenrose.ArtificialSphereTestForm
public import JSPPenrose.IntrinsicLocalSourceIdentity

/-!
The completed regularized source in an arbitrary open coordinate region.
The source equality follows from actual generator partials and continuity
of the regularized norm on the L2 gradient graph.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

namespace JSPPenrose.ManifoldMixedGraph

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance regionalSourceMeasurableSpace : MeasurableSpace M := borel M
local instance regionalSourceBorelSpace : BorelSpace M := ⟨rfl⟩

private theorem coordinate_gradient_add
    (chart : SmoothCoordinateChart M) (first second : M → ℝ)
    (hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    gradient ((fun other => first other + second other) ∘ chart.chart.symm) point =
      gradient (first ∘ chart.chart.symm) point + gradient (second ∘ chart.chart.symm) point := by
  change (InnerProductSpace.toDual ℝ SpatialPoint).symm
      (fderiv ℝ ((first ∘ chart.chart.symm) + (second ∘ chart.chart.symm)) point) = _
  rw [fderiv_add ((chart.scalar_contDiffAt first hfirst hpoint).differentiableAt (by simp))
      ((chart.scalar_contDiffAt second hsecond hpoint).differentiableAt (by simp)), map_add]
  rfl

theorem IntrinsicH1.exists_regularized_source_identity_on_region
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M) (region compact : Set SpatialPoint)
    (hregionOpen : IsOpen region) (hclosed : IsCompact compact) (hnonempty : compact.Nonempty)
    (hsubset : region ⊆ compact) (htarget : compact ⊆ chart.chart.target)
    (hinside : ∀ point ∈ region, chart.chart.symm point ∈ closure domain)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm region)
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict region) ≤ measureBound • data.volume)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb region)
    (hpartials : ∀ (generator : EnergyGenerator data domain hcompact) (direction : SpatialIndex),
      (localGraph generator direction.succ : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
        partialD direction ((EnergyGenerator.toSmooth data hcompact generator : M → ℝ) ∘ chart.chart.symm))
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift) :
    ∃ localSource : IntrinsicH1 data domain hcompact → L2D region,
      Continuous localSource ∧
      (∀ function, ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination
          (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
            hdrift hregularizer hforcing hlift function) = localSource function) ∧
      ∀ function, (localSource function : SpatialPoint → ℝ)
        =ᵐ[volume.restrict region] fun point =>
          drift (chart.chart.symm point) * RegularizedNorm.metricValue
            (coordinatePrincipal (chart.metricInCoordinates data) point)
            (coordinateGradientMap region (localGraph function) point +
              gradient (lift ∘ chart.chart.symm) point)
            (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point) := by
  let measure := volume.restrict region
  have hregion : MeasurableSet region := hregionOpen.measurableSet
  let coefficient := coordinatePrincipal (chart.metricInCoordinates data)
  let weight := drift ∘ chart.chart.symm
  let reg := regularizer ∘ chart.chart.symm
  let force := forcing ∘ chart.chart.symm
  let shift := gradient (lift ∘ chart.chart.symm)
  have hcoefficientContinuous : ContinuousOn coefficient compact := by
    have hinv : ContinuousOn (fun point => (chart.metricInCoordinates data point)⁻¹) compact := by
      intro point hpoint
      exact (contDiffAt_tensor_inverse (chart.metricInCoordinates_contDiffAt data (htarget hpoint))
        (chart.metricInCoordinates_posDef data (htarget hpoint)).det_pos.ne').continuousAt.continuousWithinAt
    have hmatrix : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
      (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
    exact hmatrix.comp_continuousOn hinv
  have hweightContinuous : ContinuousOn weight compact :=
    hdrift.comp_continuousOn (chart.chart.continuousOn_symm.mono htarget)
  have hregContinuous : ContinuousOn reg compact :=
    hregularizer.comp_continuousOn (chart.chart.continuousOn_symm.mono htarget)
  have hforceContinuous : ContinuousOn force compact :=
    hforcing.comp_continuousOn (chart.chart.continuousOn_symm.mono htarget)
  have hshiftContinuous : ContinuousOn shift compact := by
    intro point hpoint
    change ContinuousWithinAt
      (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm
        (fderiv ℝ (lift ∘ chart.chart.symm) other)) compact point
    exact ((InnerProductSpace.toDual ℝ SpatialPoint).symm.continuousAt.comp
      ((chart.scalar_contDiffAt lift hlift (htarget hpoint)).continuousAt_fderiv (by simp))).continuousWithinAt
  obtain ⟨rawCoefficientBound, hrawCoefficientBound⟩ := hclosed.exists_bound_of_continuousOn hcoefficientContinuous
  obtain ⟨rawWeightBound, hrawWeightBound⟩ := hclosed.exists_bound_of_continuousOn hweightContinuous
  let coefficientBound := max 0 rawCoefficientBound
  let weightBound := max 0 rawWeightBound
  have hcoefficientBound : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ coefficientBound := by
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    exact (hrawCoefficientBound point (hsubset hpoint)).trans (le_max_right _ _)
  have hweightBound : ∀ᵐ point ∂measure, |weight point| ≤ weightBound := by
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    have hbound : ‖weight point‖ ≤ weightBound :=
      (hrawWeightBound point (hsubset hpoint)).trans (le_max_right _ _)
    simpa only [Real.norm_eq_abs] using hbound
  obtain ⟨ellipticity, hellipticity, helliptic⟩ :=
    chart.principal_uniformlyElliptic_on_compact data compact hclosed hnonempty htarget
  have hcoercive : ∀ᵐ point ∂measure, ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ ⟪coefficient point vector, vector⟫ := by
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    exact helliptic.coercive point (hsubset hpoint)
  have hcoefficientMeasurable : AEStronglyMeasurable coefficient measure :=
    (hcoefficientContinuous.mono hsubset).aestronglyMeasurable hregion
  have hweightMeasurable : AEStronglyMeasurable weight measure :=
    (hweightContinuous.mono hsubset).aestronglyMeasurable hregion
  have hregLp := WeakRegularizedSource.memLp_of_continuousOn_compact
    hregion hclosed hsubset hregContinuous 2
  have hforceLp := WeakRegularizedSource.memLp_of_continuousOn_compact
    hregion hclosed hsubset hforceContinuous 2
  have hshiftLp := WeakRegularizedSource.memLp_of_continuousOn_compact
    hregion hclosed hsubset hshiftContinuous 2
  let regularizerLp := hregLp.toLp reg
  let forcingLp := hforceLp.toLp force
  let shiftLp := hshiftLp.toLp shift
  let gradientMap := (coordinateGradientMap region).comp localGraph
  let sourceMap := RegularizedNorm.weightedMetricValueL2 coefficient hcoefficientMeasurable
    coefficientBound (le_max_left _ _) hcoefficientBound weight hweightMeasurable
    weightBound hweightBound regularizerLp forcingLp
  let localSource := fun function => sourceMap (gradientMap function + shiftLp)
  have hsourceContinuous : Continuous localSource :=
    (RegularizedNorm.weightedMetricValueL2_lipschitzWith_all_regularizers coefficient
      hcoefficientMeasurable ellipticity coefficientBound hellipticity (le_max_left _ _)
      hcoefficientBound hcoercive weight hweightMeasurable weightBound (le_max_left _ _)
      hweightBound regularizerLp forcingLp).continuous.comp
        (gradientMap.continuous.add continuous_const)
  have hformula (function : IntrinsicH1 data domain hcompact) :
      (localSource function : SpatialPoint → ℝ) =ᵐ[measure]
        fun point => weight point * RegularizedNorm.metricValue (coefficient point)
          (gradientMap function point + shift point) (reg point) + force point := by
    filter_upwards [RegularizedNorm.weightedMetricValueL2_coeFn coefficient hcoefficientMeasurable
      coefficientBound (le_max_left _ _) hcoefficientBound weight hweightMeasurable
      weightBound hweightBound regularizerLp forcingLp (gradientMap function + shiftLp),
      Lp.coeFn_add (gradientMap function) shiftLp, hshiftLp.coeFn_toLp,
      hregLp.coeFn_toLp, hforceLp.coeFn_toLp] with point hsource hadd hshift hreg hforce
    change sourceMap (gradientMap function + shiftLp) point = _
    rw [hsource, hadd, Pi.add_apply, hshift, hreg, hforce]
  let pullback := ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination
  have hquasi : QuasiMeasurePreserving inverse measure data.volume :=
    ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdomination⟩
  have hequality (function : IntrinsicH1 data domain hcompact) :
      pullback (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
        hdrift hregularizer hforcing hlift function) = localSource function := by
    refine UniformSpace.Completion.induction_on function
      (isClosed_eq
        (pullback.continuous.comp (IntrinsicH1.regularizedSource_continuous data hcompact
          drift regularizer forcing lift hdrift hregularizer hforcing hlift)) hsourceContinuous) ?_
    intro generator
    let scalar : M → ℝ := EnergyGenerator.toSmooth data hcompact generator
    have hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar :=
      (EnergyGenerator.toSmooth data hcompact generator).property.1
    have hgradient : (gradientMap (generator : IntrinsicH1 data domain hcompact) :
        SpatialPoint → SpatialPoint) =ᵐ[measure] gradient (scalar ∘ chart.chart.symm) := by
      filter_upwards [coordinateGradientMap_ae region (localGraph (generator : IntrinsicH1 data domain hcompact)),
        ae_all_iff.mpr (hpartials generator)] with point hvector hpartial
      change (coordinateGradientMap region
        (localGraph (generator : IntrinsicH1 data domain hcompact)) : SpatialPoint → SpatialPoint) point = _
      rw [hvector]
      ext direction
      simpa only [partialD, partialDerivative, spatialDirection] using
        (hpartial direction).trans (gradient_coordinate_apply _ _ direction).symm
    have hsource := hquasi.ae_eq_comp (IntrinsicH1.regularizedSource_coe_ae data hcompact
      drift regularizer forcing lift hdrift hregularizer hforcing hlift generator)
    apply Lp.ext
    filter_upwards [ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hdomination
      (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
        hdrift hregularizer hforcing hlift generator), hsource, hformula generator,
      hgradient, ae_restrict_mem hregion] with point hpull hsourceAt hlocal hgrad hpoint
    change IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
      hdrift hregularizer hforcing hlift generator (inverse point) =
      (closure domain).indicator
        (EnergyGenerator.regularizedSourceFunction data hcompact drift regularizer forcing lift generator)
          (inverse point) at hsourceAt
    change pullback (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
      hdrift hregularizer hforcing hlift generator) point = localSource generator point
    rw [hpull, hsourceAt, hinverseEq hpoint, indicator_of_mem (hinside point hpoint), hlocal]
    change EnergyGenerator.regularizedSourceFunction data hcompact drift regularizer forcing lift generator
      (chart.chart.symm point) = weight point * RegularizedNorm.metricValue (coefficient point)
        ((coordinateGradientMap region (localGraph generator) : SpatialPoint → SpatialPoint) point + shift point)
        (reg point) + force point
    have hgradCoordinate :
        (coordinateGradientMap region (localGraph generator) : SpatialPoint → SpatialPoint) point =
          gradient (scalar ∘ chart.chart.symm) point := by
      change (gradientMap (generator : IntrinsicH1 data domain hcompact) :
        SpatialPoint → SpatialPoint) point = _
      exact hgrad
    rw [hgradCoordinate]
    change data.regularizedLaplacianSource (fun other => scalar other + lift other)
      drift regularizer forcing (chart.chart.symm point) = _
    unfold SmoothInitialData.regularizedLaplacianSource SmoothInitialData.regularizedGradientNorm
      RegularizedNorm.metricValue
    rw [chart.gradientNorm_sq_eq_coordinate_inner_at data (fun other => scalar other + lift other)
      (htarget (hsubset hpoint)) ((hscalar.add hlift).mdifferentiableAt (by simp)),
      coordinate_gradient_add chart scalar lift hscalar hlift (htarget (hsubset hpoint))]
    rfl
  exact ⟨localSource, hsourceContinuous, hequality, hformula⟩

end JSPPenrose.ManifoldMixedGraph
