module

public import JSPPenrose.IntrinsicBoundaryH1Coordinates
public import JSPPenrose.BoundaryCoordinateGeometry
public import JSPPenrose.IntrinsicLocalSourceIdentity

/-!
The completed regularized intrinsic source in an actual boundary half-ball.
The inverse metric is the one induced by the sheared boundary coordinates.
The lift enters through its within-gradient on the closed upper half-space,
which has the required continuity up to the physical boundary.

The half-ball is assumed to parametrize points in the closure of the
generator domain. This removes the support indicator in the completed
source. The first-order coordinate graph and its value representative are
the data furnished by IntrinsicBoundaryH1Coordinates. Equality of the two
continuous source maps follows from equality on smooth generators.

The L2 construction adapts IntrinsicLocalSourceIdentity. One-sided lift
regularity follows the construction in CorrectedBoundaryReflection.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace
  Matrix.Norms.Elementwise
open EllipticPdes.Sobolev
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance boundarySourceIdentityMeasurableSpace : MeasurableSpace M := borel M
local instance boundarySourceIdentityBorelSpace : BorelSpace M := ⟨rfl⟩

private theorem boundarySource_gradient_pullback_add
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

theorem IntrinsicH1.exists_boundary_regularized_source_identity
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (patch : BoundaryScalarPatch data) (radius : ℝ) (hradius : 0 < radius)
    (hradiusPatch : radius < patch.radius)
    (hinside : ∀ point ∈ openUpperHalfBall (0 : SpatialIndex) patch.base radius,
      patch.coordinates.parametrization point ∈ closure domain)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse patch.coordinates.parametrization
      (openUpperHalfBall (0 : SpatialIndex) patch.base radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse
      (volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)) ≤ measureBound • data.volume)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
      H1amb (openUpperHalfBall (0 : SpatialIndex) patch.base radius))
    (hgraph : ∀ function, localGraph function ∈ W12
      (openUpperHalfBall (0 : SpatialIndex) patch.base radius))
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)]
        (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ patch.coordinates.parametrization)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift) :
    ∃ localSource : IntrinsicH1 data domain hcompact →
        L2D (openUpperHalfBall (0 : SpatialIndex) patch.base radius),
      Continuous localSource ∧
      (∀ function, ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination
          (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
            hdrift hregularizer hforcing hlift function) = localSource function) ∧
      ∀ function, (localSource function : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)] fun point =>
          drift (patch.coordinates.parametrization point) * RegularizedNorm.metricValue
            (coordinatePrincipal patch.regularityMetric point)
            (coordinateGradientMap (openUpperHalfBall (0 : SpatialIndex) patch.base radius)
                (localGraph function) point +
              gradientWithin (lift ∘ patch.coordinates.parametrization)
                (closedUpperHalfSpace (0 : SpatialIndex)) point)
            (regularizer (patch.coordinates.parametrization point)) +
              forcing (patch.coordinates.parametrization point) := by
  let region := openUpperHalfBall (0 : SpatialIndex) patch.base radius
  let compact := closedBall patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  let measure := volume.restrict region
  let coefficient := coordinatePrincipal patch.regularityMetric
  let weight := drift ∘ patch.coordinates.parametrization
  let reg := regularizer ∘ patch.coordinates.parametrization
  let force := forcing ∘ patch.coordinates.parametrization
  let shift := gradientWithin (lift ∘ patch.coordinates.parametrization)
    (closedUpperHalfSpace (0 : SpatialIndex))
  have hopen : IsOpen region := isOpen_openUpperHalfBall 0 patch.base radius
  have hregion : MeasurableSet region := hopen.measurableSet
  have hsubset : region ⊆ compact := by
    intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point (0 : SpatialIndex)
    exact (show 0 < point (0 : SpatialIndex) from hpoint.2).le
  have hclosed : IsCompact compact := (isCompact_closedBall patch.base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous)
  have hnonempty : compact.Nonempty := by
    refine ⟨patch.base, mem_closedBall_self hradius.le, ?_⟩
    change 0 ≤ patch.base (0 : SpatialIndex)
    exact patch.base_normal.ge
  obtain ⟨hmetricSmooth, hmetricPositive⟩ := patch.regularityMetric_smooth_and_positive hradiusPatch.le
  have hmetric : ContinuousOn patch.regularityMetric compact :=
    fun point hpoint => ((hmetricSmooth point hpoint).continuousWithinAt).mono inter_subset_right
  have hinverseMetric : ContinuousOn (fun point => (patch.regularityMetric point)⁻¹) compact :=
    tensorInverse_continuousOn hmetric (fun point hpoint => (hmetricPositive point hpoint).det_pos.ne')
  have hcoefficientContinuous : ContinuousOn coefficient compact :=
    RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn hinverseMetric
  have hparametrization : ContinuousOn patch.coordinates.parametrization compact :=
    patch.coordinates.parametrization_smooth.continuousOn.mono (fun _ hpoint =>
      ⟨closedBall_subset_closedBall hradiusPatch.le hpoint.1, by
        rw [range_modelWithCornersEuclideanHalfSpace]
        exact hpoint.2⟩)
  have hweightContinuous : ContinuousOn weight compact := hdrift.comp_continuousOn hparametrization
  have hregContinuous : ContinuousOn reg compact := hregularizer.comp_continuousOn hparametrization
  have hforceContinuous : ContinuousOn force compact := hforcing.comp_continuousOn hparametrization
  have hliftWithin (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 1 (lift ∘ patch.coordinates.parametrization)
        (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    patch.scalar_contDiffWithinAt_of_contMDiff (by simp) lift (hlift.of_le (by simp))
      ⟨closedBall_subset_ball hradiusPatch hpoint.1, hpoint.2⟩
  have hshiftContinuous : ContinuousOn shift compact := by
    change ContinuousOn (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm
      (fderivWithin ℝ (lift ∘ patch.coordinates.parametrization)
        (closedUpperHalfSpace (0 : SpatialIndex)) point)) compact
    apply (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
    intro point hpoint
    exact ((hliftWithin point hpoint).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace 0) one_ne_zero hpoint.2).mono inter_subset_right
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
  obtain ⟨ellipticity, hellipticity, helliptic⟩ := Elliptic.exists_uniformlyElliptic_on_compact
    coefficient compact hclosed hnonempty hcoefficientContinuous
    (fun point hpoint => coordinatePrincipal_symmetric (hmetricPositive point hpoint))
    (fun point hpoint vector hvector => coordinatePrincipal_positive (hmetricPositive point hpoint) vector hvector)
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
    have htarget : region ⊆ patch.interiorCoordinateChart.chart.target :=
      fun point hpoint => patch.mem_interiorCoordinateChart_target hradiusPatch.le
        ⟨ball_subset_closedBall hpoint.1, hpoint.2⟩
    have hcoordinate : ContDiffOn ℝ 1 (scalar ∘ patch.coordinates.parametrization) region := by
      have h : ContDiffOn ℝ (⊤ : ℕ∞) (scalar ∘ patch.coordinates.parametrization)
          patch.coordinates.target :=
        (hscalar.comp_contMDiffOn patch.coordinates.parametrization_smooth).contDiffOn
      apply (h.of_le (by norm_num)).mono
      intro point hpoint
      refine ⟨closedBall_subset_closedBall hradiusPatch.le (ball_subset_closedBall hpoint.1), ?_⟩
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact (show 0 < point (0 : SpatialIndex) from hpoint.2).le
    have hpullvalue := hquasi.ae_eq_comp (EnergyGenerator.valueLp_ae data hcompact generator)
    have hlocalvalue := hvalue (generator : IntrinsicH1 data domain hcompact)
    rw [IntrinsicH1.valueMap_coe] at hlocalvalue
    have hscalarValue : (localGraph (generator : IntrinsicH1 data domain hcompact) 0 : SpatialPoint → ℝ)
        =ᵐ[measure] scalar ∘ patch.coordinates.parametrization := by
      filter_upwards [hlocalvalue, hpullvalue, ae_restrict_mem hregion] with point hlocal hglobal hpoint
      rw [hlocal]
      change EnergyGenerator.valueLp data hcompact generator (patch.coordinates.parametrization point) = _
      have hglobal' : EnergyGenerator.valueLp data hcompact generator (inverse point) = scalar (inverse point) := hglobal
      rwa [hinverseEq hpoint] at hglobal'
    have hpartials := coordinate_partials_eq_of_mem_W12 hopen
      (localGraph (generator : IntrinsicH1 data domain hcompact)) (hgraph _) _ hcoordinate hscalarValue
    have hgradient : (gradientMap (generator : IntrinsicH1 data domain hcompact) : SpatialPoint → SpatialPoint)
        =ᵐ[measure] gradient (scalar ∘ patch.coordinates.parametrization) := by
      filter_upwards [coordinateGradientMap_ae region (localGraph (generator : IntrinsicH1 data domain hcompact)),
        ae_all_iff.mpr hpartials] with point hvector hpartial
      change (coordinateGradientMap region
        (localGraph (generator : IntrinsicH1 data domain hcompact)) : SpatialPoint → SpatialPoint) point = _
      rw [hvector]
      ext direction
      exact (hpartial direction).trans (gradient_coordinate_apply _ _ direction).symm
    have hsource := hquasi.ae_eq_comp (IntrinsicH1.regularizedSource_coe_ae data hcompact
      drift regularizer forcing lift hdrift hregularizer hforcing hlift generator)
    apply Lp.ext
    filter_upwards [ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hdomination
      (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
        hdrift hregularizer hforcing hlift generator), hsource, hformula generator,
      hgradient, ae_restrict_mem hregion] with point hpull hsourceAt hlocal hgrad hpoint
    have hshiftAt : shift point = gradient (lift ∘ patch.coordinates.parametrization) point := by
      dsimp only [shift]
      unfold gradientWithin gradient
      rw [fderivWithin_of_mem_nhds
        (closedUpperHalfSpace_mem_nhds 0 (show 0 < point (0 : SpatialIndex) from hpoint.2))]
    have hnorm := patch.interiorCoordinateChart.gradientNorm_sq_eq_coordinate_inner_at data
      (fun other => scalar other + lift other) (htarget hpoint)
      ((hscalar.add hlift).mdifferentiableAt (by simp))
    simp only [boundarySource_gradient_pullback_add patch.interiorCoordinateChart scalar lift hscalar hlift
      (htarget hpoint)] at hnorm
    simp only [patch.interiorCoordinateChart_inverse] at hnorm
    have hinversePoint : patch.interiorCoordinateChart.chart.symm point =
        patch.coordinates.parametrization point :=
      congrFun patch.interiorCoordinateChart_inverse point
    rw [hinversePoint] at hnorm
    have hprincipalAt : coordinatePrincipal
        (patch.interiorCoordinateChart.metricInCoordinates data) point = coefficient point := by
      change Elliptic.matrixCLM ((patch.interiorCoordinateChart.metricInCoordinates data point)⁻¹) =
        Elliptic.matrixCLM ((patch.regularityMetric point)⁻¹)
      rw [patch.interiorCoordinateChart_metric (htarget hpoint)]
    rw [hprincipalAt] at hnorm
    change IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
      hdrift hregularizer hforcing hlift generator (inverse point) =
      (closure domain).indicator
        (EnergyGenerator.regularizedSourceFunction data hcompact drift regularizer forcing lift generator)
          (inverse point) at hsourceAt
    change pullback (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
      hdrift hregularizer hforcing hlift generator) point = localSource generator point
    rw [hpull, hsourceAt, hinverseEq hpoint, indicator_of_mem (hinside point hpoint), hlocal, hgrad, hshiftAt]
    change data.regularizedLaplacianSource (fun other => scalar other + lift other)
      drift regularizer forcing (patch.coordinates.parametrization point) = _
    unfold SmoothInitialData.regularizedLaplacianSource SmoothInitialData.regularizedGradientNorm
      RegularizedNorm.metricValue
    rw [hnorm]
    rfl
  exact ⟨localSource, hsourceContinuous, hequality, hformula⟩

end

end JSPPenrose.ManifoldMixedGraph
