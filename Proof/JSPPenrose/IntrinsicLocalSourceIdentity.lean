module

public import JSPPenrose.IntrinsicH1CoordinatePartials
public import JSPPenrose.IntrinsicScalarSource
public import JSPPenrose.MetricSourceNormalization
public import JSPPenrose.CoordinateWeakSourceH1
public import EllipticPdes.Sobolev.GraphEuclidean

/-!
The actual completed intrinsic source in an interior coordinate ball.
The coordinate graph has the weak derivative and value properties supplied
by IntrinsicH1LocalCoordinates. Coefficient bounds are derived on the fixed
closed ball. Both source maps are continuous, and their equality is proved
first on smooth generators and then on the intrinsic completion.

The ball is required to pull back into the closure of the generator domain.
This is a geometric localization hypothesis. No completed-source identity
or completed-gradient identity is assumed.

The first estimate adapts weightedMetricValueL2_lipschitzWith from the
project's MetricRegularizedSourceL2 to the zero-regularizer estimate proved
in MetricSourceNormalization. The graph assembly reuses the attributed
EllipticPdes.H1Graph equivalence and its representative lemma.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev

namespace JSPPenrose.RegularizedNorm

theorem weightedMetricValueL2_lipschitzWith_all_regularizers
    {X : Type*} [MeasurableSpace X] {measure : Measure X}
    (coefficient : X → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : AEStronglyMeasurable coefficient measure)
    (ellipticity coefficientBound : ℝ) (hellipticity : 0 < ellipticity)
    (hcoefficientNonnegative : 0 ≤ coefficientBound)
    (hcoefficientBound : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ coefficientBound)
    (hcoercive : ∀ᵐ point ∂measure, ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤ ⟪coefficient point vector, vector⟫)
    (weight : X → ℝ) (hweight : AEStronglyMeasurable weight measure)
    (weightBound : ℝ) (hweightNonnegative : 0 ≤ weightBound)
    (hweightBound : ∀ᵐ point ∂measure, |weight point| ≤ weightBound)
    (regularizer forcing : Lp ℝ 2 measure) :
    LipschitzWith (Real.toNNReal (weightBound * (coefficientBound / Real.sqrt ellipticity)))
      (weightedMetricValueL2 coefficient hcoefficient coefficientBound hcoefficientNonnegative
        hcoefficientBound weight hweight weightBound hweightBound regularizer forcing) := by
  have hconstant : 0 ≤ weightBound * (coefficientBound / Real.sqrt ellipticity) :=
    mul_nonneg hweightNonnegative (div_nonneg hcoefficientNonnegative (Real.sqrt_nonneg _))
  apply LipschitzWith.of_dist_le_mul
  intro first second
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hconstant]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [weightedMetricValueL2_coeFn coefficient hcoefficient coefficientBound
      hcoefficientNonnegative hcoefficientBound weight hweight weightBound hweightBound
      regularizer forcing first,
    weightedMetricValueL2_coeFn coefficient hcoefficient coefficientBound
      hcoefficientNonnegative hcoefficientBound weight hweight weightBound hweightBound
      regularizer forcing second,
    Lp.coeFn_sub (weightedMetricValueL2 coefficient hcoefficient coefficientBound
      hcoefficientNonnegative hcoefficientBound weight hweight weightBound hweightBound
      regularizer forcing first)
      (weightedMetricValueL2 coefficient hcoefficient coefficientBound
        hcoefficientNonnegative hcoefficientBound weight hweight weightBound hweightBound
        regularizer forcing second),
    Lp.coeFn_sub first second, hcoefficientBound, hcoercive, hweightBound]
      with point hfirst hsecond hsub hvector hnorm hpositive hweightAt
  simp only [Pi.sub_apply] at hsub hvector
  rw [hsub, hfirst, hsecond, hvector, Real.norm_eq_abs]
  have hmetric := (metricValue_lipschitzWith (coefficient point) (regularizer point)
    ellipticity coefficientBound hellipticity hcoefficientNonnegative hpositive hnorm).dist_le_mul
      (first point) (second point)
  rw [Real.dist_eq, dist_eq_norm,
    Real.coe_toNNReal _ (div_nonneg hcoefficientNonnegative (Real.sqrt_nonneg _))] at hmetric
  have hfactor : weight point * metricValue (coefficient point) (first point) (regularizer point) +
      forcing point - (weight point * metricValue (coefficient point) (second point) (regularizer point) +
        forcing point) = weight point *
          (metricValue (coefficient point) (first point) (regularizer point) -
            metricValue (coefficient point) (second point) (regularizer point)) := by ring
  rw [hfactor, abs_mul]
  exact (mul_le_mul hweightAt hmetric (abs_nonneg _) hweightNonnegative).trans_eq (by ring)

end JSPPenrose.RegularizedNorm

namespace JSPPenrose.ManifoldMixedGraph

def coordinateGradientMap (region : Set SpatialPoint) :
    H1amb region →L[ℝ] Lp SpatialPoint 2 (volume.restrict region) :=
  EllipticPdes.H1Graph.gradL.comp
    (EllipticPdes.H1Graph.h1Equiv region).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem coordinateGradientMap_ae (region : Set SpatialPoint) (graph : H1amb region) :
    (coordinateGradientMap region graph : SpatialPoint → SpatialPoint) =ᵐ[volume.restrict region]
      fun point => WithLp.toLp 2 (fun direction : SpatialIndex => graph direction.succ point) := by
  change (EllipticPdes.H1Graph.piLpLpₗ (volume.restrict region)
      (WithLp.toLp 2 (fun direction : SpatialIndex => graph direction.succ)) :
        SpatialPoint → SpatialPoint) =ᵐ[volume.restrict region] _
  exact EllipticPdes.H1Graph.coeFn_piLpLpₗ _ _

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance localSourceIdentityMeasurableSpace : MeasurableSpace M := borel M
local instance localSourceIdentityBorelSpace : BorelSpace M := ⟨rfl⟩

private theorem gradient_pullback_add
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

theorem IntrinsicH1.exists_local_regularized_source_identity
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M) (base : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall base radius ⊆ chart.chart.target)
    (hinside : ∀ point ∈ ball base radius, chart.chart.symm point ∈ closure domain)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (ball base radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (ball base radius)) ≤ measureBound • data.volume)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball base radius))
    (hgraph : ∀ function, localGraph function ∈ W12 (ball base radius))
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)]
        (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift) :
    ∃ localSource : IntrinsicH1 data domain hcompact → L2D (ball base radius),
      Continuous localSource ∧
      (∀ function, ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination
          (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
            hdrift hregularizer hforcing hlift function) = localSource function) ∧
      ∀ function, (localSource function : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball base radius)] fun point =>
          drift (chart.chart.symm point) * RegularizedNorm.metricValue
            (coordinatePrincipal (chart.metricInCoordinates data) point)
            (coordinateGradientMap (ball base radius) (localGraph function) point +
              gradient (lift ∘ chart.chart.symm) point)
            (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point) := by
  let region := ball base radius
  let compact := closedBall base radius
  let measure := volume.restrict region
  have hregion : MeasurableSet region := isOpen_ball.measurableSet
  have hsubset : region ⊆ compact := ball_subset_closedBall
  have hclosed : IsCompact compact := isCompact_closedBall base radius
  have hnonempty : compact.Nonempty := ⟨base, mem_closedBall_self hradius.le⟩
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
    have hcoordinate : ContDiffOn ℝ 1 (scalar ∘ chart.chart.symm) region := by
      intro point hpoint
      exact ((chart.scalar_contDiffAt scalar hscalar (htarget (hsubset hpoint))).of_le
        (by norm_num : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))).contDiffWithinAt
    have hpullvalue := hquasi.ae_eq_comp (EnergyGenerator.valueLp_ae data hcompact generator)
    have hlocalvalue := hvalue (generator : IntrinsicH1 data domain hcompact)
    rw [IntrinsicH1.valueMap_coe] at hlocalvalue
    have hscalarValue : (localGraph (generator : IntrinsicH1 data domain hcompact) 0 : SpatialPoint → ℝ)
        =ᵐ[measure] scalar ∘ chart.chart.symm := by
      filter_upwards [hlocalvalue, hpullvalue, ae_restrict_mem hregion] with point hlocal hglobal hpoint
      rw [hlocal]
      change EnergyGenerator.valueLp data hcompact generator (chart.chart.symm point) = _
      have hglobal' : EnergyGenerator.valueLp data hcompact generator (inverse point) =
          scalar (inverse point) := hglobal
      rwa [hinverseEq hpoint] at hglobal'
    have hpartials := coordinate_partials_eq_of_mem_W12 isOpen_ball
      (localGraph (generator : IntrinsicH1 data domain hcompact)) (hgraph _) _ hcoordinate hscalarValue
    have hgradient : (gradientMap (generator : IntrinsicH1 data domain hcompact) :
        SpatialPoint → SpatialPoint) =ᵐ[measure] gradient (scalar ∘ chart.chart.symm) := by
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
    change IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
      hdrift hregularizer hforcing hlift generator (inverse point) =
      (closure domain).indicator
        (EnergyGenerator.regularizedSourceFunction data hcompact drift regularizer forcing lift generator)
          (inverse point) at hsourceAt
    change pullback (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
      hdrift hregularizer hforcing hlift generator) point = localSource generator point
    rw [hpull, hsourceAt, hinverseEq hpoint, indicator_of_mem (hinside point hpoint), hlocal, hgrad]
    change data.regularizedLaplacianSource (fun other => scalar other + lift other)
      drift regularizer forcing (chart.chart.symm point) = _
    unfold SmoothInitialData.regularizedLaplacianSource SmoothInitialData.regularizedGradientNorm
      RegularizedNorm.metricValue
    rw [chart.gradientNorm_sq_eq_coordinate_inner_at data (fun other => scalar other + lift other)
      (htarget (hsubset hpoint)) ((hscalar.add hlift).mdifferentiableAt (by simp)),
      gradient_pullback_add chart scalar lift hscalar hlift (htarget (hsubset hpoint))]
    rfl
  exact ⟨localSource, hsourceContinuous, hequality, hformula⟩

theorem IntrinsicH1.exists_local_homogeneous_source_identity
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M) (base : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall base radius ⊆ chart.chart.target)
    (hinside : ∀ point ∈ ball base radius, chart.chart.symm point ∈ closure domain)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (ball base radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (ball base radius)) ≤ measureBound • data.volume)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball base radius))
    (hgraph : ∀ function, localGraph function ∈ W12 (ball base radius))
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)]
        (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
    (drift : M → ℝ) (hdrift : Continuous drift) :
    ∃ localSource : IntrinsicH1 data domain hcompact → L2D (ball base radius),
      Continuous localSource ∧
      (∀ function, ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination
          (IntrinsicH1.homogeneousSource data hcompact drift hdrift function) = localSource function) ∧
      ∀ function, (localSource function : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball base radius)] fun point =>
          drift (chart.chart.symm point) * RegularizedNorm.metricValue
            (coordinatePrincipal (chart.metricInCoordinates data) point)
            (coordinateGradientMap (ball base radius) (localGraph function) point) 0 := by
  obtain ⟨localSource, hcontinuous, hequal, hformula⟩ :=
    IntrinsicH1.exists_local_regularized_source_identity data hcompact chart base radius hradius
      htarget hinside inverse hinverse hinverseEq measureBound hmeasureBound hdomination
      localGraph hgraph hvalue drift (fun _ => 0) (fun _ => 0) (fun _ => 0)
      hdrift continuous_const continuous_const contMDiff_const
  refine ⟨localSource, hcontinuous, hequal, ?_⟩
  intro function
  simpa only [Function.comp_def, gradient_const, gradient_fun_const, add_zero] using hformula function

end JSPPenrose.ManifoldMixedGraph
