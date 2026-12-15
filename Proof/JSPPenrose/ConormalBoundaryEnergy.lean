module

public import JSPPenrose.ConormalBoundaryMeasure
public import JSPPenrose.BoundaryCoordinateGradientEnergy
public import JSPPenrose.SourceEvenExtensionH1

/-!
The actual pullback of a smooth scalar by a supplied conormal shear has
one-sided H1 bounds controlled by its original intrinsic energy.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ConormalBoundaryPatch

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace Matrix.Norms.Elementwise
open JSPPenrose.NeumannReflection JSPPenrose.ManifoldMixedGraph
open EllipticPdes.Sobolev EllipticPdes.Embedding

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance conormalBoundaryEnergyMeasurableSpace : MeasurableSpace M := borel M
local instance conormalBoundaryEnergyBorelSpace : BorelSpace M := ⟨rfl⟩

theorem scalar_contDiffOn_closedHalfBall (patch : ConormalBoundaryPatch M)
    {radius : ℝ} (hradius : radius ≤ patch.outerRadius) (scalar : M → ℝ)
    (hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar) :
    ContDiffOn ℝ 1 (scalar ∘ patch.coordinates.parametrization)
      (closedBall patch.base radius ∩ {point : SpatialPoint | 0 ≤ point 0}) := by
  have hsource : closedBall patch.base radius ∩ range (𝓡∂ 3) ⊆ patch.change.source :=
    fun point hpoint => patch.closedBall_subset_source (closedBall_subset_closedBall hradius hpoint.1)
  have hforward : ContMDiffOn 𝓘(ℝ, SpatialPoint) 𝓘(ℝ, SpatialPoint) ∞ patch.change
      (closedBall patch.base radius ∩ range (𝓡∂ 3)) := patch.forward_smooth.contMDiffOn.mono hsource
  have hparam := (contMDiffOn_extChartAt_symm (I := 𝓡∂ 3) (n := ∞) patch.center.val).comp hforward
    (fun point hpoint => patch.maps_halfSpace ⟨hsource hpoint, hpoint.2⟩)
  have h := (hscalar.comp_contMDiffOn hparam).contDiffOn.of_le
    (by norm_num : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))
  simpa only [coordinates, Function.comp_def, range_modelWithCornersEuclideanHalfSpace] using h

theorem exists_uniform_gradient_comparison (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    {radius : ℝ} (hradius : 0 ≤ radius) (houter : radius ≤ patch.outerRadius) :
    ∃ constant > (0 : ℝ), ∀ scalar : M → ℝ,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar →
      ∀ point ∈ closedBall patch.base radius ∩ upperHalfSpace (0 : SpatialIndex),
        ‖gradient (scalar ∘ patch.coordinates.parametrization) point‖ ^ 2 ≤
          constant * data.tangentNorm (patch.coordinates.parametrization point)
            (data.gradient scalar (patch.coordinates.parametrization point)) ^ 2 := by
  let metric := BoundaryShear.pulledBackMetric 0 patch.coefficient
    (BoundaryPoint.metricInBoundaryCoordinates patch.center data)
  let compact := closedBall patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  have hcompact : IsCompact compact := (isCompact_closedBall patch.base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hnonempty : compact.Nonempty := ⟨patch.base, mem_closedBall_self hradius, patch.base_normal.ge⟩
  have hsource (point : SpatialPoint) (hpoint : point ∈ compact) : point ∈ patch.change.source :=
    patch.closedBall_subset_source (closedBall_subset_closedBall houter hpoint.1)
  have hregular (point : SpatialPoint) (hpoint : point ∈ compact) : ContDiffAt ℝ ∞ patch.coefficient point :=
    (patch.coefficient_smooth point (hsource point hpoint)).contDiffAt
      (patch.change.open_source.mem_nhds (hsource point hpoint))
  have htarget (point : SpatialPoint) (hpoint : point ∈ compact) :
      BoundaryShear.shearMap 0 patch.coefficient point ∈ (extChartAt (𝓡∂ 3) patch.center.val).target := by
    rw [← patch.formula]
    apply patch.maps_halfSpace
    refine ⟨hsource point hpoint, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hpoint.2
  have hmetric : ContinuousOn metric compact := by
    intro point hpoint
    have h := BoundaryPoint.pulledBackBoundaryMetric_contDiffWithinAt patch.center data
      patch.coefficient patch.coefficient_normal (hregular point hpoint) (htarget point hpoint)
    apply h.continuousWithinAt.mono
    intro other hother
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hother.2
  have hpositive (point : SpatialPoint) (hpoint : point ∈ compact) : (metric point).PosDef :=
    BoundaryPoint.pulledBackBoundaryMetric_posDef patch.center data patch.coefficient (htarget point hpoint)
      (BoundaryShear.shearDerivative_injective_of_chart patch.coefficient patch.change patch.formula
        patch.forward_smooth patch.inverse_smooth (hsource point hpoint)
        ((hregular point hpoint).differentiableAt (by simp)))
  have hinverse : ContinuousOn (fun point => (metric point)⁻¹) compact :=
    tensorInverse_continuousOn hmetric (fun point hpoint => (hpositive point hpoint).det_pos.ne')
  have hprincipal : ContinuousOn (coordinatePrincipal metric) compact :=
    RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn hinverse
  obtain ⟨ellipticity, hellipticity, hcoercive⟩ := Elliptic.exists_uniformlyElliptic_on_compact
    (coordinatePrincipal metric) compact hcompact hnonempty hprincipal
    (fun point hpoint => coordinatePrincipal_symmetric (hpositive point hpoint))
    (fun point hpoint vector hvector => coordinatePrincipal_positive (hpositive point hpoint) vector hvector)
  refine ⟨ellipticity⁻¹, inv_pos.mpr hellipticity, ?_⟩
  intro scalar hscalar point hpoint
  have hp : point ∈ compact := ⟨hpoint.1, (show 0 < point 0 from hpoint.2).le⟩
  let chart := (interiorSmoothCoordinateChart patch.center.val).changeCoordinates
    patch.change patch.forward_smooth patch.inverse_smooth
  have hchartTarget : point ∈ chart.chart.target := by
    refine ⟨hsource point hp, ?_⟩
    apply BoundaryPoint.mem_interior_target patch.center
    · change patch.change point ∈ (extChartAt (𝓡∂ 3) patch.center.val).target
      rw [patch.formula]
      exact htarget point hp
    · rw [interior_range_modelWithCornersEuclideanHalfSpace]
      change 0 < patch.change point 0
      rw [patch.change_normal]
      exact hpoint.2
  have hinverseFormula : (chart.chart.symm : SpatialPoint → M) = patch.coordinates.parametrization := rfl
  have hmetricFormula : chart.metricInCoordinates data point = metric point :=
    BoundaryPoint.shearedInterior_metric patch.center data patch.coefficient patch.change patch.formula
      patch.forward_smooth patch.inverse_smooth hchartTarget ((hregular point hp).differentiableAt (by simp))
  have h := chart.coordinate_gradient_square_le_of_ellipticity data scalar
    (hscalar.mdifferentiableAt (by simp)) hchartTarget hellipticity (by
      intro vector
      have hbound := hcoercive.coercive point hp vector
      unfold coordinatePrincipal
      rw [hmetricFormula]
      exact hbound)
  change ‖gradient (scalar ∘ (chart.chart.symm : SpatialPoint → M)) point‖ ^ 2 ≤ _
  exact h

theorem exists_coordinate_H1_bound (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    {radius : ℝ} (hradius : 0 < radius) (houter : radius ≤ patch.outerRadius)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : ∀ point ∈ openUpperHalfBall (0 : SpatialIndex) patch.base radius,
      inverse point = patch.coordinates.parametrization point)
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)) ≤
      measureBound • data.volume) :
    ∃ constant ≥ (0 : ℝ), ∀ scalar : M → ℝ,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar → HasCompactSupport scalar →
      (∫ point in openUpperHalfBall (0 : SpatialIndex) patch.base radius,
          scalar (patch.coordinates.parametrization point) ^ 2) +
        (∫ point in openUpperHalfBall (0 : SpatialIndex) patch.base radius,
          ‖gradient (scalar ∘ patch.coordinates.parametrization) point‖ ^ 2) ≤
          constant * data.scalarH1Energy scalar := by
  obtain ⟨gradientBound, hgradientBound, hcomparison⟩ :=
    patch.exists_uniform_gradient_comparison data hradius.le houter
  refine ⟨measureBound.toReal * (1 + gradientBound),
    mul_nonneg ENNReal.toReal_nonneg (by linarith), ?_⟩
  intro scalar hscalar hsupport
  let region := openUpperHalfBall (0 : SpatialIndex) patch.base radius
  have hregion : MeasurableSet region := (isOpen_openUpperHalfBall (0 : SpatialIndex) patch.base radius).measurableSet
  have hbaseRange : patch.base ∈ range (𝓡∂ 3) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact patch.base_normal.ge
  have hunique : UniqueDiffOn ℝ (closedBall patch.base radius ∩ {point : SpatialPoint | 0 ≤ point 0}) := by
    simpa only [range_modelWithCornersEuclideanHalfSpace] using
      uniqueDiffOn_closedBall_inter_halfSpace hbaseRange hradius
  obtain ⟨hvalue, hpartial⟩ := memLp_partialD_on_upperHalfBall_of_contDiffOn
    (0 : SpatialIndex) patch.base radius hunique (patch.scalar_contDiffOn_closedHalfBall houter scalar hscalar)
  have hgradientIntegral : IntegrableOn (fun point => ‖gradient (scalar ∘ patch.coordinates.parametrization) point‖ ^ 2)
      region volume := by
    have hequal : (fun point => ‖gradient (scalar ∘ patch.coordinates.parametrization) point‖ ^ 2) =
        fun point => ∑ direction : SpatialIndex, partialD direction (scalar ∘ patch.coordinates.parametrization) point ^ 2 := by
      funext point
      rw [EuclideanSpace.real_norm_sq_eq]
      apply Finset.sum_congr rfl
      intro direction _
      have h := gradient_coordinate_apply (scalar ∘ patch.coordinates.parametrization) point direction
      change gradient (scalar ∘ patch.coordinates.parametrization) point direction =
        partialD direction (scalar ∘ patch.coordinates.parametrization) point at h
      rw [h]
    rw [hequal]
    exact integrable_finsetSum Finset.univ (fun direction _ => (hpartial direction).integrable_sq)
  have hintrinsic : Integrable (fun point => data.tangentNorm point (data.gradient scalar point) ^ 2) data.volume :=
    data.gradient_square_integrable scalar hscalar hsupport
  have henergy := data.scalarH1Density_integrable scalar hscalar hsupport
  have hvalueEnergy : (∫ point, scalar point ^ 2 ∂data.volume) ≤ data.scalarH1Energy scalar := by
    let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
    have hvalueOriginal : MemLp scalar 2 data.volume := hscalar.continuous.memLp_of_hasCompactSupport hsupport
    apply integral_mono hvalueOriginal.integrable_sq henergy
    intro point
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hgradientEnergy : (∫ point, data.tangentNorm point (data.gradient scalar point) ^ 2 ∂data.volume) ≤
      data.scalarH1Energy scalar := by
    apply integral_mono hintrinsic henergy
    intro point
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hscaled := hintrinsic.smul_measure hmeasureBound
  have hmapped := hscaled.mono_measure hdomination
  have hpullback : Integrable (fun point => data.tangentNorm (inverse point)
      (data.gradient scalar (inverse point)) ^ 2) (volume.restrict region) := by
    simpa only [Function.comp_def] using hmapped.comp_measurable hinverse
  have hmapIntegral : (∫ point in region, data.tangentNorm (inverse point)
      (data.gradient scalar (inverse point)) ^ 2) ≤
      measureBound.toReal * ∫ point, data.tangentNorm point (data.gradient scalar point) ^ 2 ∂data.volume := by
    calc
      _ = ∫ point, data.tangentNorm point (data.gradient scalar point) ^ 2
          ∂Measure.map inverse (volume.restrict region) :=
        (integral_map hinverse.aemeasurable hmapped.aestronglyMeasurable).symm
      _ ≤ ∫ point, data.tangentNorm point (data.gradient scalar point) ^ 2 ∂measureBound • data.volume :=
        integral_mono_measure hdomination (Eventually.of_forall fun _ => sq_nonneg _) hscaled
      _ = _ := by rw [integral_smul_measure]; rfl
  have hgradientEstimate : (∫ point in region, ‖gradient (scalar ∘ patch.coordinates.parametrization) point‖ ^ 2) ≤
      gradientBound * measureBound.toReal * data.scalarH1Energy scalar := by
    calc
      _ ≤ ∫ point in region, gradientBound * data.tangentNorm (inverse point)
          (data.gradient scalar (inverse point)) ^ 2 := by
        apply integral_mono_ae hgradientIntegral (hpullback.const_mul gradientBound)
        filter_upwards [ae_restrict_mem hregion] with point hpoint
        rw [hinverseEq point hpoint]
        exact hcomparison scalar hscalar point ⟨ball_subset_closedBall hpoint.1, hpoint.2⟩
      _ = gradientBound * ∫ point in region, data.tangentNorm (inverse point)
          (data.gradient scalar (inverse point)) ^ 2 := integral_const_mul _ _
      _ ≤ gradientBound * (measureBound.toReal * ∫ point,
          data.tangentNorm point (data.gradient scalar point) ^ 2 ∂data.volume) :=
        mul_le_mul_of_nonneg_left hmapIntegral hgradientBound.le
      _ ≤ gradientBound * (measureBound.toReal * data.scalarH1Energy scalar) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgradientEnergy ENNReal.toReal_nonneg) hgradientBound.le
      _ = _ := by ring
  have hvalueEstimate : (∫ point in region, scalar (patch.coordinates.parametrization point) ^ 2) ≤
      measureBound.toReal * data.scalarH1Energy scalar := by
    let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
    have hvalueOriginal : MemLp scalar 2 data.volume := hscalar.continuous.memLp_of_hasCompactSupport hsupport
    have hscaledValue := hvalueOriginal.integrable_sq.smul_measure hmeasureBound
    have hmappedValue := hscaledValue.mono_measure hdomination
    calc
      _ = ∫ point in region, scalar (inverse point) ^ 2 := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hregion] with point hpoint
        rw [hinverseEq point hpoint]
      _ = ∫ point, scalar point ^ 2 ∂Measure.map inverse (volume.restrict region) :=
        (integral_map hinverse.aemeasurable hmappedValue.aestronglyMeasurable).symm
      _ ≤ ∫ point, scalar point ^ 2 ∂measureBound • data.volume :=
        integral_mono_measure hdomination (Eventually.of_forall fun _ => sq_nonneg _) hscaledValue
      _ = measureBound.toReal * ∫ point, scalar point ^ 2 ∂data.volume := by rw [integral_smul_measure]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left hvalueEnergy ENNReal.toReal_nonneg
  exact (add_le_add hvalueEstimate hgradientEstimate).trans_eq (by ring)

end

end JSPPenrose.ConormalBoundaryPatch
