module

public import JSPPenrose.ScalarSourceH1
public import JSPPenrose.ScalarEquationCoefficients

/-!
Smooth fixed data supply the compact coefficient bounds used by the source
H1 estimate. The constants are chosen from the geometry and coefficient
functions before the scalar solution and normalization scale.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem exists_common_coordinate_source_bound
    (compact : Set SpatialPoint) (hcompact : IsCompact compact)
    (coefficient : TensorField) (weight regularizer forcing : SpatialPoint → ℝ)
    (hcoefficient : ∀ point ∈ compact, ContDiffAt ℝ 1 coefficient point)
    (hweight : ∀ point ∈ compact, ContDiffAt ℝ 1 weight point)
    (hregularizer : ∀ point ∈ compact, ContDiffAt ℝ 1 regularizer point)
    (hforcing : ∀ point ∈ compact, ContDiffAt ℝ 1 forcing point) :
    ∃ bound ≥ (0 : ℝ), ∀ point ∈ compact,
      ‖Elliptic.matrixCLM (coefficient point)‖ ≤ bound ∧
      ‖fderiv ℝ coefficient point‖ ≤ bound ∧
      |weight point| ≤ bound ∧ ‖fderiv ℝ weight point‖ ≤ bound ∧
      |regularizer point| ≤ bound ∧ ‖fderiv ℝ regularizer point‖ ≤ bound ∧
      |forcing point| ≤ bound ∧ ‖fderiv ℝ forcing point‖ ≤ bound := by
  let control := fun point =>
    ‖Elliptic.matrixCLM (coefficient point)‖ + ‖fderiv ℝ coefficient point‖ +
      |weight point| + ‖fderiv ℝ weight point‖ + |regularizer point| +
      ‖fderiv ℝ regularizer point‖ + |forcing point| + ‖fderiv ℝ forcing point‖
  have hcontrol : ContinuousOn control compact := by
    intro point hpoint
    have hoperator : ContinuousAt (fun other => Elliptic.matrixCLM (coefficient other)) point :=
      RegularizedNorm.matrixOperatorMap.continuous.continuousAt.comp (hcoefficient point hpoint).continuousAt
    have hcoefficientDerivative := (hcoefficient point hpoint).continuousAt_fderiv (by norm_num)
    have hweightDerivative := (hweight point hpoint).continuousAt_fderiv (by norm_num)
    have hregularizerDerivative := (hregularizer point hpoint).continuousAt_fderiv (by norm_num)
    have hforcingDerivative := (hforcing point hpoint).continuousAt_fderiv (by norm_num)
    exact (((((((hoperator.norm.add hcoefficientDerivative.norm).add
      (hweight point hpoint).continuousAt.abs).add hweightDerivative.norm).add
      (hregularizer point hpoint).continuousAt.abs).add hregularizerDerivative.norm).add
      (hforcing point hpoint).continuousAt.abs).add hforcingDerivative.norm).continuousWithinAt
  obtain ⟨rawBound, hrawBound⟩ := hcompact.exists_bound_of_continuousOn hcontrol
  let bound := max 0 rawBound
  refine ⟨bound, le_max_left _ _, ?_⟩
  intro point hpoint
  have hraw : |control point| ≤ rawBound := by
    simpa only [Real.norm_eq_abs] using hrawBound point hpoint
  have hcontrolBound : control point ≤ bound :=
    (le_abs_self _).trans (hraw.trans (le_max_right _ _))
  dsimp only [control] at hcontrolBound
  have hn1 := norm_nonneg (Elliptic.matrixCLM (coefficient point))
  have hn2 := norm_nonneg (fderiv ℝ coefficient point)
  have hn3 := abs_nonneg (weight point)
  have hn4 := norm_nonneg (fderiv ℝ weight point)
  have hn5 := abs_nonneg (regularizer point)
  have hn6 := norm_nonneg (fderiv ℝ regularizer point)
  have hn7 := abs_nonneg (forcing point)
  have hn8 := norm_nonneg (fderiv ℝ forcing point)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only
    [hcontrolBound, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8]

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Smooth geometric data give the source-H1 estimate without separately
assuming coordinate coefficient regularity or numerical bounds. -/
theorem exists_uniform_source_gradient_L2_of_smooth_data
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (drift regularizer forcing : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hregularizerNonzero : ∀ point, regularizer point ≠ 0)
    (cutoff : SpatialPoint → ℝ) (hcutoff : ContDiff ℝ 2 cutoff)
    (hsupport : HasCompactSupport cutoff) (hnonempty : (tsupport cutoff).Nonempty)
    (htarget : tsupport cutoff ⊆ coordinateChart.chart.target)
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (hregionCutoff : ∀ point ∈ region, cutoff point = 1)
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (hballRegion : closedBall center radius ⊆ region) :
    ∃ constant ≥ (0 : ℝ), ∀ function : M → ℝ, ∀ scale bound : ℝ,
      0 ≤ bound → |scale| ≤ 1 → scale ≠ 0 →
      (∀ point ∈ tsupport cutoff,
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (coordinateChart.chart.symm point)) →
      (∀ point ∈ tsupport cutoff,
        -data.laplacian function (coordinateChart.chart.symm point) =
          data.regularizedLaplacianSource function drift (fun other => scale * regularizer other)
            (fun other => scale * forcing other) (coordinateChart.chart.symm point)) →
      (∀ point ∈ tsupport cutoff, |function (coordinateChart.chart.symm point)| ≤ bound) →
      MemLp (coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale)
        2 (volume.restrict (closedBall center radius)) ∧
      HasWeakGradOn (ball center radius)
        (coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale)
        (fun index => partialD index
          (coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale)) ∧
      ∀ index : SpatialIndex,
        ∃ hpartial : MemLp
            (partialD index (coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale))
            2 (volume.restrict (closedBall center radius)),
          ‖hpartial.toLp
              (partialD index (coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale))‖ ^ 2 ≤
            constant * (1 + bound) ^ 2 := by
  let compact := closedBall center radius
  have hcompact : IsCompact compact := isCompact_closedBall center radius
  have hcompactNonempty : compact.Nonempty := ⟨center, mem_closedBall_self hradius.le⟩
  have hregionSupport : region ⊆ tsupport cutoff := by
    intro point hpoint
    apply subset_tsupport cutoff
    change cutoff point ≠ 0
    rw [hregionCutoff point hpoint]
    exact one_ne_zero
  have hcompactTarget : compact ⊆ coordinateChart.chart.target :=
    hballRegion.trans (hregionSupport.trans htarget)
  let metric := coordinateChart.metricInCoordinates data
  let inverse := fun point => (metric point)⁻¹
  let density := fun point => Real.sqrt (metric point).det
  let weight := fun point => density point * drift (coordinateChart.chart.symm point)
  let reg := regularizer ∘ coordinateChart.chart.symm
  let force := fun point => density point * forcing (coordinateChart.chart.symm point)
  have hmetric (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffAt ℝ ∞ metric point :=
    coordinateChart.metricInCoordinates_contDiffAt data (hcompactTarget hpoint)
  have hmetricPositive (point : SpatialPoint) (hpoint : point ∈ compact) :
      (metric point).PosDef := coordinateChart.metricInCoordinates_posDef data (hcompactTarget hpoint)
  have hinverse (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffAt ℝ 1 inverse point :=
    (contDiffAt_tensor_inverse (hmetric point hpoint) (hmetricPositive point hpoint).det_pos.ne').of_le (by simp)
  have hdensity (point : SpatialPoint) (hpoint : point ∈ compact) : ContDiffAt ℝ 1 density point := by
    have hdet := contDiffAt_tensor_det (fun first second =>
      (tensorEntryMap first second).contDiff.contDiffAt.comp point (hmetric point hpoint))
    exact (hdet.sqrt (hmetricPositive point hpoint).det_pos.ne').of_le (by simp)
  have hweight (point : SpatialPoint) (hpoint : point ∈ compact) : ContDiffAt ℝ 1 weight point :=
    (hdensity point hpoint).mul ((coordinateChart.scalar_contDiffAt drift hdrift (hcompactTarget hpoint)).of_le (by simp))
  have hreg (point : SpatialPoint) (hpoint : point ∈ compact) : ContDiffAt ℝ 1 reg point :=
    (coordinateChart.scalar_contDiffAt regularizer hregularizer (hcompactTarget hpoint)).of_le (by simp)
  have hforce (point : SpatialPoint) (hpoint : point ∈ compact) : ContDiffAt ℝ 1 force point :=
    (hdensity point hpoint).mul ((coordinateChart.scalar_contDiffAt forcing hforcing (hcompactTarget hpoint)).of_le (by simp))
  obtain ⟨ellipticity, hellipticity, helliptic⟩ := coordinatePrincipal_uniformlyElliptic_on_compact
    metric compact hcompact hcompactNonempty hmetric hmetricPositive
  obtain ⟨coefficientBound, hcoefficientBound, hbounds⟩ := exists_common_coordinate_source_bound
    compact hcompact inverse weight reg force hinverse hweight hreg hforce
  apply coordinateChart.exists_uniform_source_gradient_L2_on_closedBall data drift regularizer forcing
    hdrift.continuous hregularizer.continuous hforcing.continuous cutoff hcutoff hsupport hnonempty htarget
    region hregion hregionCutoff center radius hradius hballRegion
    hinverse hweight hreg hforce
    (fun point _ => hregularizerNonzero (coordinateChart.chart.symm point))
    ellipticity coefficientBound hellipticity hcoefficientBound
    (fun point hpoint => helliptic.coercive point hpoint)
    (fun point hpoint => (hbounds point hpoint).1)
    (fun point hpoint => (hbounds point hpoint).2.1)
    (fun point hpoint => (hbounds point hpoint).2.2.1)
    (fun point hpoint => (hbounds point hpoint).2.2.2.1)
    (fun point hpoint => (hbounds point hpoint).2.2.2.2.1)
    (fun point hpoint => (hbounds point hpoint).2.2.2.2.2.1)
    (fun point hpoint => (hbounds point hpoint).2.2.2.2.2.2.2)

end SmoothCoordinateChart

namespace ScalarEquationCoefficients

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
  {endChart : AsymptoticEnd M} {data : SmoothInitialData M}

/-- The campaign's constructed coefficients satisfy the smooth-data source
estimate because their regularizer is everywhere positive. -/
theorem exists_uniform_source_gradient_L2
    (coefficients : ScalarEquationCoefficients endChart data)
    (coordinateChart : SmoothCoordinateChart M)
    (cutoff : SpatialPoint → ℝ) (hcutoff : ContDiff ℝ 2 cutoff)
    (hsupport : HasCompactSupport cutoff) (hnonempty : (tsupport cutoff).Nonempty)
    (htarget : tsupport cutoff ⊆ coordinateChart.chart.target)
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (hregionCutoff : ∀ point ∈ region, cutoff point = 1)
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (hballRegion : closedBall center radius ⊆ region) :
    ∃ constant ≥ (0 : ℝ), ∀ function : M → ℝ, ∀ scale bound : ℝ,
      0 ≤ bound → |scale| ≤ 1 → scale ≠ 0 →
      (∀ point ∈ tsupport cutoff,
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (coordinateChart.chart.symm point)) →
      (∀ point ∈ tsupport cutoff,
        -data.laplacian function (coordinateChart.chart.symm point) =
          data.regularizedLaplacianSource function coefficients.drift
            (fun other => scale * coefficients.regularizer other)
            (fun other => scale * coefficients.forcing other) (coordinateChart.chart.symm point)) →
      (∀ point ∈ tsupport cutoff, |function (coordinateChart.chart.symm point)| ≤ bound) →
      MemLp (coordinateChart.scaledCoordinateSource data function
          coefficients.drift coefficients.regularizer coefficients.forcing scale)
        2 (volume.restrict (closedBall center radius)) ∧
      HasWeakGradOn (ball center radius)
        (coordinateChart.scaledCoordinateSource data function
          coefficients.drift coefficients.regularizer coefficients.forcing scale)
        (fun index => partialD index
          (coordinateChart.scaledCoordinateSource data function
            coefficients.drift coefficients.regularizer coefficients.forcing scale)) ∧
      ∀ index : SpatialIndex,
        ∃ hpartial : MemLp
            (partialD index (coordinateChart.scaledCoordinateSource data function
              coefficients.drift coefficients.regularizer coefficients.forcing scale))
            2 (volume.restrict (closedBall center radius)),
          ‖hpartial.toLp
              (partialD index (coordinateChart.scaledCoordinateSource data function
                coefficients.drift coefficients.regularizer coefficients.forcing scale))‖ ^ 2 ≤
            constant * (1 + bound) ^ 2 :=
  coordinateChart.exists_uniform_source_gradient_L2_of_smooth_data data
    coefficients.drift coefficients.regularizer coefficients.forcing coefficients.drift_smooth
    coefficients.regularizer_smooth coefficients.forcing_smooth
    (fun point => (coefficients.regularizer_pos point).ne')
    cutoff hcutoff hsupport hnonempty htarget region hregion hregionCutoff center radius hradius hballRegion

end ScalarEquationCoefficients

end

end JSPPenrose
