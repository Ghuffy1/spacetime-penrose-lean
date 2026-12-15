module

public import JSPPenrose.CoordinateJangFlux
public import JSPPenrose.JangFluxRealization
public import JSPPenrose.LocalCoordinateVolumeDensity
public import JSPPenrose.LocalCoordinateIntegral

/-!
The actual smooth inverse metric and metric volume density satisfy the
nonlinear flux hypotheses on compact coordinate balls. The constants
are chosen from the chart before the weak scalar is supplied.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def jangCoordinateFlux (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (viscosity : ℝ) (point vector : SpatialPoint) : SpatialPoint :=
  Jang.weightedViscousCoefficientFlux (chart.volumeDensity data point)
    (coordinatePrincipal (chart.metricInCoordinates data) point) viscosity vector

theorem inverseMetric_contDiffAt (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    ContDiffAt ℝ ∞ (coordinatePrincipal (chart.metricInCoordinates data)) point := by
  have h := contDiffAt_tensor_inverse (chart.metricInCoordinates_contDiffAt data hpoint)
    (chart.metricInCoordinates_posDef data hpoint).det_pos.ne'
  exact RegularizedNorm.matrixOperatorMap.contDiff.contDiffAt.comp point h

private theorem exists_compact_lipschitz_constant
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (function : SpatialPoint → F) (region : Set SpatialPoint)
    (hcompact : IsCompact region) (hconvex : Convex ℝ region)
    (hsmooth : ∀ point ∈ region, ContDiffAt ℝ ∞ function point) :
    ∃ constant ≥ (0 : ℝ), ∀ first ∈ region, ∀ second ∈ region,
      ‖function first - function second‖ ≤ constant * ‖first - second‖ := by
  have hcontinuous : ContinuousOn (fderiv ℝ function) region :=
    fun point hpoint => ((hsmooth point hpoint).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨rawBound, hbound⟩ := hcompact.exists_bound_of_continuousOn hcontinuous
  let constant := max rawBound 0
  have hnorm (point : SpatialPoint) (hpoint : point ∈ region) :
      ‖fderiv ℝ function point‖ ≤ constant := (hbound point hpoint).trans (le_max_left _ _)
  refine ⟨constant, le_max_right _ _, fun first hfirst second hsecond => ?_⟩
  exact hconvex.norm_image_sub_le_of_norm_fderiv_le
    (fun point hpoint => (hsmooth point hpoint).differentiableAt (by simp))
    hnorm hsecond hfirst

theorem exists_jangCoordinateFlux_bounds (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall center radius ⊆ chart.chart.target) (viscosity : ℝ)
    (hviscosity : 0 ≤ viscosity) :
    ∃ ellipticity > (0 : ℝ), ∃ densityLower > (0 : ℝ), ∃ spatialConstant ≥ (0 : ℝ),
      (∀ point ∈ closedBall center radius, ∀ first second : SpatialPoint,
        densityLower * viscosity * ellipticity * ‖first - second‖ ^ 2 ≤
          inner ℝ (chart.jangCoordinateFlux data viscosity point first -
            chart.jangCoordinateFlux data viscosity point second) (first - second)) ∧
      (∀ first ∈ closedBall center radius, ∀ second ∈ closedBall center radius,
        ∀ vector : SpatialPoint,
          ‖chart.jangCoordinateFlux data viscosity first vector -
            chart.jangCoordinateFlux data viscosity second vector‖ ≤
              spatialConstant * ‖first - second‖ * ‖vector‖) := by
  let region := closedBall center radius
  let coefficient := coordinatePrincipal (chart.metricInCoordinates data)
  let density := chart.volumeDensity data
  have hcompact : IsCompact region := isCompact_closedBall _ _
  have hnonempty : region.Nonempty := ⟨center, mem_closedBall_self hradius.le⟩
  have hconvex : Convex ℝ region := convex_closedBall center radius
  have hcoefficientSmooth : ∀ point ∈ region, ContDiffAt ℝ ∞ coefficient point :=
    fun point hpoint => chart.inverseMetric_contDiffAt data (htarget hpoint)
  have hdensitySmooth : ∀ point ∈ region, ContDiffAt ℝ ∞ density point :=
    fun point hpoint => chart.volumeDensity_contDiffAt data (htarget hpoint)
  obtain ⟨ellipticity, hellipticity, hcoercive⟩ :=
    chart.principal_uniformlyElliptic_on_compact data region hcompact hnonempty htarget
  obtain ⟨minimum, hminimum, hdensityMinimum⟩ := hcompact.exists_isMinOn hnonempty
    (fun point hpoint => (hdensitySmooth point hpoint).continuousAt.continuousWithinAt)
  have hminimumPositive : 0 < density minimum := chart.volumeDensity_pos data (htarget hminimum)
  obtain ⟨rawCoefficientBound, hcoefficientBound⟩ := hcompact.exists_bound_of_continuousOn
    (fun point hpoint => (hcoefficientSmooth point hpoint).continuousAt.continuousWithinAt)
  obtain ⟨rawDensityBound, hdensityBound⟩ := hcompact.exists_bound_of_continuousOn
    (fun point hpoint => (hdensitySmooth point hpoint).continuousAt.continuousWithinAt)
  let coefficientBound := max rawCoefficientBound 0
  let densityBound := max rawDensityBound 0
  have hcoefficientNorm (point : SpatialPoint) (hpoint : point ∈ region) :
      ‖coefficient point‖ ≤ coefficientBound := (hcoefficientBound point hpoint).trans (le_max_left _ _)
  have hdensityNorm (point : SpatialPoint) (hpoint : point ∈ region) :
      |density point| ≤ densityBound := by
    have hnorm : |density point| ≤ rawDensityBound := by
      simpa only [Real.norm_eq_abs] using hdensityBound point hpoint
    exact hnorm.trans (le_max_left _ _)
  obtain ⟨coefficientLip, hcoefficientLip, hcoefficientDifference⟩ :=
    exists_compact_lipschitz_constant coefficient region hcompact hconvex hcoefficientSmooth
  obtain ⟨densityLip, hdensityLip, hdensityDifference⟩ :=
    exists_compact_lipschitz_constant density region hcompact hconvex hdensitySmooth
  let spatialConstant := densityBound * (1 + coefficientBound / ellipticity + |viscosity|) * coefficientLip +
    densityLip * (1 + |viscosity|) * coefficientBound
  have hspatialNonnegative : 0 ≤ spatialConstant := by
    dsimp only [spatialConstant, coefficientBound, densityBound]
    positivity
  refine ⟨ellipticity, hellipticity, density minimum, hminimumPositive,
    spatialConstant, hspatialNonnegative, ?_, ?_⟩
  · intro point hpoint first second
    have h := Jang.weightedViscousCoefficientFlux_monotone (density point)
      (chart.volumeDensity_nonneg data point) (coefficient point)
      (coordinatePrincipal_symmetric (chart.metricInCoordinates_posDef data (htarget hpoint)))
      ellipticity hellipticity (hcoercive.coercive point hpoint) viscosity hviscosity first second
    have hlower := mul_le_mul_of_nonneg_right (hdensityMinimum hpoint)
      (mul_nonneg (mul_nonneg hviscosity hellipticity.le) (sq_nonneg ‖first - second‖))
    change _ ≤ inner ℝ (Jang.weightedViscousCoefficientFlux (density point) (coefficient point) viscosity first -
      Jang.weightedViscousCoefficientFlux (density point) (coefficient point) viscosity second) _
    nlinarith
  · intro first hfirst second hsecond vector
    have h := Jang.weightedViscousCoefficientFlux_spatial_difference
      (density first) (density second) (coefficient first) (coefficient second)
      ellipticity hellipticity (hcoercive.coercive first hfirst) (hcoercive.coercive second hsecond)
      viscosity vector
    change ‖Jang.weightedViscousCoefficientFlux (density first) (coefficient first) viscosity vector -
      Jang.weightedViscousCoefficientFlux (density second) (coefficient second) viscosity vector‖ ≤ _
    apply h.trans
    have hdifference : |density first - density second| ≤ densityLip * ‖first - second‖ := by
      simpa only [Real.norm_eq_abs] using hdensityDifference first hfirst second hsecond
    have hcoefficientDiff := hcoefficientDifference first hfirst second hsecond
    have hbound : |density first| * (1 + ‖coefficient second‖ / ellipticity + |viscosity|) *
          ‖coefficient first - coefficient second‖ +
        |density first - density second| * (1 + |viscosity|) * ‖coefficient second‖ ≤
          spatialConstant * ‖first - second‖ := by
      calc
        _ ≤ densityBound * (1 + coefficientBound / ellipticity + |viscosity|) *
            (coefficientLip * ‖first - second‖) +
            (densityLip * ‖first - second‖) * (1 + |viscosity|) * coefficientBound := by
          have hfactor : 1 + ‖coefficient second‖ / ellipticity + |viscosity| ≤
              1 + coefficientBound / ellipticity + |viscosity| :=
            add_le_add (add_le_add le_rfl
              (div_le_div_of_nonneg_right (hcoefficientNorm second hsecond) hellipticity.le)) le_rfl
          have hproduct := mul_le_mul (hdensityNorm first hfirst) hfactor
            (by positivity : 0 ≤ 1 + ‖coefficient second‖ / ellipticity + |viscosity|)
            (show 0 ≤ densityBound by dsimp [densityBound]; positivity)
          exact add_le_add
            (mul_le_mul hproduct hcoefficientDiff (norm_nonneg _)
              (by dsimp [densityBound, coefficientBound]; positivity))
            (mul_le_mul
              (mul_le_mul_of_nonneg_right hdifference (by positivity : 0 ≤ 1 + |viscosity|))
              (hcoefficientNorm second hsecond) (norm_nonneg _)
              (by positivity))
        _ = _ := by dsimp only [spatialConstant]; ring
    exact (mul_le_mul_of_nonneg_right hbound (norm_nonneg vector)).trans_eq (by ring)

theorem jangCoordinateFlux_pairing (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (first second : M → ℝ) (viscosity : ℝ) {point : SpatialPoint}
    (hpoint : point ∈ chart.chart.target)
    (hfirst : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) first (chart.chart.symm point))
    (hsecond : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) second (chart.chart.symm point)) :
    inner ℝ (chart.jangCoordinateFlux data viscosity point (gradient (first ∘ chart.chart.symm) point))
        (gradient (second ∘ chart.chart.symm) point) =
      chart.volumeDensity data point *
        (data.metric.inner (chart.chart.symm point)
          (data.jangFlux first (chart.chart.symm point)) (data.gradient second (chart.chart.symm point)) +
          viscosity * data.metric.inner (chart.chart.symm point)
            (data.gradient first (chart.chart.symm point)) (data.gradient second (chart.chart.symm point))) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hpair : data.metric.inner (chart.chart.symm point)
      (data.gradient first (chart.chart.symm point)) (data.gradient second (chart.chart.symm point)) =
        inner ℝ (coordinatePrincipal (chart.metricInCoordinates data) point
          (gradient (first ∘ chart.chart.symm) point))
          (gradient (second ∘ chart.chart.symm) point) := by
    rw [data.metric.symm, data.gradient_pairing,
      chart.gradient_eq_coordinates_at data first hpoint hfirst]
    simp only [map_sum, map_smul, smul_eq_mul]
    simp_rw [chart.coordinateVector_derivative _ hpoint hsecond]
    simp only [coordinateGradient, Finset.sum_mul, PiLp.inner_apply, Real.inner_apply,
      coordinatePrincipal, Elliptic.matrixCLM_apply, gradient_coordinate_apply, Finset.sum_mul]
  have hnorm := chart.gradientNorm_sq_eq_coordinate_inner_at data first hpoint hfirst
  have hweight : Jang.coefficientWeight (coordinatePrincipal (chart.metricInCoordinates data) point)
      (gradient (first ∘ chart.chart.symm) point) = data.jangWeight first (chart.chart.symm point) := by
    dsimp only [Jang.coefficientWeight, SmoothInitialData.jangWeight]
    rw [← hnorm]
  dsimp only [jangCoordinateFlux, Jang.weightedViscousCoefficientFlux,
    Jang.viscousCoefficientFlux, Jang.coefficientFlux, SmoothInitialData.jangFlux]
  simp only [real_inner_smul_left, inner_add_left, hweight, ← hpair,
    map_smul, smul_apply, smul_eq_mul]

end

end JSPPenrose.SmoothCoordinateChart
