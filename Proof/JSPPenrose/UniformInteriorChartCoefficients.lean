module
public import JSPPenrose.ChartSecondFundamentalFormRegularity

public import JSPPenrose.MetricProfileExtensions
public import JSPPenrose.UniformCoordinatePrescribedLip

/-! Fixed interior chart geometry supplies common coefficient bounds for finite-C1 data. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section
set_option maxHeartbeats 1400000

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise
open CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] in
theorem SmoothCoordinateChart.exists_uniform_interior_profile_coefficients
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (region : Set M) (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall center radius ⊆ chart.chart.target)
    (hinside : chart.chart.symm '' closedBall center radius ⊆ interior region)
    (valueBound gradientBound : ℝ) (hgradientBound : 0 ≤ gradientBound) :
    ∃ (matrix : TensorField) (density : SpatialPoint → ℝ),
      Continuous matrix ∧ (∀ point, (matrix point).PosDef) ∧ Continuous density ∧
      (∀ point ∈ closedBall center radius,
        matrix point = (chart.metricInCoordinates data point)⁻¹ ∧
        density point = chart.volumeDensity data point) ∧
      ∃ matrixLower > (0 : ℝ), ∃ matrixBound ≥ (0 : ℝ),
      ∃ densityLower > (0 : ℝ), ∃ densityBound ≥ (0 : ℝ),
      ∃ matrixLip ≥ (0 : ℝ), ∃ densityLip ≥ (0 : ℝ), ∃ prescribedLip ≥ (0 : ℝ),
        (∀ point ∈ closedBall center radius, ‖matrix point‖ ≤ matrixBound) ∧
        (∀ point ∈ closedBall center radius, ∀ vector : SpatialPoint,
          matrixLower * ‖vector‖ ^ 2 ≤ inner ℝ vector (Elliptic.matrixCLM (matrix point) vector)) ∧
        (∀ point ∈ closedBall center radius, densityLower ≤ density point) ∧
        (∀ point, |density point| ≤ densityBound) ∧
        (∀ first ∈ closedBall center radius, ∀ second ∈ closedBall center radius,
          ‖matrix first - matrix second‖ ≤ matrixLip * ‖first - second‖) ∧
        (∀ first ∈ closedBall center radius, ∀ second ∈ closedBall center radius,
          |density first - density second| ≤ densityLip * ‖first - second‖) ∧
        ∀ (prescribed : M → ℝ), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed →
          (∀ point ∈ region, |prescribed point| ≤ valueBound) →
          (∀ point ∈ region,
            data.tangentNorm point (data.gradientWithin region prescribed point) ≤ gradientBound) →
          ∃ extension : SpatialPoint → ℝ, Continuous extension ∧
            EqOn extension (prescribed ∘ chart.chart.symm) (closedBall center radius) ∧
            (∀ point ∈ closedBall center radius, |extension point| ≤ valueBound) ∧
            ∀ first ∈ closedBall center radius, ∀ second ∈ closedBall center radius,
              |extension first - extension second| ≤ prescribedLip * ‖first - second‖ := by
  obtain ⟨matrix, _tensor, density, _zero, neighborhood, hneighborhood, hclosed,
    _hneighborhoodTarget, hmatrix, _htensor, hdensity, _hzero, hpositive, _hdensityPositive,
    hmatrixEqual, hdensityEqual, _htensorEqual, _hzeroEqual, _hzeroGradient,
    _operatorBound, densityLower, densityBound, matrixLower, _frameBound, _weightBound,
    _tensorBound, _zeroBound, _zeroGradientBound, _hoperatorBound, hdensityLower,
    hdensityBound, hmatrixLower, _hframeBound, _hweightBound, _htensorBound,
    _hzeroBound, _hzeroGradientBound, _hoperator, hdensityNorm, _hframeNorm, _hweightNorm,
    _htensorNorm, _hzeroNorm, _hzeroGradientNorm, hdensityFloor, hmatrixFloor⟩ :=
    exists_metric_profile_extensions center radius hradius.le chart.chart.target chart.chart.open_target
      htarget (chart.metricInCoordinates data) (chart.tensorInCoordinates data) (fun _ => 0)
      (fun point hp => chart.metricInCoordinates_contDiffAt data hp)
      (fun point hp => chart.tensorInCoordinates_contDiffAt data hp)
      (fun _ _ => contDiffAt_const) (fun point hp => chart.metricInCoordinates_posDef data hp)
  obtain ⟨rawMatrixBound, hrawMatrixBound⟩ :=
    (isCompact_closedBall center radius).exists_bound_of_continuousOn hmatrix.continuous.continuousOn
  let matrixBound := max rawMatrixBound 0
  obtain ⟨matrixLip, hmatrixLip⟩ := hmatrix.contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall center radius) (isCompact_closedBall center radius)
  obtain ⟨densityLip, hdensityLip⟩ := hdensity.contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall center radius) (isCompact_closedBall center radius)
  obtain ⟨cutoff, hcutoff, _hcompactCutoff, hsupport, hone, _hrange⟩ :=
    Elliptic.exists_smooth_cutoff_one_on_compact (isCompact_closedBall center radius)
      chart.chart.open_target htarget
  let prescribedLip := gradientBound / Real.sqrt matrixLower
  have hprescribedLip : 0 ≤ prescribedLip := div_nonneg hgradientBound (Real.sqrt_nonneg _)
  have hagree (point : SpatialPoint) (hp : point ∈ closedBall center radius) :
      matrix point = (chart.metricInCoordinates data point)⁻¹ ∧
      density point = chart.volumeDensity data point :=
    ⟨hmatrixEqual (hclosed hp), hdensityEqual (hclosed hp)⟩
  refine ⟨matrix, density, hmatrix.continuous, hpositive, hdensity.continuous, hagree,
    matrixLower, hmatrixLower, matrixBound, le_max_right _ _, densityLower, hdensityLower,
    densityBound, hdensityBound, matrixLip, matrixLip.coe_nonneg, densityLip,
    densityLip.coe_nonneg, prescribedLip, hprescribedLip, ?_, hmatrixFloor, hdensityFloor,
    hdensityNorm, ?_, ?_, ?_⟩
  · intro point hp
    exact (hrawMatrixBound point hp).trans (le_max_left _ _)
  · intro first hfirst second hsecond
    simpa only [dist_eq_norm] using hmatrixLip.dist_le_mul first hfirst second hsecond
  · intro first hfirst second hsecond
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hdensityLip.dist_le_mul first hfirst second hsecond
  · intro prescribed hprescribed hvalue hgradient
    let coordinatePrescribed := prescribed ∘ chart.chart.symm
    let extension := fun point => cutoff point * coordinatePrescribed point
    have hcoordinate (point : SpatialPoint) (hp : point ∈ chart.chart.target) :
        ContDiffAt ℝ 1 coordinatePrescribed point :=
      chart.scalar_contDiffAt_of_contMDiffAt_one prescribed hp hprescribed.contMDiffAt
    have hextension : ContDiff ℝ 1 extension := by
      apply contDiff_iff_contDiffAt.mpr
      intro point
      by_cases hp : point ∈ tsupport cutoff
      · exact (hcutoff.of_le (by norm_num)).contDiffAt.mul (hcoordinate point (hsupport hp))
      · apply (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : SpatialPoint => (0 : ℝ)) point).congr_of_eventuallyEq
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with other ho
        simp only [extension, ho, Pi.zero_apply, zero_mul]
    have hequal : EqOn extension coordinatePrescribed (closedBall center radius) := by
      intro point hp
      simp only [extension, hone point hp, one_mul]
    have hderivative (point : SpatialPoint) (hp : point ∈ closedBall center radius) :
        ‖fderiv ℝ coordinatePrescribed point‖₊ ≤ NNReal.mk prescribedLip hprescribedLip := by
      change ‖fderiv ℝ coordinatePrescribed point‖ ≤ prescribedLip
      rw [CompactFlatHessian.norm_fderiv_eq_norm_gradient]
      apply chart.prescribed_coordinate_gradient_bound data region prescribed hprescribed
        gradientBound matrixLower hgradientBound hmatrixLower hgradient point (htarget hp)
        (hinside (mem_image_of_mem _ hp))
      intro vector
      have h := hmatrixFloor point hp vector
      rw [(hagree point hp).1] at h
      simpa only [coordinatePrincipal, real_inner_comm] using h
    have hlipschitz : LipschitzOnWith (NNReal.mk prescribedLip hprescribedLip)
        coordinatePrescribed (closedBall center radius) :=
      Convex.lipschitzOnWith_of_nnNorm_fderiv_le
        (fun point hp => (hcoordinate point (htarget hp)).differentiableAt one_ne_zero)
        hderivative (convex_closedBall center radius)
    refine ⟨extension, hextension.continuous, hequal, ?_, ?_⟩
    · intro point hp
      rw [hequal hp]
      exact hvalue _ (interior_subset (hinside (mem_image_of_mem _ hp)))
    · intro first hfirst second hsecond
      rw [hequal hfirst, hequal hsecond]
      simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_mk] using
        hlipschitz.dist_le_mul first hfirst second hsecond

end

end JSPPenrose
