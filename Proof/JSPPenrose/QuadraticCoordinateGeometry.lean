module

public import JSPPenrose.QuadraticRadiusHessian
public import JSPPenrose.CoordinateTensorBounds
public import JSPPenrose.LocalHessianDerivativeLimit
public import JSPPenrose.AsymptoticUniformMetricBounds

/-!
The quadratic coordinate radius has a genuine nonzero intrinsic gradient
away from the coordinate origin. Its Hessian components are the actual
coordinate Hessian, and metric coercivity gives uniform intrinsic
bounds for all unit tangent vectors.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Matrix Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

theorem coordinateHessian_eq_of_eventuallyEq (metric : TensorField)
    {first second : SpatialPoint → ℝ} {point : SpatialPoint}
    (hequal : first =ᶠ[𝓝 point] second) :
    coordinateHessian metric first point = coordinateHessian metric second point := by
  have hfirst (index : SpatialIndex) :
      partialDerivative index first =ᶠ[𝓝 point] partialDerivative index second :=
    (hequal.fderiv (𝕜 := ℝ)).mono fun _ h => congrArg
      (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection index)) h
  have hsecond (i j : SpatialIndex) :
      partialDerivative i (partialDerivative j first) point =
        partialDerivative i (partialDerivative j second) point :=
    congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection i))
      ((hfirst j).fderiv_eq (𝕜 := ℝ))
  ext i j
  simp only [coordinateHessian, hsecond, fun index => (hfirst index).self_of_nhds]

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def quadraticCoordinateRadius (chart : SmoothCoordinateChart M) (point : M) : ℝ :=
  quadraticRadius (chart.chart point)

theorem quadraticCoordinateRadius_smoothAt (chart : SmoothCoordinateChart M)
    {point : M} (hpoint : point ∈ chart.chart.source) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ chart.quadraticCoordinateRadius point :=
  quadraticRadius_contDiff.contMDiff.contMDiffAt.comp point
    (chart.chart_smooth.contMDiffAt (chart.chart.open_source.mem_nhds hpoint))

theorem quadraticCoordinateRadius_pullback (chart : SmoothCoordinateChart M)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    (chart.quadraticCoordinateRadius ∘ chart.chart.symm) =ᶠ[𝓝 point] quadraticRadius := by
  filter_upwards [chart.chart.open_target.mem_nhds hpoint] with other hother
  simp only [Function.comp_def, quadraticCoordinateRadius, chart.chart.right_inv hother]

theorem quadraticCoordinateRadius_derivative (chart : SmoothCoordinateChart M)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) (direction : SpatialPoint) :
    mvfderiv (I := 𝓡∂ 3) chart.quadraticCoordinateRadius (chart.chart.symm point)
      (chart.inverseDifferential point direction) = inner ℝ point direction := by
  have hfunction := (chart.quadraticCoordinateRadius_smoothAt
    (chart.chart.map_target hpoint)).mdifferentiableAt (by simp)
  have hcomposition := mvfderiv_comp_apply point hfunction
    (chart.chart_differentiable.mdifferentiableAt_symm hpoint) direction
  rw [mvfderiv_eq_fderiv,
    (chart.quadraticCoordinateRadius_pullback hpoint).fderiv_eq (𝕜 := ℝ),
    (hasFDerivAt_quadraticRadius point).fderiv] at hcomposition
  exact hcomposition.symm

theorem quadraticCoordinateRadius_regular (chart : SmoothCoordinateChart M)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) (hnonzero : point ≠ 0) :
    mvfderiv (I := 𝓡∂ 3) chart.quadraticCoordinateRadius (chart.chart.symm point) ≠ 0 := by
  intro hzero
  have h := chart.quadraticCoordinateRadius_derivative hpoint point
  rw [hzero, zero_apply, real_inner_self_eq_norm_sq] at h
  exact hnonzero (norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm))

theorem quadraticCoordinateRadius_hessian_components (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    chart.tensorComponents (data.hessianTensor chart.quadraticCoordinateRadius) point =
      coordinateHessian (chart.metricInCoordinates data) quadraticRadius point := by
  ext first second
  change data.hessianTensor chart.quadraticCoordinateRadius (chart.chart.symm point)
      (chart.inverseDifferential point (spatialDirection first))
      (chart.inverseDifferential point (spatialDirection second)) = _
  rw [← chart.coordinateVector_in_chart first hpoint,
    ← chart.coordinateVector_in_chart second hpoint,
    chart.hessianTensor_eq_coordinates_of_contMDiffAt_two data chart.quadraticCoordinateRadius
      first second hpoint
      ((chart.quadraticCoordinateRadius_smoothAt (chart.chart.map_target hpoint)).of_le (by simp)),
    coordinateHessian_eq_of_eventuallyEq _ (chart.quadraticCoordinateRadius_pullback hpoint)]

theorem quadraticCoordinateRadius_hessian_error (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    chart.tensorComponents (fun other => data.hessianTensor chart.quadraticCoordinateRadius other -
      data.metric.inner other) point =
        coordinateHessian (chart.metricInCoordinates data) quadraticRadius point -
          chart.metricInCoordinates data point := by
  ext first second
  change data.hessianTensor chart.quadraticCoordinateRadius (chart.chart.symm point)
      (chart.inverseDifferential point (spatialDirection first))
      (chart.inverseDifferential point (spatialDirection second)) -
    data.metric.inner (chart.chart.symm point)
      (chart.inverseDifferential point (spatialDirection first))
      (chart.inverseDifferential point (spatialDirection second)) = _
  rw [show data.hessianTensor chart.quadraticCoordinateRadius (chart.chart.symm point)
      (chart.inverseDifferential point (spatialDirection first))
      (chart.inverseDifferential point (spatialDirection second)) =
        coordinateHessian (chart.metricInCoordinates data) quadraticRadius point first second from
    congrFun (congrFun (chart.quadraticCoordinateRadius_hessian_components data hpoint) first) second]
  rfl

theorem norm_quadraticCoordinateRadius_hessian_error_unit_le (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hmetric : ∀ vector : SpatialPoint,
      (1 / 2 : ℝ) * ‖vector‖ ^ 2 ≤
        ⟪vector, Elliptic.matrixCLM (chart.metricInCoordinates data point) vector⟫)
    (vector : SpatialTangent (chart.chart.symm point))
    (hunit : data.metric.inner (chart.chart.symm point) vector vector = 1) :
    |data.hessianTensor chart.quadraticCoordinateRadius (chart.chart.symm point) vector vector - 1| ≤
      18 * ‖coordinateHessian (chart.metricInCoordinates data) quadraticRadius point -
        chart.metricInCoordinates data point‖ := by
  have h := chart.norm_tensor_unit_pairing_le data
    (fun other => data.hessianTensor chart.quadraticCoordinateRadius other - data.metric.inner other)
    hpoint hmetric vector hunit
  rw [chart.quadraticCoordinateRadius_hessian_error data hpoint] at h
  simpa only [ContinuousLinearMap.sub_apply, hunit, Real.norm_eq_abs] using h

theorem quadraticCoordinateRadius_gradient_norm_le (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hmetric : ∀ vector : SpatialPoint,
      (1 / 2 : ℝ) * ‖vector‖ ^ 2 ≤
        ⟪vector, Elliptic.matrixCLM (chart.metricInCoordinates data point) vector⟫) :
    data.tangentNorm (chart.chart.symm point)
      (data.gradient chart.quadraticCoordinateRadius (chart.chart.symm point)) ≤ 2 * ‖point‖ := by
  let gradient := data.gradient chart.quadraticCoordinateRadius (chart.chart.symm point)
  let coordinates : SpatialPoint :=
    mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart (chart.chart.symm point) gradient
  have hinverse : chart.inverseDifferential point coordinates = gradient := by
    have h := congrArg (fun derivative => derivative gradient)
      (chart.chart_differentiable.symm_comp_deriv (chart.chart.map_target hpoint))
    rw [chart.chart.right_inv hpoint] at h
    exact h
  let magnitude := data.tangentNorm (chart.chart.symm point) gradient
  have hmagnitude : 0 ≤ magnitude := data.tangentNorm_nonneg _ _
  have hnormSq : ‖coordinates‖ ^ 2 ≤ 2 * magnitude ^ 2 := by
    rw [show magnitude ^ 2 = data.metric.inner (chart.chart.symm point) gradient gradient from
      data.tangentNorm_sq _ _]
    exact chart.coordinate_norm_sq_le_of_metric_lower_bound data hpoint hmetric gradient
  have hnorm : ‖coordinates‖ ≤ 2 * magnitude := by
    apply (sq_le_sq₀ (norm_nonneg coordinates) (mul_nonneg (by norm_num) hmagnitude)).mp
    nlinarith [sq_nonneg magnitude]
  have hpairing : magnitude ^ 2 = inner ℝ point coordinates := by
    rw [show magnitude ^ 2 = data.metric.inner (chart.chart.symm point) gradient gradient from
      data.tangentNorm_sq _ _]
    change data.metric.inner (chart.chart.symm point)
      (data.gradient chart.quadraticCoordinateRadius (chart.chart.symm point)) gradient = _
    rw [data.gradient_pairing]
    calc
      _ = mvfderiv (I := 𝓡∂ 3) chart.quadraticCoordinateRadius (chart.chart.symm point)
          (chart.inverseDifferential point coordinates) := congrArg _ hinverse.symm
      _ = _ := chart.quadraticCoordinateRadius_derivative hpoint coordinates
  have hupper : magnitude ^ 2 ≤ ‖point‖ * (2 * magnitude) :=
    hpairing.le.trans ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)))
  change magnitude ≤ 2 * ‖point‖
  by_cases hzero : magnitude = 0
  · rw [hzero]
    positivity
  · have hpositive : 0 < magnitude := lt_of_le_of_ne hmagnitude (Ne.symm hzero)
    apply (mul_le_mul_iff_left₀ hpositive).mp
    calc
      magnitude * magnitude = magnitude ^ 2 := by ring
      _ ≤ ‖point‖ * (2 * magnitude) := hupper
      _ = (2 * ‖point‖) * magnitude := by ring

end SmoothCoordinateChart

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_tail_metric_lower_bound (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) :
    ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
      ∀ point : SpatialPoint, radius < ‖point‖ → ∀ vector : SpatialPoint,
        (1 / 2 : ℝ) * ‖vector‖ ^ 2 ≤
          ⟪vector, Elliptic.matrixCLM (endChart.metricInCoordinates data point) vector⟫ := by
  have hmatrixMap (matrix : CovariantTensor) :
      RegularizedNorm.matrixOperatorMap matrix = Elliptic.matrixCLM matrix := rfl
  have hlimit : Tendsto (fun point => Elliptic.matrixCLM (endChart.metricInCoordinates data point))
      (cocompact SpatialPoint) (𝓝 1) := by
    have h := (RegularizedNorm.matrixOperatorMap.continuous.tendsto (1 : CovariantTensor)).comp
      (endChart.metricInCoordinates_tendsto_one data hdecay)
    simpa only [Function.comp_def, hmatrixMap, Elliptic.matrixCLM, map_one] using h
  have hnormLimit : Tendsto (fun point =>
      ‖Elliptic.matrixCLM (endChart.metricInCoordinates data point) - 1‖)
      (cocompact SpatialPoint) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hlimit.sub (tendsto_const_nhds (x := (1 : SpatialPoint →L[ℝ] SpatialPoint)))).norm
  obtain ⟨compact, hcompact, hclose⟩ := mem_cocompact.mp
    (hnormLimit.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨bound, hbound, hnormBound⟩ := hcompact.isBounded.exists_pos_norm_le
  refine ⟨max bound endChart.radius, hbound.trans_le (le_max_left _ _), le_max_right _ _, ?_⟩
  intro point hpoint vector
  have houtside : point ∉ compact := fun hmem =>
    (not_le_of_gt ((le_max_left _ _).trans_lt hpoint)) (hnormBound point hmem)
  rw [real_inner_comm]
  exact (quadratic_bounds_of_norm_sub_one _ (hclose houtside).le vector).1

end AsymptoticEnd

end

end JSPPenrose
