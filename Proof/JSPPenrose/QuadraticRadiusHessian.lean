module

public import JSPPenrose.ConnectionDecay
public import JSPPenrose.CoordinateLaplacian
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
The coordinate function one half of the squared Euclidean radius has
constant Euclidean Hessian. Its covariant Hessian differs from the
coordinate metric by a term controlled by the metric and its first
derivative.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Matrix
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

def quadraticRadius (point : SpatialPoint) : ℝ := (1 / 2 : ℝ) * ‖point‖ ^ 2

theorem quadraticRadius_contDiff : ContDiff ℝ ∞ quadraticRadius := by
  have hconstant : ContDiff ℝ ∞ (fun _ : SpatialPoint => (1 / 2 : ℝ)) := contDiff_const
  simpa +instances only [quadraticRadius] using!
    hconstant.mul (contDiff_norm_sq ℝ (E := SpatialPoint))

theorem hasFDerivAt_quadraticRadius (point : SpatialPoint) :
    HasFDerivAt quadraticRadius (innerSL ℝ point) point := by
  change HasFDerivAt (fun other : SpatialPoint => (1 / 2 : ℝ) * ‖other‖ ^ 2)
    (innerSL ℝ point) point
  have h : HasFDerivAt (fun other : SpatialPoint => (1 / 2 : ℝ) * ‖other‖ ^ 2)
      ((1 / 2 : ℝ) • (2 : ℝ) • innerSL ℝ point) point := by
    simpa +instances only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat] using
      (hasStrictFDerivAt_norm_sq point).hasFDerivAt.const_mul (1 / 2 : ℝ)
  simpa +instances only [quadraticRadius, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_smul] using! h

theorem quadraticRadius_partial (index : SpatialIndex) (point : SpatialPoint) :
    partialDerivative index quadraticRadius point = point index := by
  rw [partialDerivative, (hasFDerivAt_quadraticRadius point).fderiv]
  simpa +instances only [spatialDirection, EuclideanSpace.basisFun_apply, innerSL_apply_apply] using
    EuclideanSpace.inner_basisFun_real SpatialIndex point index

theorem quadraticRadius_second_partial (first second : SpatialIndex) (point : SpatialPoint) :
    partialDerivative first (partialDerivative second quadraticRadius) point =
      (1 : CovariantTensor) first second := by
  have hfunction : partialDerivative second quadraticRadius = fun other => other second :=
    funext (quadraticRadius_partial second)
  rw [hfunction]
  change fderiv ℝ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : SpatialIndex => ℝ) second) point
    (spatialDirection first) = _
  rw [ContinuousLinearMap.fderiv]
  by_cases hequal : first = second
  · subst second
    simp [spatialDirection]
  · simp [spatialDirection, Matrix.one_apply, hequal, Ne.symm hequal]

theorem coordinateHessian_quadraticRadius (metric : TensorField) (point : SpatialPoint)
    (first second : SpatialIndex) :
    coordinateHessian metric quadraticRadius point first second =
      (1 : CovariantTensor) first second -
        ∑ index, coordinateChristoffel metric point index first second * point index := by
  simp only [coordinateHessian, quadraticRadius_second_partial, quadraticRadius_partial]

theorem norm_coordinateHessian_quadraticRadius_sub_one_le
    {metric : TensorField} {point : SpatialPoint} (hmetric : DifferentiableAt ℝ metric point) :
    ‖coordinateHessian metric quadraticRadius point - 1‖ ≤
      (27 / 2 : ℝ) * ‖(metric point)⁻¹‖ * ‖fderiv ℝ metric point‖ * ‖point‖ := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro first second
  have hsum : ‖∑ index : SpatialIndex,
      coordinateChristoffel metric point index first second * point index‖ ≤
      ∑ _index : SpatialIndex,
        ((9 / 2 : ℝ) * ‖(metric point)⁻¹‖ * ‖fderiv ℝ metric point‖) * ‖point‖ := by
    apply norm_sum_le_of_le
    intro index _
    rw [norm_mul]
    exact mul_le_mul (norm_coordinateChristoffel_le hmetric index first second)
      (PiLp.norm_apply_le point index) (norm_nonneg _) (by positivity)
  have hentry : (coordinateHessian metric quadraticRadius point - 1) first second =
      -(∑ index : SpatialIndex,
        coordinateChristoffel metric point index first second * point index) := by
    rw [Matrix.sub_apply, coordinateHessian_quadraticRadius]
    ring
  rw [hentry, norm_neg]
  refine hsum.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem norm_coordinateHessian_quadraticRadius_sub_metric_le
    {metric : TensorField} {point : SpatialPoint} (hmetric : DifferentiableAt ℝ metric point) :
    ‖coordinateHessian metric quadraticRadius point - metric point‖ ≤
      ‖metric point - 1‖ +
        (27 / 2 : ℝ) * ‖(metric point)⁻¹‖ * ‖fderiv ℝ metric point‖ * ‖point‖ := by
  have hidentity : coordinateHessian metric quadraticRadius point - metric point =
      (coordinateHessian metric quadraticRadius point - 1) - (metric point - 1) := by abel
  rw [hidentity]
  exact (norm_sub_le _ _).trans (by
    linarith [norm_coordinateHessian_quadraticRadius_sub_one_le hmetric])

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_quadraticRadiusHessian_and_tensor_bounds
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) :
    ∃ rate > (1 / 2 : ℝ), ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ),
      endChart.radius ≤ radius ∧ ∀ point : SpatialPoint, radius < ‖point‖ →
        ‖coordinateHessian (endChart.metricInCoordinates data) quadraticRadius point -
          endChart.metricInCoordinates data point‖ ≤ constant * ‖point‖ ^ (-rate) ∧
        ‖point‖ * ‖endChart.tensorInCoordinates data point‖ ≤ constant * ‖point‖ ^ (-rate) := by
  obtain ⟨inverseRadius, hinverseRadius, hinverse⟩ := endChart.exists_radius_inverseMetric_bound data hdecay
  obtain ⟨rate, hrate, hmetric, htensor⟩ := hdecay
  obtain ⟨metricConstant, hmetricConstant, metricRadius, hmetricRadius, hmetricBound⟩ := hmetric
  obtain ⟨tensorConstant, htensorConstant, tensorRadius, htensorRadius, htensorBound⟩ := htensor
  let radius := max endChart.radius (max metricRadius (max tensorRadius inverseRadius))
  let constant := 28 * metricConstant + tensorConstant
  have hend : endChart.radius ≤ radius := le_max_left _ _
  have hmetricLe : metricRadius ≤ radius := (le_max_left _ _).trans (le_max_right _ _)
  have htensorLe : tensorRadius ≤ radius :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hinverseLe : inverseRadius ≤ radius :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨rate, hrate, constant, by dsimp [constant]; positivity,
    radius, endChart.radius_pos.trans_le hend, hend, ?_⟩
  intro point hpoint
  have hnorm : 0 < ‖point‖ := (endChart.radius_pos.trans_le hend).trans hpoint
  have htarget : point ∈ endChart.chart.target := by
    rw [endChart.chart_target]
    exact hend.trans_lt hpoint
  have hsmooth := endChart.metricInCoordinates_contDiffAt data htarget
  have hvalue : ‖endChart.metricInCoordinates data point - 1‖ ≤
      metricConstant * ‖point‖ ^ (-rate) := by
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] using
      hmetricBound 0 (by norm_num) point (hmetricLe.trans_lt hpoint)
  have hfirst : ‖fderiv ℝ (endChart.metricInCoordinates data) point‖ ≤
      metricConstant * ‖point‖ ^ (-(rate + 1)) := by
    simpa only [norm_iteratedFDeriv_one, fderiv_sub_const, Nat.cast_one] using
      hmetricBound 1 (by norm_num) point (hmetricLe.trans_lt hpoint)
  have hpower : ‖point‖ ^ (-(rate + 1)) * ‖point‖ = ‖point‖ ^ (-rate) := by
    have h := Real.rpow_add hnorm (-(rate + 1)) 1
    simpa only [show -(rate + 1) + 1 = -rate by ring, Real.rpow_one] using h.symm
  have hnonnegative := Real.rpow_nonneg hnorm.le (-rate)
  constructor
  · calc
      _ ≤ ‖endChart.metricInCoordinates data point - 1‖ +
          (27 / 2 : ℝ) * ‖(endChart.metricInCoordinates data point)⁻¹‖ *
            ‖fderiv ℝ (endChart.metricInCoordinates data) point‖ * ‖point‖ :=
        norm_coordinateHessian_quadraticRadius_sub_metric_le (hsmooth.differentiableAt (by simp))
      _ ≤ metricConstant * ‖point‖ ^ (-rate) +
          (27 / 2 : ℝ) * 2 * (metricConstant * ‖point‖ ^ (-(rate + 1))) * ‖point‖ := by
        gcongr <;> first | exact hvalue | exact hfirst | exact hinverse point (hinverseLe.trans_lt hpoint)
      _ = 28 * metricConstant * ‖point‖ ^ (-rate) := by
        rw [show (27 / 2 : ℝ) * 2 * (metricConstant * ‖point‖ ^ (-(rate + 1))) * ‖point‖ =
          27 * metricConstant * (‖point‖ ^ (-(rate + 1)) * ‖point‖) by ring, hpower]
        ring
      _ ≤ constant * ‖point‖ ^ (-rate) := by dsimp [constant]; nlinarith
  · have htensorValue : ‖endChart.tensorInCoordinates data point‖ ≤
        tensorConstant * ‖point‖ ^ (-(rate + 1)) := by
      simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] using
        htensorBound 0 (by norm_num) point (htensorLe.trans_lt hpoint)
    calc
      _ ≤ ‖point‖ * (tensorConstant * ‖point‖ ^ (-(rate + 1))) :=
        mul_le_mul_of_nonneg_left htensorValue hnorm.le
      _ = tensorConstant * ‖point‖ ^ (-rate) := by
        calc
          _ = tensorConstant * (‖point‖ ^ (-(rate + 1)) * ‖point‖) := by ring
          _ = _ := by rw [hpower]
      _ ≤ constant * ‖point‖ ^ (-rate) := by dsimp [constant]; nlinarith

theorem quadraticRadiusHessian_sub_metric_and_radius_tensor_tendsto_zero
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) :
    Tendsto (fun point =>
        ‖coordinateHessian (endChart.metricInCoordinates data) quadraticRadius point -
          endChart.metricInCoordinates data point‖) (cocompact SpatialPoint) (𝓝 0) ∧
      Tendsto (fun point => ‖point‖ * ‖endChart.tensorInCoordinates data point‖)
        (cocompact SpatialPoint) (𝓝 0) := by
  obtain ⟨rate, hrate, constant, _, radius, _, _, hbound⟩ :=
    endChart.exists_quadraticRadiusHessian_and_tensor_bounds data hdecay
  have hlimit : Tendsto (fun point : SpatialPoint => constant * ‖point‖ ^ (-rate))
      (cocompact SpatialPoint) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (show 0 < rate by linarith)).comp
        tendsto_norm_cocompact_atTop).const_mul constant
  have heventually : ∀ᶠ point : SpatialPoint in cocompact SpatialPoint, radius < ‖point‖ :=
    tendsto_norm_cocompact_atTop.eventually_gt_atTop radius
  constructor
  · exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (heventually.mono fun point hpoint => (hbound point hpoint).1) hlimit
  · exact squeeze_zero' (Eventually.of_forall fun point => mul_nonneg (norm_nonneg point) (norm_nonneg _))
      (heventually.mono fun point hpoint => (hbound point hpoint).2) hlimit

end AsymptoticEnd

end

end JSPPenrose
