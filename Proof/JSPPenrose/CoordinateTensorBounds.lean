module

public import JSPPenrose.CoordinateDrift
public import JSPPenrose.DecayContractions

/-!
Uniform coordinate ellipticity converts entrywise covariant tensor
bounds into bounds on the actual intrinsic bilinear form.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Manifold Matrix
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem tensor_pairing_inverseDifferential (chart : SmoothCoordinateChart M)
    (tensor : IntrinsicTensorField M) (point first second : SpatialPoint) :
    tensor (chart.chart.symm point) (chart.inverseDifferential point first)
      (chart.inverseDifferential point second) =
      ∑ row : SpatialIndex, ∑ column : SpatialIndex,
        first row * second column * chart.tensorComponents tensor point row column := by
  have hexpand (vector : SpatialPoint) : vector = ∑ index : SpatialIndex,
      vector index • spatialDirection index := by
    ext index
    simp [spatialDirection, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hexpand first, hexpand second]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, tensorComponents, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro column _
  ring

theorem norm_tensor_pairing_inverseDifferential_le (chart : SmoothCoordinateChart M)
    (tensor : IntrinsicTensorField M) (point first second : SpatialPoint) :
    ‖tensor (chart.chart.symm point) (chart.inverseDifferential point first)
      (chart.inverseDifferential point second)‖ ≤
      9 * ‖chart.tensorComponents tensor point‖ * ‖first‖ * ‖second‖ := by
  rw [chart.tensor_pairing_inverseDifferential]
  calc
    _ ≤ ∑ _row : SpatialIndex, ∑ _column : SpatialIndex,
        ‖first‖ * ‖second‖ * ‖chart.tensorComponents tensor point‖ := by
      apply norm_sum_le_of_le
      intro row _
      apply norm_sum_le_of_le
      intro column _
      simp only [norm_mul]
      exact mul_le_mul (mul_le_mul (PiLp.norm_apply_le first row) (PiLp.norm_apply_le second column)
        (norm_nonneg _) (norm_nonneg _)) (Matrix.norm_apply_le_norm _)
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem coordinate_norm_sq_le_of_metric_lower_bound
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hmetric : ∀ vector : SpatialPoint,
      (1 / 2 : ℝ) * ‖vector‖ ^ 2 ≤
        ⟪vector, Elliptic.matrixCLM (chart.metricInCoordinates data point) vector⟫)
    (vector : SpatialTangent (chart.chart.symm point)) :
    @norm SpatialPoint (PiLp.instNorm 2 (fun _ : SpatialIndex => ℝ))
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart (chart.chart.symm point) vector : SpatialPoint) ^ 2 ≤
      2 * data.metric.inner (chart.chart.symm point) vector vector := by
  let coordinates : SpatialPoint :=
    mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart (chart.chart.symm point) vector
  have hinverse : chart.inverseDifferential point coordinates = vector := by
    have h := congrArg (fun derivative => derivative vector)
      (chart.chart_differentiable.symm_comp_deriv (chart.chart.map_target hpoint))
    rw [chart.chart.right_inv hpoint] at h
    exact h
  have hbound := hmetric coordinates
  rw [← chart.metric_pairing_inverseDifferential, hinverse] at hbound
  change ‖coordinates‖ ^ 2 ≤ _
  linarith

theorem norm_tensor_unit_pairing_le (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hmetric : ∀ vector : SpatialPoint,
      (1 / 2 : ℝ) * ‖vector‖ ^ 2 ≤
        ⟪vector, Elliptic.matrixCLM (chart.metricInCoordinates data point) vector⟫)
    (vector : SpatialTangent (chart.chart.symm point))
    (hunit : data.metric.inner (chart.chart.symm point) vector vector = 1) :
    ‖tensor (chart.chart.symm point) vector vector‖ ≤ 18 * ‖chart.tensorComponents tensor point‖ := by
  let coordinates : SpatialPoint :=
    mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart (chart.chart.symm point) vector
  have hinverse : chart.inverseDifferential point coordinates = vector := by
    have h := congrArg (fun derivative => derivative vector)
      (chart.chart_differentiable.symm_comp_deriv (chart.chart.map_target hpoint))
    rw [chart.chart.right_inv hpoint] at h
    exact h
  have hnorm : ‖coordinates‖ ^ 2 ≤ 2 := by
    simpa only [hunit, mul_one] using chart.coordinate_norm_sq_le_of_metric_lower_bound
      data hpoint hmetric vector
  have hbound := chart.norm_tensor_pairing_inverseDifferential_le tensor point coordinates coordinates
  rw [hinverse] at hbound
  calc
    _ ≤ 9 * ‖chart.tensorComponents tensor point‖ * ‖coordinates‖ * ‖coordinates‖ := hbound
    _ = 9 * ‖chart.tensorComponents tensor point‖ * ‖coordinates‖ ^ 2 := by ring
    _ ≤ 9 * ‖chart.tensorComponents tensor point‖ * 2 :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by ring

end

end JSPPenrose.SmoothCoordinateChart
