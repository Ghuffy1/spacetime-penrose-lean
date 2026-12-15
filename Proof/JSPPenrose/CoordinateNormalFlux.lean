module

public import JSPPenrose.BoundarySurfaceDensity
public import JSPPenrose.CoordinateDrift
public import JSPPenrose.LaplacianDivergence

/-!
The scalar flux through a coordinate level surface. The normal is the
unit gradient of the first coordinate, and its density is the square
root of the tangential metric determinant.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold Matrix Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def normalCoordinate (chart : SmoothCoordinateChart M) (point : M) : ℝ :=
  chart.chart point 0

theorem normalCoordinate_smoothAt (chart : SmoothCoordinateChart M) {point : M}
    (hpoint : point ∈ chart.chart.source) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ chart.normalCoordinate point := by
  let projection := PiLp.proj (𝕜 := ℝ) 2 (fun _ : SpatialIndex => ℝ) 0
  exact projection.contDiff.contMDiff.contMDiffAt.comp point
    (chart.chart_smooth.contMDiffAt (chart.chart.open_source.mem_nhds hpoint))

theorem normalCoordinate_derivative (chart : SmoothCoordinateChart M) {point : M}
    (hpoint : point ∈ chart.chart.source) (vector : SpatialTangent point) :
    mvfderiv (I := 𝓡∂ 3) chart.normalCoordinate point vector =
      (show SpatialPoint from
        mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart point vector) 0 := by
  let projection := PiLp.proj (𝕜 := ℝ) 2 (fun _ : SpatialIndex => ℝ) 0
  have hcomposition := mvfderiv_comp_apply point
    projection.differentiableAt.mdifferentiableAt
    (chart.chart_differentiable.mdifferentiableAt hpoint) vector
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hcomposition
  exact hcomposition

theorem normalCoordinate_regular (chart : SmoothCoordinateChart M) {point : M}
    (hpoint : point ∈ chart.chart.source) :
    mvfderiv (I := 𝓡∂ 3) chart.normalCoordinate point ≠ 0 := by
  let derivative := mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart point
  let vector := derivative.inverse (spatialDirection 0)
  have hvector : derivative vector = spatialDirection 0 :=
    (chart.chartDifferential_isInvertible hpoint).self_apply_inverse _
  intro hzero
  have hvalue := chart.normalCoordinate_derivative hpoint vector
  rw [hzero, zero_apply, hvector] at hvalue
  norm_num [spatialDirection] at hvalue

theorem gradient_components (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : M → ℝ) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (chart.chart.symm point))
    (index : SpatialIndex) :
    chart.vectorInCoordinates (data.gradient function) point index =
      coordinateGradient (chart.metricInCoordinates data) (function ∘ chart.chart.symm) point index := by
  let metric := chart.metricInCoordinates data point
  let vector := chart.vectorInCoordinates (data.gradient function) point
  let components : CartesianPoint := fun j => partialDerivative j (function ∘ chart.chart.symm) point
  have hcomponents : components = metric *ᵥ (fun j => vector j) := by
    funext j
    calc
      components j = mvfderiv (I := 𝓡∂ 3) function (chart.chart.symm point)
          (chart.inverseDifferential point (spatialDirection j)) := by
        rw [← chart.coordinateVector_in_chart j hpoint]
        exact (chart.coordinateVector_derivative j hpoint hfunction).symm
      _ = data.metric.inner (chart.chart.symm point)
          (data.gradient function (chart.chart.symm point))
          (chart.inverseDifferential point (spatialDirection j)) :=
        (data.gradient_pairing function _ _).symm
      _ = data.metric.inner (chart.chart.symm point)
          (chart.inverseDifferential point vector)
          (chart.inverseDifferential point (spatialDirection j)) := by
        rw [chart.inverseDifferential_vectorInCoordinates (data.gradient function) hpoint]
      _ = ⟪vector, Elliptic.matrixCLM metric (spatialDirection j)⟫ :=
        chart.metric_pairing_inverseDifferential data point vector (spatialDirection j)
      _ = (metric *ᵥ (fun k => vector k)) j := by
        rw [Matrix.inner_toEuclideanCLM]
        change (fun k => vector k) ⬝ᵥ (metric *ᵥ Pi.single j 1) = _
        rw [Matrix.mulVec_single_one]
        simp only [Matrix.mulVec, dotProduct]
        apply Finset.sum_congr rfl
        intro k _
        change vector k * metric k j = metric j k * vector k
        rw [show metric k j = metric j k from data.metric.symm _ _ _]
        ring
  have hdet : IsUnit metric.det := isUnit_iff_ne_zero.mpr
    (chart.metricInCoordinates_posDef data hpoint).det_pos.ne'
  have hinverse := congrArg (fun v : CartesianPoint => metric⁻¹ *ᵥ v) hcomponents
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hinverse
  exact (congrFun hinverse index).symm

theorem normalCoordinate_gradient_norm_sq (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    data.tangentNorm (chart.chart.symm point)
        (data.gradient chart.normalCoordinate (chart.chart.symm point)) ^ 2 =
      (chart.metricInCoordinates data point)⁻¹ 0 0 := by
  have hsource := chart.chart.map_target hpoint
  have hheight (j : SpatialIndex) :
      partialDerivative j (chart.normalCoordinate ∘ chart.chart.symm) point = spatialDirection j 0 := by
    rw [← chart.coordinateVector_derivative j hpoint
      ((chart.normalCoordinate_smoothAt hsource).mdifferentiableAt (by simp)),
      chart.coordinateVector_in_chart j hpoint, chart.normalCoordinate_derivative hsource]
    exact congrArg (fun vector : SpatialPoint => vector 0)
      (congrArg (fun derivative => derivative (spatialDirection j))
        (chart.chart_differentiable.comp_symm_deriv hpoint))
  calc
    _ = data.metric.inner (chart.chart.symm point)
        (data.gradient chart.normalCoordinate (chart.chart.symm point))
        (data.gradient chart.normalCoordinate (chart.chart.symm point)) := data.tangentNorm_sq _ _
    _ = mvfderiv (I := 𝓡∂ 3) chart.normalCoordinate (chart.chart.symm point)
        (data.gradient chart.normalCoordinate (chart.chart.symm point)) := data.gradient_pairing _ _ _
    _ = chart.vectorInCoordinates (data.gradient chart.normalCoordinate) point 0 :=
      chart.normalCoordinate_derivative hsource _
    _ = ∑ j, (chart.metricInCoordinates data point)⁻¹ 0 j * spatialDirection j 0 := by
      rw [chart.gradient_components data chart.normalCoordinate hpoint
        ((chart.normalCoordinate_smoothAt hsource).mdifferentiableAt (by simp))]
      simp only [coordinateGradient, hheight]
    _ = _ := by simp [spatialDirection]

theorem normalCoordinate_gradient_norm (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    data.tangentNorm (chart.chart.symm point)
        (data.gradient chart.normalCoordinate (chart.chart.symm point)) =
      Real.sqrt ((chart.metricInCoordinates data point)⁻¹ 0 0) := by
  rw [← chart.normalCoordinate_gradient_norm_sq data hpoint,
    Real.sqrt_sq (data.tangentNorm_nonneg _ _)]

theorem normalCoordinate_gradient_pairing (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (function : M → ℝ) {point : M}
    (hpoint : point ∈ chart.chart.source) :
    mvfderiv (I := 𝓡∂ 3) chart.normalCoordinate point (data.gradient function point) =
      data.tangentNorm point (data.gradient chart.normalCoordinate point) *
        mvfderiv (I := 𝓡∂ 3) function point (data.unitGradient chart.normalCoordinate point) := by
  have hpositive := data.gradient_norm_pos (chart.normalCoordinate_regular hpoint)
  rw [SmoothInitialData.unitGradient, map_smul, smul_eq_mul]
  calc
    _ = data.metric.inner point (data.gradient chart.normalCoordinate point)
        (data.gradient function point) := (data.gradient_pairing _ _ _).symm
    _ = data.metric.inner point (data.gradient function point)
        (data.gradient chart.normalCoordinate point) := data.metric.symm _ _ _
    _ = mvfderiv (I := 𝓡∂ 3) function point (data.gradient chart.normalCoordinate point) :=
      data.gradient_pairing _ _ _
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hpositive.ne', one_mul]

theorem scalar_flux_normal (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : M → ℝ) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (chart.chart.symm point)) :
    laplacianFluxVector (chart.metricInCoordinates data) (function ∘ chart.chart.symm) point 0 =
      Real.sqrt (tangentialMetric (chart.metricInCoordinates data point)).det *
        mvfderiv (I := 𝓡∂ 3) function (chart.chart.symm point)
          (data.unitGradient chart.normalCoordinate (chart.chart.symm point)) := by
  have hsource := chart.chart.map_target hpoint
  calc
    _ = Real.sqrt (chart.metricInCoordinates data point).det *
        coordinateGradient (chart.metricInCoordinates data) (function ∘ chart.chart.symm) point 0 := by
      simp only [laplacianFluxVector, coordinateGradient, weightedInverseMetric,
        Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    _ = Real.sqrt (chart.metricInCoordinates data point).det *
        chart.vectorInCoordinates (data.gradient function) point 0 := by
      rw [chart.gradient_components data function hpoint hfunction]
    _ = Real.sqrt (chart.metricInCoordinates data point).det *
        (data.tangentNorm (chart.chart.symm point)
            (data.gradient chart.normalCoordinate (chart.chart.symm point)) *
          mvfderiv (I := 𝓡∂ 3) function (chart.chart.symm point)
            (data.unitGradient chart.normalCoordinate (chart.chart.symm point))) := by
      have hcoordinate := chart.normalCoordinate_derivative hsource
        (data.gradient function (chart.chart.symm point))
      change mvfderiv (I := 𝓡∂ 3) chart.normalCoordinate (chart.chart.symm point)
          (data.gradient function (chart.chart.symm point)) =
        chart.vectorInCoordinates (data.gradient function) point 0 at hcoordinate
      rw [← hcoordinate,
        chart.normalCoordinate_gradient_pairing data function hsource]
    _ = _ := by
      rw [chart.normalCoordinate_gradient_norm data hpoint, ← mul_assoc,
        sqrt_det_mul_sqrt_inverse_normal _ (chart.metricInCoordinates_posDef data hpoint)]

end

end JSPPenrose.SmoothCoordinateChart
