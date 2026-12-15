module

public import JSPPenrose.CoordinateLaplacian
public import JSPPenrose.BoundaryCoordinateOperator

/-!
The scalar quantities in the level-set mean-curvature formula depend
only on the metric and scalar germs in a smooth Euclidean chart.
Matching actual coordinate germs therefore transport those quantities.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Function Manifold Set
open scoped BigOperators ContDiff Manifold Topology Matrix.Norms.Elementwise

private theorem scalar_partial_germ {first second : SpatialPoint → ℝ} {point : SpatialPoint}
    (hequal : first =ᶠ[𝓝 point] second) (index : SpatialIndex) :
    partialDerivative index first =ᶠ[𝓝 point] partialDerivative index second :=
  hequal.eventuallyEq_nhds.mono (fun _ h => partialDerivative_congr h index)

private theorem scalar_coordinateHessian_eq
    {firstMetric secondMetric : TensorField} {first second : SpatialPoint → ℝ}
    {point : SpatialPoint} (hmetric : firstMetric =ᶠ[𝓝 point] secondMetric)
    (hscalar : first =ᶠ[𝓝 point] second) :
    coordinateHessian firstMetric first point = coordinateHessian secondMetric second point := by
  ext firstIndex secondIndex
  simp only [coordinateHessian, coordinateChristoffel_congr hmetric,
    partialDerivative_congr hscalar,
    partialDerivative_congr (scalar_partial_germ hscalar secondIndex)]

private theorem scalar_coordinateGradient_eq
    {firstMetric secondMetric : TensorField} {first second : SpatialPoint → ℝ}
    {point : SpatialPoint} (hmetric : firstMetric =ᶠ[𝓝 point] secondMetric)
    (hscalar : first =ᶠ[𝓝 point] second) :
    coordinateGradient firstMetric first point = coordinateGradient secondMetric second point := by
  funext index
  simp only [coordinateGradient, hmetric.eq_of_nhds, partialDerivative_congr hscalar]

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem gradientNorm_eq_scalar_coordinates (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (scalar : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar)
    {coordinate : SpatialPoint} (hcoordinate : coordinate ∈ chart.chart.target) :
    data.tangentNorm (chart.chart.symm coordinate) (data.gradient scalar (chart.chart.symm coordinate)) =
      Real.sqrt (∑ index, coordinateGradient (chart.metricInCoordinates data) (scalar ∘ chart.chart.symm)
        coordinate index * partialDerivative index (scalar ∘ chart.chart.symm) coordinate) := by
  rw [SmoothInitialData.tangentNorm, data.gradient_pairing]
  congr 1
  rw [chart.gradient_eq_coordinates data scalar hsmooth hcoordinate]
  simp only [map_sum, map_smul, smul_eq_mul,
    chart.coordinateVector_derivative _ hcoordinate (hsmooth.mdifferentiableAt (by simp))]

theorem hessianGradient_eq_scalar_coordinates (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (scalar : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar)
    {coordinate : SpatialPoint} (hcoordinate : coordinate ∈ chart.chart.target) :
    data.hessianTensor scalar (chart.chart.symm coordinate)
        (data.gradient scalar (chart.chart.symm coordinate))
        (data.gradient scalar (chart.chart.symm coordinate)) =
      ∑ first, ∑ second,
        coordinateGradient (chart.metricInCoordinates data) (scalar ∘ chart.chart.symm) coordinate first *
          (coordinateGradient (chart.metricInCoordinates data) (scalar ∘ chart.chart.symm) coordinate second *
            coordinateHessian (chart.metricInCoordinates data) (scalar ∘ chart.chart.symm) coordinate first second) := by
  simp only [chart.gradient_eq_coordinates data scalar hsmooth hcoordinate,
    map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
    chart.hessianTensor_eq_coordinates data scalar hsmooth _ _ hcoordinate]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  ring

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N]

theorem scalarGeometry_eq_of_coordinate_germs
    (firstChart : SmoothCoordinateChart M) (secondChart : SmoothCoordinateChart N)
    (firstData : SmoothInitialData M) (secondData : SmoothInitialData N)
    (firstScalar : M → ℝ) (secondScalar : N → ℝ)
    (hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ firstScalar)
    (hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ secondScalar)
    {coordinate : SpatialPoint} (hfirstTarget : coordinate ∈ firstChart.chart.target)
    (hsecondTarget : coordinate ∈ secondChart.chart.target)
    (hmetric : firstChart.metricInCoordinates firstData =ᶠ[𝓝 coordinate]
      secondChart.metricInCoordinates secondData)
    (hscalar : (firstScalar ∘ firstChart.chart.symm) =ᶠ[𝓝 coordinate]
      (secondScalar ∘ secondChart.chart.symm)) :
    firstData.laplacian firstScalar (firstChart.chart.symm coordinate) =
        secondData.laplacian secondScalar (secondChart.chart.symm coordinate) ∧
      firstData.tangentNorm (firstChart.chart.symm coordinate)
          (firstData.gradient firstScalar (firstChart.chart.symm coordinate)) =
        secondData.tangentNorm (secondChart.chart.symm coordinate)
          (secondData.gradient secondScalar (secondChart.chart.symm coordinate)) ∧
      firstData.hessianTensor firstScalar (firstChart.chart.symm coordinate)
          (firstData.unitGradient firstScalar (firstChart.chart.symm coordinate))
          (firstData.unitGradient firstScalar (firstChart.chart.symm coordinate)) =
        secondData.hessianTensor secondScalar (secondChart.chart.symm coordinate)
          (secondData.unitGradient secondScalar (secondChart.chart.symm coordinate))
          (secondData.unitGradient secondScalar (secondChart.chart.symm coordinate)) := by
  have hhessian := scalar_coordinateHessian_eq hmetric hscalar
  have hgradient := scalar_coordinateGradient_eq hmetric hscalar
  have hnorm : firstData.tangentNorm (firstChart.chart.symm coordinate)
      (firstData.gradient firstScalar (firstChart.chart.symm coordinate)) =
      secondData.tangentNorm (secondChart.chart.symm coordinate)
        (secondData.gradient secondScalar (secondChart.chart.symm coordinate)) := by
    rw [firstChart.gradientNorm_eq_scalar_coordinates firstData firstScalar hfirst hfirstTarget,
      secondChart.gradientNorm_eq_scalar_coordinates secondData secondScalar hsecond hsecondTarget]
    simp only [hgradient, partialDerivative_congr hscalar]
  have hpaired : firstData.hessianTensor firstScalar (firstChart.chart.symm coordinate)
      (firstData.gradient firstScalar (firstChart.chart.symm coordinate))
      (firstData.gradient firstScalar (firstChart.chart.symm coordinate)) =
      secondData.hessianTensor secondScalar (secondChart.chart.symm coordinate)
        (secondData.gradient secondScalar (secondChart.chart.symm coordinate))
        (secondData.gradient secondScalar (secondChart.chart.symm coordinate)) := by
    rw [firstChart.hessianGradient_eq_scalar_coordinates firstData firstScalar hfirst hfirstTarget,
      secondChart.hessianGradient_eq_scalar_coordinates secondData secondScalar hsecond hsecondTarget]
    simp only [hgradient, hhessian]
  refine ⟨?_, hnorm, ?_⟩
  · rw [firstChart.laplacian_eq_coordinates firstData firstScalar hfirst hfirstTarget,
      secondChart.laplacian_eq_coordinates secondData secondScalar hsecond hsecondTarget]
    simp only [coordinateLaplacian, tensorTrace, hmetric.eq_of_nhds, hhessian]
  · simp only [SmoothInitialData.unitGradient, map_smul, smul_apply, smul_eq_mul, hnorm, hpaired]

end SmoothCoordinateChart

end

end JSPPenrose
