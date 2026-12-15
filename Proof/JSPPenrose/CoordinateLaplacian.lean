module

public import JSPPenrose.ConformalPenroseLimit

/-!
The coordinate Hessian, Laplacian and gradient agree with the intrinsic
operators of the specified initial-data metric on every smooth Euclidean chart.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle FiberBundle Filter Manifold Module
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

def coordinateHessian (metric : TensorField) (function : SpatialPoint → ℝ) : TensorField :=
  fun point i j => partialDerivative i (partialDerivative j function) point -
    ∑ a, coordinateChristoffel metric point a i j * partialDerivative a function point

def coordinateLaplacian (metric : TensorField) (function : SpatialPoint → ℝ) (point : SpatialPoint) : ℝ :=
  tensorTrace metric (coordinateHessian metric function) point

def coordinateGradient (metric : TensorField) (function : SpatialPoint → ℝ) : SpatialPoint → CartesianPoint :=
  fun point i => ∑ j, (metric point)⁻¹ i j * partialDerivative j function point

theorem coordinateGradient_contDiffAt {metric : TensorField} {function : SpatialPoint → ℝ}
    {point : SpatialPoint} (hmetric : ContDiffAt ℝ ∞ metric point)
    (hfunction : ContDiffAt ℝ ∞ function point) (hdet : (metric point).det ≠ 0) :
    ContDiffAt ℝ ∞ (coordinateGradient metric function) point := by
  have hinverse := contDiffAt_tensor_inverse hmetric hdet
  apply contDiffAt_pi.mpr
  intro i
  apply ContDiffAt.sum
  intro j _
  exact ((tensorEntryMap i j).contDiff.contDiffAt.comp point hinverse).mul
    ((hfunction.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem scalar_secondDerivative_inCoordinates (coordinateChart : SmoothCoordinateChart M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (i j : SpatialIndex)
    {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target) :
    mvfderiv (I := 𝓡∂ 3)
        (fun y => mvfderiv (I := 𝓡∂ 3) function y (coordinateChart.coordinateVector j y))
        (coordinateChart.chart.symm point) (coordinateChart.coordinateVector i (coordinateChart.chart.symm point)) =
      partialDerivative i (partialDerivative j (function ∘ coordinateChart.chart.symm)) point := by
  have hvector := coordinateChart.coordinateVector_smoothAt j (coordinateChart.chart.map_target hpoint)
  have hderivative := hsmooth.contMDiffAt.mvfderiv hvector (by simp)
  apply coordinateChart.coordinateVector_derivative_of_eq i hpoint (hderivative.mdifferentiableAt (by simp))
  intro coordinate hcoordinate
  exact coordinateChart.coordinateVector_derivative j hcoordinate (hsmooth.mdifferentiableAt (by simp))

theorem hessianTensor_eq_coordinates (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (i j : SpatialIndex) {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target) :
    data.hessianTensor function (coordinateChart.chart.symm point)
        (coordinateChart.coordinateVector i (coordinateChart.chart.symm point))
        (coordinateChart.coordinateVector j (coordinateChart.chart.symm point)) =
      coordinateHessian (coordinateChart.metricInCoordinates data) (function ∘ coordinateChart.chart.symm) point i j := by
  have hvector := (coordinateChart.coordinateVector_smoothAt j (coordinateChart.chart.map_target hpoint)).mdifferentiableAt (by simp)
  rw [data.hessianTensor_apply_of_field hsmooth.contMDiffAt hvector,
    coordinateChart.scalar_secondDerivative_inCoordinates function hsmooth i j hpoint,
    coordinateChart.connection_coordinate_formula data i j hpoint]
  simp only [map_sum, map_smul, smul_eq_mul, coordinateHessian]
  apply congrArg (fun value => partialDerivative i (partialDerivative j (function ∘ coordinateChart.chart.symm)) point - value)
  apply Finset.sum_congr rfl
  intro a _
  rw [coordinateChart.coordinateVector_derivative a hpoint (hsmooth.mdifferentiableAt (by simp))]

theorem laplacian_eq_coordinates (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target) :
    data.laplacian function (coordinateChart.chart.symm point) =
      coordinateLaplacian (coordinateChart.metricInCoordinates data) (function ∘ coordinateChart.chart.symm) point := by
  rw [SmoothInitialData.laplacian, coordinateChart.intrinsicTrace_eq_coordinates data _ hpoint]
  simp only [tensorTrace, tensorComponents, coordinateLaplacian]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← coordinateChart.coordinateVector_in_chart i hpoint, ← coordinateChart.coordinateVector_in_chart j hpoint,
    coordinateChart.hessianTensor_eq_coordinates data function hsmooth i j hpoint]

theorem gradient_eq_coordinates (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target) :
    data.gradient function (coordinateChart.chart.symm point) =
      ∑ i, coordinateGradient (coordinateChart.metricInCoordinates data) (function ∘ coordinateChart.chart.symm) point i •
        coordinateChart.coordinateVector i (coordinateChart.chart.symm point) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let basis := coordinateChart.coordinateBasis hpoint
  have hrepr (i : SpatialIndex) : basis.repr (data.gradient function (coordinateChart.chart.symm point)) i =
      coordinateGradient (coordinateChart.metricInCoordinates data) (function ∘ coordinateChart.chart.symm) point i := by
    rw [congrFun (MetricContraction.basis_repr_eq_inverse_gram basis
      (data.gradient function (coordinateChart.chart.symm point))) i]
    rw [coordinateChart.gram_coordinateBasis data hpoint]
    simp only [Matrix.mulVec, dotProduct, coordinateGradient,
      basis, ← coordinateChart.coordinateVector_eq_basis]
    apply Finset.sum_congr rfl
    intro j _
    change (coordinateChart.metricInCoordinates data point)⁻¹ i j *
      data.metric.inner (coordinateChart.chart.symm point) (data.gradient function (coordinateChart.chart.symm point))
        (coordinateChart.coordinateVector j (coordinateChart.chart.symm point)) = _
    rw [data.gradient_pairing,
      coordinateChart.coordinateVector_derivative j hpoint (hsmooth.mdifferentiableAt (by simp))]
  rw [← basis.sum_repr (data.gradient function (coordinateChart.chart.symm point))]
  simp only [hrepr, basis, ← coordinateChart.coordinateVector_eq_basis]

end SmoothCoordinateChart

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem scalar_secondDerivative_inCoordinates (endChart : AsymptoticEnd M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (i j : SpatialIndex)
    {point : SpatialPoint} (hpoint : point ∈ endChart.chart.target) :
    mvfderiv (I := 𝓡∂ 3)
        (fun y => mvfderiv (I := 𝓡∂ 3) function y (endChart.coordinateVector j y))
        (endChart.chart.symm point) (endChart.coordinateVector i (endChart.chart.symm point)) =
      partialDerivative i (partialDerivative j (function ∘ endChart.chart.symm)) point :=
  SmoothCoordinateChart.scalar_secondDerivative_inCoordinates
    (coordinateChart := endChart.toSmoothCoordinateChart) (function := function)
    (hsmooth := hsmooth) (i := i) (j := j) (point := point) (hpoint := hpoint)

theorem hessianTensor_eq_coordinates (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (i j : SpatialIndex) {point : SpatialPoint} (hpoint : point ∈ endChart.chart.target) :
    data.hessianTensor function (endChart.chart.symm point)
        (endChart.coordinateVector i (endChart.chart.symm point))
        (endChart.coordinateVector j (endChart.chart.symm point)) =
      coordinateHessian (endChart.metricInCoordinates data) (function ∘ endChart.chart.symm) point i j :=
  SmoothCoordinateChart.hessianTensor_eq_coordinates
    (coordinateChart := endChart.toSmoothCoordinateChart) (data := data) (function := function)
    (hsmooth := hsmooth) (i := i) (j := j) (point := point) (hpoint := hpoint)

theorem laplacian_eq_coordinates (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    {point : SpatialPoint} (hpoint : point ∈ endChart.chart.target) :
    data.laplacian function (endChart.chart.symm point) =
      coordinateLaplacian (endChart.metricInCoordinates data) (function ∘ endChart.chart.symm) point :=
  SmoothCoordinateChart.laplacian_eq_coordinates
    (coordinateChart := endChart.toSmoothCoordinateChart) (data := data) (function := function)
    (hsmooth := hsmooth) (point := point) (hpoint := hpoint)

theorem gradient_eq_coordinates (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    {point : SpatialPoint} (hpoint : point ∈ endChart.chart.target) :
    data.gradient function (endChart.chart.symm point) =
      ∑ i, coordinateGradient (endChart.metricInCoordinates data) (function ∘ endChart.chart.symm) point i •
        endChart.coordinateVector i (endChart.chart.symm point) :=
  SmoothCoordinateChart.gradient_eq_coordinates
    (coordinateChart := endChart.toSmoothCoordinateChart) (data := data) (function := function)
    (hsmooth := hsmooth) (point := point) (hpoint := hpoint)

end AsymptoticEnd


end

end JSPPenrose
