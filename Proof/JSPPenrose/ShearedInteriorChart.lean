module

public import JSPPenrose.BoundaryShearCoordinates
public import JSPPenrose.ScalarWeakForm

/-!
Composition of the original interior chart with a smooth Euclidean local
coordinate change. The inverse parametrization is the original inverse
chart composed with the forward Euclidean map.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.SmoothCoordinateChart

open Filter Manifold Matrix Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def changeCoordinates (original : SmoothCoordinateChart M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hforward : ContDiffOn ℝ ∞ change change.source)
    (hinverse : ContDiffOn ℝ ∞ change.symm change.target) : SmoothCoordinateChart M where
  chart := original.chart.trans change.symm
  chart_smooth := by
    change ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞ (change.symm ∘ original.chart)
      (original.chart.source ∩ original.chart ⁻¹' change.target)
    exact hinverse.contMDiffOn.comp (original.chart_smooth.mono inter_subset_left) inter_subset_right
  inverse_smooth := by
    change ContMDiffOn 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞ (original.chart.symm ∘ change)
      (change.source ∩ change ⁻¹' original.chart.target)
    exact original.inverse_smooth.comp (hforward.contMDiffOn.mono inter_subset_left) inter_subset_right

theorem changeCoordinates_inverse (original : SmoothCoordinateChart M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hforward : ContDiffOn ℝ ∞ change change.source)
    (hinverse : ContDiffOn ℝ ∞ change.symm change.target) :
    ((original.changeCoordinates change hforward hinverse).chart.symm : SpatialPoint → M) =
      original.chart.symm ∘ change := rfl

theorem changeCoordinates_inverseDifferential (original : SmoothCoordinateChart M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hforward : ContDiffOn ℝ ∞ change change.source)
    (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    {point : SpatialPoint}
    (hpoint : point ∈ (original.changeCoordinates change hforward hinverse).chart.target) :
    (original.changeCoordinates change hforward hinverse).inverseDifferential point =
      (original.inverseDifferential (change point)).comp (fderiv ℝ change point) := by
  have hsource : point ∈ change.source := hpoint.1
  have htarget : change point ∈ original.chart.target := hpoint.2
  have hchange : DifferentiableAt ℝ change point :=
    ((hforward point hsource).contDiffAt (change.open_source.mem_nhds hsource)).differentiableAt (by simp)
  have houter := original.inverse_smooth.mdifferentiableOn (by simp)
    (change point) htarget
  have houterAt := houter.mdifferentiableAt (original.chart.open_target.mem_nhds htarget)
  unfold inverseDifferential
  rw [changeCoordinates_inverse]
  rw [mfderiv_comp point houterAt hchange.mdifferentiableAt, mfderiv_eq_fderiv]
  ext vector
  rfl

theorem changeCoordinates_metric (original : SmoothCoordinateChart M)
    (data : SmoothInitialData M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hforward : ContDiffOn ℝ ∞ change change.source)
    (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    {point : SpatialPoint}
    (hpoint : point ∈ (original.changeCoordinates change hforward hinverse).chart.target) :
    (original.changeCoordinates change hforward hinverse).metricInCoordinates data point =
      (BoundaryShear.derivativeMatrix (fderiv ℝ change point))ᵀ *
        original.metricInCoordinates data (change point) *
          BoundaryShear.derivativeMatrix (fderiv ℝ change point) := by
  ext row column
  rw [metricInCoordinates, changeCoordinates_inverseDifferential original change hforward hinverse hpoint]
  change data.metric.inner (original.chart.symm (change point))
    (original.inverseDifferential (change point) (fderiv ℝ change point (spatialDirection row)))
    (original.inverseDifferential (change point) (fderiv ℝ change point (spatialDirection column))) = _
  rw [metric_pairing_inverseDifferential, Matrix.inner_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.transpose_apply, BoundaryShear.derivativeMatrix_apply,
    Finset.mul_sum, Finset.sum_mul, spatialDirection]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  ring

end JSPPenrose.SmoothCoordinateChart

namespace JSPPenrose.BoundaryPoint

open Filter Manifold Set
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem shearedInterior_metric (center : BoundaryPoint M) (data : SmoothInitialData M)
    (coefficient : SpatialPoint → SpatialPoint)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0 coefficient)
    (hforward : ContDiffOn ℝ ∞ change change.source)
    (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    {point : SpatialPoint}
    (hpoint : point ∈ ((interiorSmoothCoordinateChart center.val).changeCoordinates change hforward hinverse).chart.target)
    (hcoefficient : DifferentiableAt ℝ coefficient point) :
    ((interiorSmoothCoordinateChart center.val).changeCoordinates change hforward hinverse).metricInCoordinates data point =
      BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data) point := by
  rw [SmoothCoordinateChart.changeCoordinates_metric _ data change hforward hinverse hpoint]
  have hderivative : fderiv ℝ change point = BoundaryShear.shearDerivative 0 coefficient point := by
    rw [hformula]
    exact (BoundaryShear.shearMap_hasFDerivAt 0 hcoefficient).fderiv
  have hmetric : (interiorSmoothCoordinateChart center.val).metricInCoordinates data (change point) =
      metricInBoundaryCoordinates center data (change point) :=
    (metricInBoundaryCoordinates_eq_interior center data hpoint.2).symm
  rw [hderivative, hmetric, hformula]
  rfl

theorem shearedInterior_laplacian (center : BoundaryPoint M) (data : SmoothInitialData M)
    (coefficient : SpatialPoint → SpatialPoint)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0 coefficient)
    (hforward : ContDiffOn ℝ ∞ change change.source)
    (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    (hcoefficient : ContDiffOn ℝ ∞ coefficient change.source)
    (function : M → ℝ) {point : SpatialPoint}
    (hpoint : point ∈ ((interiorSmoothCoordinateChart center.val).changeCoordinates change hforward hinverse).chart.target)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function
      (shearParametrization center coefficient point)) :
    data.laplacian function (shearParametrization center coefficient point) =
      coordinateLaplacian
        (BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data))
        (function ∘ shearParametrization center coefficient) point := by
  let coordinateChart := (interiorSmoothCoordinateChart center.val).changeCoordinates change hforward hinverse
  have hinverseFormula : (coordinateChart.chart.symm : SpatialPoint → M) = shearParametrization center coefficient := by
    rw [SmoothCoordinateChart.changeCoordinates_inverse, hformula]
    rfl
  have hlocal : coordinateChart.metricInCoordinates data =ᶠ[𝓝 point]
      BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data) := by
    filter_upwards [coordinateChart.chart.open_target.mem_nhds hpoint] with other hother
    exact shearedInterior_metric center data coefficient change hformula hforward hinverse hother
      (((hcoefficient other hother.1).contDiffAt (change.open_source.mem_nhds hother.1)).differentiableAt (by simp))
  have hfunction' : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (coordinateChart.chart.symm point) := by
    rwa [hinverseFormula]
  have hlaplacian := coordinateChart.laplacian_eq_coordinates_of_contMDiffAt_two data function hpoint hfunction'
  rw [hinverseFormula] at hlaplacian
  rw [hlaplacian]
  unfold coordinateLaplacian tensorTrace coordinateHessian
  simp only [hlocal.eq_of_nhds, coordinateChristoffel_congr hlocal]

end JSPPenrose.BoundaryPoint
