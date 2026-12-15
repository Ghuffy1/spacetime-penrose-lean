module

public import JSPPenrose.InteriorEllipticChart
public import JSPPenrose.HausdorffVolume
public import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
The metric determinant density in any smooth Euclidean coordinate chart
is the norm determinant of its actual inverse differential. These
identities are local and require no asymptotic end condition.
-/

@[expose] public section

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff BigOperators

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def volumeDensity (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (point : SpatialPoint) : ℝ :=
  Real.sqrt (chart.metricInCoordinates data point).det

theorem volumeDensity_nonneg (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (point : SpatialPoint) : 0 ≤ chart.volumeDensity data point := Real.sqrt_nonneg _

theorem volumeDensity_pos (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    0 < chart.volumeDensity data point :=
  Real.sqrt_pos.mpr (chart.metricInCoordinates_posDef data hpoint).det_pos

set_option backward.isDefEq.respectTransparency false in
theorem volumeDensity_contDiffAt (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    ContDiffAt ℝ ∞ (chart.volumeDensity data) point := by
  have hmetric := chart.metricInCoordinates_contDiffAt data hpoint
  have hdet : ContDiffAt ℝ ∞ (fun other => (chart.metricInCoordinates data other).det) point := by
    classical
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun permutation _ =>
      contDiffAt_const.mul (contDiffAt_prod fun index _ =>
        chart.metricEntry_contDiffAt data (permutation index) index hpoint)
  exact hdet.sqrt (chart.metricInCoordinates_posDef data hpoint).det_pos.ne'

theorem volumeDensity_continuousOn (chart : SmoothCoordinateChart M) (data : SmoothInitialData M) :
    ContinuousOn (chart.volumeDensity data) chart.chart.target :=
  fun _ hpoint => (chart.volumeDensity_contDiffAt data hpoint).continuousAt.continuousWithinAt

set_option backward.isDefEq.respectTransparency false in
theorem inverseDifferential_normDet (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (point : SpatialPoint) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    (chart.inverseDifferential point).toLinearMap.normDet = chart.volumeDensity data point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let derivative := (chart.inverseDifferential point).toLinearMap
  have hgram : Matrix.gram ℝ (fun index => derivative (EuclideanSpace.basisFun SpatialIndex ℝ index)) =
      chart.metricInCoordinates data point := by
    ext first second
    simp only [Matrix.gram_apply, EuclideanSpace.basisFun_apply]
    rfl
  have hsquare := derivative.normDet_sq_eq_det_gram (EuclideanSpace.basisFun SpatialIndex ℝ)
  rw [hgram] at hsquare
  change derivative.normDet = Real.sqrt (chart.metricInCoordinates data point).det
  rw [← hsquare]
  exact (Real.sqrt_sq derivative.normDet_nonneg).symm

end

end JSPPenrose.SmoothCoordinateChart
