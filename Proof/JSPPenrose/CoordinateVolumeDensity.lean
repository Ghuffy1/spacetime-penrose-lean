module

public import JSPPenrose.CoordinateCurvature
public import JSPPenrose.HausdorffVolume
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
The coordinate density is the metric Jacobian of the inverse differential.
The linearized change-of-volume formula follows from mathlib's norm determinant.
Identifying the nonlinear chart pushforward with this density is a further step.
-/

@[expose] public section

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff BigOperators

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The Riemannian volume density in the specified asymptotic coordinates. -/
def volumeDensity (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (x : SpatialPoint) : ℝ :=
  Real.sqrt (endChart.metricInCoordinates data x).det

theorem volumeDensity_nonneg (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (x : SpatialPoint) : 0 ≤ endChart.volumeDensity data x := Real.sqrt_nonneg _

theorem volumeDensity_pos (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    0 < endChart.volumeDensity data x :=
  Real.sqrt_pos.mpr (endChart.metricInCoordinates_posDef data hx).det_pos

@[simp] theorem volumeDensity_timeReverse (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) :
    endChart.volumeDensity data.timeReverse = endChart.volumeDensity data := rfl

set_option backward.isDefEq.respectTransparency false in
theorem metricEntry_contDiffAt (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (i j : SpatialIndex) {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    ContDiffAt ℝ ∞ (fun z => endChart.metricInCoordinates data z i j) x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint
      (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hy := endChart.chart.map_target hx
  have hentry := (endChart.coordinateVector_smoothAt i hy).inner_bundle
    (endChart.coordinateVector_smoothAt j hy)
  have hinverse := endChart.inverse_smooth.contMDiffAt (endChart.chart.open_target.mem_nhds hx)
  have hcomp := hentry.comp x hinverse
  apply ContMDiffAt.contDiffAt
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [endChart.chart.open_target.mem_nhds hx] with z hz
  change endChart.metricInCoordinates data z i j =
    data.metric.inner (endChart.chart.symm z)
      (endChart.coordinateVector i (endChart.chart.symm z))
      (endChart.coordinateVector j (endChart.chart.symm z))
  rw [endChart.coordinateVector_in_chart i hz, endChart.coordinateVector_in_chart j hz]
  rfl

theorem metricDet_contDiffAt (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    ContDiffAt ℝ ∞ (fun z => (endChart.metricInCoordinates data z).det) x := by
  classical
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun permutation _ =>
    contDiffAt_const.mul (contDiffAt_prod fun i _ =>
      endChart.metricEntry_contDiffAt data (permutation i) i hx)

theorem volumeDensity_contDiffAt (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    ContDiffAt ℝ ∞ (endChart.volumeDensity data) x :=
  (endChart.metricDet_contDiffAt data hx).sqrt
    (endChart.metricInCoordinates_posDef data hx).det_pos.ne'

theorem volumeDensity_continuousOn (endChart : AsymptoticEnd M) (data : SmoothInitialData M) :
    ContinuousOn (endChart.volumeDensity data) endChart.chart.target :=
  fun _ hx => (endChart.volumeDensity_contDiffAt data hx).continuousAt.continuousWithinAt

set_option backward.isDefEq.respectTransparency false in
/-- The inverse differential has the expected Gram-determinant Jacobian. -/
theorem inverseDifferential_normDet (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (x : SpatialPoint) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    (endChart.inverseDifferential x).toLinearMap.normDet = endChart.volumeDensity data x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let derivative := (endChart.inverseDifferential x).toLinearMap
  have hgram : Matrix.gram ℝ (fun i => derivative (EuclideanSpace.basisFun SpatialIndex ℝ i)) =
      endChart.metricInCoordinates data x := by
    ext i j
    simp only [Matrix.gram_apply, EuclideanSpace.basisFun_apply]
    rfl
  have hsquare := derivative.normDet_sq_eq_det_gram (EuclideanSpace.basisFun SpatialIndex ℝ)
  rw [hgram] at hsquare
  change derivative.normDet = Real.sqrt (endChart.metricInCoordinates data x).det
  rw [← hsquare]
  exact (Real.sqrt_sq derivative.normDet_nonneg).symm

set_option backward.isDefEq.respectTransparency false in
/-- The linearized inverse chart scales tangent-space volume by this density. -/
theorem inverseDifferential_volume (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (x : SpatialPoint) (s : Set SpatialPoint) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    letI : MeasurableSpace (SpatialTangent (endChart.chart.symm x)) := borel _
    letI : BorelSpace (SpatialTangent (endChart.chart.symm x)) := ⟨rfl⟩
    GeometricMeasure.ofDimension 3 (SpatialTangent (endChart.chart.symm x))
        (endChart.inverseDifferential x '' s) =
      ENNReal.ofReal (endChart.volumeDensity data x) * MeasureTheory.volume s := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let : MeasurableSpace (SpatialTangent (endChart.chart.symm x)) := borel _
  let : BorelSpace (SpatialTangent (endChart.chart.symm x)) := ⟨rfl⟩
  have h := (endChart.inverseDifferential x).toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume s
  rw [endChart.inverseDifferential_normDet data x] at h
  simpa only [GeometricMeasure.ofDimension, SpatialPoint, finrank_euclideanSpace_fin,
    ContinuousLinearMap.coe_coe] using h

end

end JSPPenrose.AsymptoticEnd
