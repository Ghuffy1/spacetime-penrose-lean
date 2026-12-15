import JSPPenrose.FullMetricExactIntrinsic
import JSPPenrose.LocalConstraintDensities

/-!
The exact-ended intrinsic interpolation has the local coordinate fields
used by the full-matrix strict-DEC theorem, with the same two weights.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 770000

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem fullExactSmoothedData_germs (chart : SmoothCoordinateChart M)
    (first second : SmoothInitialData M) (time : M → ℝ)
    (htime : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ time)
    (cutLeft cutRight left right scale : ℝ) (hscale : scale ≠ 0)
    (reference difference joined firstMomentum secondMomentum : TensorField)
    (hequality : ∀ point, joined point = reference point + (point 0) • difference point)
    (point : SpatialPoint) (hpoint : point ∈ chart.chart.target)
    (hfirst : chart.metricInCoordinates first =ᶠ[𝓝 point] reference)
    (hsecond : chart.metricInCoordinates second =ᶠ[𝓝 point] joined)
    (hfirstMomentum : chart.tensorComponents first.traceReversedData.secondFundamentalForm =ᶠ[𝓝 point] firstMomentum)
    (hsecondMomentum : chart.tensorComponents second.traceReversedData.secondFundamentalForm =ᶠ[𝓝 point] secondMomentum)
    (hcoordinateTime : (fun point => time (chart.chart.symm point)) =ᶠ[𝓝 point] (fun point => point 0)) :
    let metric := CollarCoordinates.fullSmoothedMetric reference
      (CollarCoordinates.fullCutoffDifference difference cutLeft cutRight) scale
    let momentum := CollarCoordinates.gaussianSmoothedMomentum firstMomentum
      (fun point => secondMomentum point - firstMomentum point) left right scale
    let data := first.fullExactSmoothedData second time htime cutLeft cutRight left right scale
    chart.metricInCoordinates data =ᶠ[𝓝 point] metric ∧
      chart.tensorInCoordinates data =ᶠ[𝓝 point] CollarCoordinates.fullInverseTraceReversal metric momentum := by
  let base := first.fullExactMomentumData second time htime cutLeft cutRight left right scale
  let metric := CollarCoordinates.fullSmoothedMetric reference
    (CollarCoordinates.fullCutoffDifference difference cutLeft cutRight) scale
  let momentum := CollarCoordinates.gaussianSmoothedMomentum firstMomentum
    (fun point => secondMomentum point - firstMomentum point) left right scale
  have htarget : ∀ᶠ other in 𝓝 point, other ∈ chart.chart.target := chart.chart.open_target.mem_nhds hpoint
  have hmetric : chart.metricInCoordinates base =ᶠ[𝓝 point] metric := by
    filter_upwards [hfirst, hsecond, hcoordinateTime] with other hfirstAt hsecondAt htimeAt
    ext row column
    change ((1 - CollarConstraint.fullExactBlendWeight cutLeft cutRight scale (time (chart.chart.symm other))) •
        first.metric.inner (chart.chart.symm other) +
      CollarConstraint.fullExactBlendWeight cutLeft cutRight scale (time (chart.chart.symm other)) •
        second.metric.inner (chart.chart.symm other))
      (chart.inverseDifferential other (spatialDirection row))
      (chart.inverseDifferential other (spatialDirection column)) = _
    change ((1 - CollarConstraint.fullExactBlendWeight cutLeft cutRight scale (time (chart.chart.symm other))) •
        chart.metricInCoordinates first other +
      CollarConstraint.fullExactBlendWeight cutLeft cutRight scale (time (chart.chart.symm other)) •
        chart.metricInCoordinates second other) row column = _
    rw [htimeAt, hfirstAt, hsecondAt]
    exact congrArg (fun matrix : CovariantTensor => matrix row column)
      (CollarCoordinates.fullExactMetric_eq_blend reference difference joined hequality
        cutLeft cutRight scale hscale other).symm
  have hmomentum : chart.tensorComponents base.secondFundamentalForm =ᶠ[𝓝 point] momentum := by
    filter_upwards [hfirstMomentum, hsecondMomentum, hcoordinateTime] with other hfirstAt hsecondAt htimeAt
    ext row column
    change chart.tensorComponents first.traceReversedData.secondFundamentalForm other row column +
        CollarConstraint.gaussianMomentumCutoff left right (scale * time (chart.chart.symm other)) *
          (chart.tensorComponents second.traceReversedData.secondFundamentalForm other row column -
            chart.tensorComponents first.traceReversedData.secondFundamentalForm other row column) = _
    simp only [hfirstAt, hsecondAt, htimeAt, momentum, CollarCoordinates.gaussianSmoothedMomentum,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine ⟨hmetric, ?_⟩
  filter_upwards [hmetric, hmomentum, htarget] with other hmetricAt hmomentumAt hother
  have htrace := chart.intrinsicTrace_eq_coordinates base base.secondFundamentalForm hother
  ext row column
  change (base.secondFundamentalForm (chart.chart.symm other) -
      (base.intrinsicTrace base.secondFundamentalForm (chart.chart.symm other) / 2) •
        base.metric.inner (chart.chart.symm other))
      (chart.inverseDifferential other (spatialDirection row))
      (chart.inverseDifferential other (spatialDirection column)) = _
  rw [htrace]
  simp only [sub_apply, smul_apply, smul_eq_mul]
  change chart.tensorComponents base.secondFundamentalForm other row column -
    (tensorTrace (chart.metricInCoordinates base) (chart.tensorComponents base.secondFundamentalForm) other / 2) *
      chart.metricInCoordinates base other row column = _
  simp only [tensorTrace, hmetricAt, hmomentumAt, CollarCoordinates.fullInverseTraceReversal,
    CollarCoordinates.fullReconstructedTensor, CollarCoordinates.fullTensorTrace,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rfl

private theorem intrinsic_sqrt_bound {x y X Y m : ℝ}
    (hx : x = X) (hy : y = Y) (h : m < X - Real.sqrt Y) :
    m < x - Real.sqrt y := by rw [hx,hy]; exact h

theorem lower_margin_of_germs (chart : SmoothCoordinateChart M) (D : SmoothInitialData M)
    {z : SpatialPoint} (hz : z ∈ chart.chart.target) {g K : TensorField}
    (h : chart.metricInCoordinates D =ᶠ[𝓝 z] g ∧ chart.tensorInCoordinates D =ᶠ[𝓝 z] K)
    {m : ℝ} (hm : m < energyDensity g K z - Real.sqrt (momentumNormSq g K z)) {p : M}
    (hp : chart.chart.symm z = p) :
    m < D.intrinsicEnergyDensity p - Real.sqrt (D.intrinsicMomentumNormSq p) := by
  subst p
  have hv := chart.constraint_densities_of_germs D hz h.1 h.2
  exact intrinsic_sqrt_bound hv.2.1 hv.2.2.2.1 hm

end

end JSPPenrose.SmoothCoordinateChart
