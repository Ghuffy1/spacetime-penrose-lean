import JSPPenrose.FullMetricIntrinsicBlend
import JSPPenrose.MomentumTraceReversal

/-!
Intrinsic interpolation of the original trace-reversed momentum tensors,
and reconstruction using the smoothed metric. The coordinate formula is
the full-matrix reconstruction used by the local strict-DEC theorem.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def fullMomentumBlend (first second : SmoothInitialData M) (time : M → ℝ)
    (left right scale : ℝ) : IntrinsicTensorField M := fun point =>
  first.traceReversedData.secondFundamentalForm point +
    CollarConstraint.gaussianMomentumCutoff left right (scale * time point) •
      (second.traceReversedData.secondFundamentalForm point -
        first.traceReversedData.secondFundamentalForm point)

theorem fullMomentumBlend_smooth (first second : SmoothInitialData M)
    (time : M → ℝ) (htime : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ time) (left right scale : ℝ) :
    ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) ∞
      (fun point => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
        point (fullMomentumBlend first second time left right scale point)) := by
  have hweight := (CollarConstraint.gaussianMomentumCutoff_smooth left right).comp_contMDiff
    ((contMDiff_const : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun _ : M => scale)).mul htime)
  exact first.traceReversedData.tensor_smooth.add_section
    (hweight.smul_section
      (second.traceReversedData.tensor_smooth.sub_section first.traceReversedData.tensor_smooth))

def fullBlendMomentumData (first second : SmoothInitialData M) (time : M → ℝ)
    (htime : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ time) (left right scale : ℝ) : SmoothInitialData M where
  metric := first.fullMetricBlend second time htime scale
  secondFundamentalForm := fullMomentumBlend first second time left right scale
  tensor_symmetric point v w := by
    simp only [fullMomentumBlend, add_apply, smul_apply, sub_apply,
      first.traceReversedData.tensor_symmetric point v w,
      second.traceReversedData.tensor_symmetric point v w]
  tensor_smooth := fullMomentumBlend_smooth first second time htime left right scale
  compact_boundary := first.compact_boundary

def fullSmoothedInitialData (first second : SmoothInitialData M) (time : M → ℝ)
    (htime : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ time) (left right scale : ℝ) : SmoothInitialData M :=
  let base := first.fullBlendMomentumData second time htime left right scale
  { base with
    secondFundamentalForm := fun point => base.secondFundamentalForm point -
      (base.intrinsicTrace base.secondFundamentalForm point / 2) • base.metric.inner point
    tensor_symmetric := fun point v w => by
      simp only [sub_apply, smul_apply, base.tensor_symmetric point v w, base.metric.symm point v w]
    tensor_smooth := by
      have htrace : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
          (base.intrinsicTrace base.secondFundamentalForm) :=
        fun point => base.intrinsicTrace_smoothAt base.tensor_smooth.contMDiffAt
      have hhalf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
          (fun point => base.intrinsicTrace base.secondFundamentalForm point / 2) := by
        simpa only [div_eq_mul_inv] using! htrace.mul
          (contMDiff_const : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun _ : M => (2 : ℝ)⁻¹))
      exact base.tensor_smooth.sub_section
        (hhalf.smul_section base.metric.contMDiff) }

theorem fullSmoothedInitialData_metric (first second : SmoothInitialData M) (time : M → ℝ)
    (htime : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ time) (left right scale : ℝ) :
    (first.fullSmoothedInitialData second time htime left right scale).metric =
      first.fullMetricBlend second time htime scale := rfl

end

end JSPPenrose.SmoothInitialData

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Filter Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem fullMomentumBlend_coordinates (chart : SmoothCoordinateChart M)
    (first second : SmoothInitialData M) (time : M → ℝ) (left right scale : ℝ)
    (point : SpatialPoint) (hpoint : point ∈ chart.chart.target) :
    chart.tensorComponents (SmoothInitialData.fullMomentumBlend first second time left right scale) point =
      CollarCoordinates.fullTraceReversedField (chart.metricInCoordinates first)
        (chart.tensorInCoordinates first) point +
        CollarConstraint.gaussianMomentumCutoff left right (scale * time (chart.chart.symm point)) •
          (CollarCoordinates.fullTraceReversedField (chart.metricInCoordinates second)
            (chart.tensorInCoordinates second) point -
          CollarCoordinates.fullTraceReversedField (chart.metricInCoordinates first)
            (chart.tensorInCoordinates first) point) := by
  have hfirstTrace := chart.intrinsicTrace_eq_coordinates first first.secondFundamentalForm hpoint
  have hsecondTrace := chart.intrinsicTrace_eq_coordinates second second.secondFundamentalForm hpoint
  ext row column
  simp only [tensorComponents, SmoothInitialData.fullMomentumBlend,
    SmoothInitialData.traceReversedData_apply, CollarCoordinates.fullTraceReversedField,
    hfirstTrace, hsecondTrace, tensorComponents_secondFundamentalForm,
    add_apply, sub_apply,
    smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, metricInCoordinates, tensorInCoordinates]

theorem fullSmoothedInitialData_coordinates (chart : SmoothCoordinateChart M)
    (first second : SmoothInitialData M) (time : M → ℝ)
    (htime : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ time) (left right scale : ℝ)
    (difference : TensorField)
    (hequality : ∀ point : SpatialPoint, chart.metricInCoordinates second point =
      chart.metricInCoordinates first point + (point 0) • difference point)
    (point : SpatialPoint) (hpoint : point ∈ chart.chart.target)
    (hcoordinateTime : time (chart.chart.symm point) = point 0) (hscale : scale ≠ 0) :
    let metric := CollarCoordinates.fullSmoothedMetric (chart.metricInCoordinates first) difference scale
    let momentum := CollarCoordinates.gaussianSmoothedMomentum
      (CollarCoordinates.fullTraceReversedField (chart.metricInCoordinates first) (chart.tensorInCoordinates first))
      (fun point => CollarCoordinates.fullTraceReversedField (chart.metricInCoordinates second)
        (chart.tensorInCoordinates second) point -
        CollarCoordinates.fullTraceReversedField (chart.metricInCoordinates first) (chart.tensorInCoordinates first) point)
      left right scale
    let data := first.fullSmoothedInitialData second time htime left right scale
    chart.metricInCoordinates data point = metric point ∧
      chart.tensorInCoordinates data point = CollarCoordinates.fullInverseTraceReversal metric momentum point := by
  let base := first.fullBlendMomentumData second time htime left right scale
  have hmetric : chart.metricInCoordinates base point =
      CollarCoordinates.fullSmoothedMetric (chart.metricInCoordinates first) difference scale point := by
    ext row column
    exact CollarCoordinates.intrinsicBlend_eq_local_interpolation chart first second time scale hscale
      difference hequality point hcoordinateTime row column
  have hmomentum := chart.fullMomentumBlend_coordinates first second time left right scale point hpoint
  rw [hcoordinateTime] at hmomentum
  have htrace := chart.intrinsicTrace_eq_coordinates base base.secondFundamentalForm hpoint
  refine ⟨hmetric, ?_⟩
  ext row column
  change (base.secondFundamentalForm (chart.chart.symm point) -
      (base.intrinsicTrace base.secondFundamentalForm (chart.chart.symm point) / 2) •
        base.metric.inner (chart.chart.symm point))
      (chart.inverseDifferential point (spatialDirection row))
      (chart.inverseDifferential point (spatialDirection column)) = _
  rw [htrace]
  have hbaseTensor : chart.tensorComponents base.secondFundamentalForm point =
      CollarCoordinates.gaussianSmoothedMomentum
        (CollarCoordinates.fullTraceReversedField (chart.metricInCoordinates first) (chart.tensorInCoordinates first))
        (fun point => CollarCoordinates.fullTraceReversedField (chart.metricInCoordinates second)
          (chart.tensorInCoordinates second) point -
          CollarCoordinates.fullTraceReversedField (chart.metricInCoordinates first) (chart.tensorInCoordinates first) point)
        left right scale point := hmomentum
  simp only [sub_apply, smul_apply, smul_eq_mul]
  change chart.tensorComponents base.secondFundamentalForm point row column -
    (tensorTrace (chart.metricInCoordinates base) (chart.tensorComponents base.secondFundamentalForm) point / 2) *
      chart.metricInCoordinates base point row column = _
  simp only [tensorTrace, hmetric, hbaseTensor, CollarCoordinates.fullInverseTraceReversal,
    CollarCoordinates.fullReconstructedTensor, CollarCoordinates.fullTensorTrace,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

end

end JSPPenrose.SmoothCoordinateChart
