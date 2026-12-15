import JSPPenrose.FullMetricLocalExactData
import JSPPenrose.CoordinateInitialData

/-!
The coordinate interpolation coefficient extends smoothly through time zero.
It defines the same interpolation of intrinsic tensor sections in every
chart that uses the prescribed time function.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace JSPPenrose.CollarConstraint

noncomputable section

open MeasureTheory Set
open scoped ContDiff Interval

def fullMetricBlendWeight (time : ℝ) : ℝ :=
  smoothDividedDifference (fun parameter (_ : ℝ) => gaussianSmoothingCutoff parameter) time 0

theorem fullMetricBlendWeight_contDiff : ContDiff ℝ ∞ fullMetricBlendWeight := by
  have h := smoothDividedDifference_smooth (fun parameter (_ : ℝ) => gaussianSmoothingCutoff parameter)
    (gaussianSmoothingCutoff_smooth.comp contDiff_fst)
  have hp : ContDiff ℝ ∞ (fun t : ℝ => (t,(0:ℝ))) := contDiff_id.prodMk contDiff_const
  have ha := h.comp hp
  exact ha

theorem fullMetricBlendWeight_mul_time (time : ℝ) :
    fullMetricBlendWeight time * time = gaussianSmoothingCutoff time := by
  have h := time_smul_smoothDividedDifference_of_zero
    (fun parameter (_ : ℝ) => gaussianSmoothingCutoff parameter)
    (gaussianSmoothingCutoff_smooth.comp contDiff_fst)
    (fun _ => gaussianSmoothingCutoff_eq_self (by norm_num : (0 : ℝ) ≤ 1 / 2)) time 0
  simpa only [fullMetricBlendWeight, smul_eq_mul, mul_comm] using h

theorem fullMetricBlendWeight_eq_one {time : ℝ} (htime : time ≤ 1 / 2) :
    fullMetricBlendWeight time = 1 := by
  by_cases hzero : time = 0
  · subst time
    simp only [fullMetricBlendWeight, smoothDividedDifference_zero]
    rw [gaussianSmoothingCutoff_deriv, gaussianCutoffWeight_eq_one (by norm_num)]
  · have h := fullMetricBlendWeight_mul_time time
    rw [gaussianSmoothingCutoff_eq_self htime] at h
    exact mul_right_cancel₀ hzero (by simpa only [one_mul] using h)

theorem fullMetricBlendWeight_range (time : ℝ) : fullMetricBlendWeight time ∈ Icc (0 : ℝ) 1 := by
  by_cases hleft : time ≤ 1 / 2
  · rw [fullMetricBlendWeight_eq_one hleft]
    exact ⟨zero_le_one, le_rfl⟩
  · have htime : 0 < time := lt_trans (by norm_num) (lt_of_not_ge hleft)
    have hproduct := fullMetricBlendWeight_mul_time time
    have hnonnegative := (gaussianSmoothingCutoff_range_of_nonneg htime.le).1
    have hbound : gaussianSmoothingCutoff time ≤ time := by
      have hintegral := intervalIntegral.integral_mono (μ := volume)
        (a := (1 / 2 : ℝ)) (b := time) (g := fun _ : ℝ => 1) (le_of_not_ge hleft)
        (gaussianCutoffWeight_smooth.continuous.intervalIntegrable (1 / 2) time)
        (continuous_const.intervalIntegrable (1 / 2) time)
        (fun other => (gaussianCutoffWeight_range other).2)
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hintegral
      dsimp only [gaussianSmoothingCutoff]
      linarith only [hintegral]
    constructor
    · exact (mul_nonneg_iff_of_pos_right htime).mp (by rw [hproduct]; exact hnonnegative)
    · exact (mul_le_mul_iff_left₀ htime).mp (by simpa only [one_mul, hproduct] using hbound)

end

end JSPPenrose.CollarConstraint

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def fullMetricBlendForm (first second : SmoothInitialData M) (time : M → ℝ) (scale : ℝ)
    (point : M) : SpatialTangent point →L[ℝ] SpatialTangent point →L[ℝ] ℝ :=
  (1 - CollarConstraint.fullMetricBlendWeight (scale * time point)) • first.metric.inner point +
    CollarConstraint.fullMetricBlendWeight (scale * time point) • second.metric.inner point

theorem fullMetricBlendForm_smooth (first second : SmoothInitialData M)
    (time : M → ℝ) (htime : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ time) (scale : ℝ) :
    ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) ∞
      (fun point => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
        point (fullMetricBlendForm first second time scale point)) := by
  have hweight := CollarConstraint.fullMetricBlendWeight_contDiff.comp_contMDiff
    ((contMDiff_const : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun _ : M => scale)).mul htime)
  exact ((contMDiff_const.sub hweight).smul_section first.metric.contMDiff).add_section
    (hweight.smul_section second.metric.contMDiff)

theorem fullMetricBlendForm_pos (first second : SmoothInitialData M)
    (time : M → ℝ) (scale : ℝ) (point : M) (vector : SpatialTangent point) (hvector : vector ≠ 0) :
    0 < fullMetricBlendForm first second time scale point vector vector := by
  let weight := CollarConstraint.fullMetricBlendWeight (scale * time point)
  have hrange := CollarConstraint.fullMetricBlendWeight_range (scale * time point)
  change 0 < (1 - weight) * first.metric.inner point vector vector +
    weight * second.metric.inner point vector vector
  by_cases hweight : weight = 1
  · simp only [hweight, sub_self, zero_mul, one_mul, zero_add]
    exact second.metric.pos point vector hvector
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr (lt_of_le_of_ne hrange.2 hweight))
        (first.metric.pos point vector hvector))
      (mul_nonneg hrange.1 (second.metric.pos point vector hvector).le)

def fullMetricBlend (first second : SmoothInitialData M) (time : M → ℝ)
    (htime : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ time) (scale : ℝ) :
    ContMDiffRiemannianMetric (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) where
  inner := fullMetricBlendForm first second time scale
  symm point v w := by
    simp only [fullMetricBlendForm, add_apply,
      smul_apply,
      first.metric.symm point v w, second.metric.symm point v w]
  pos point vector hvector := fullMetricBlendForm_pos first second time scale point vector hvector
  isVonNBounded point := by
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨first.metric.toRiemannianMetric⟩
    exact CoordinateInitialData.positiveForm_isVonNBounded _
      (fun vector hvector => fullMetricBlendForm_pos first second time scale point vector hvector)
  contMDiff := fullMetricBlendForm_smooth first second time htime scale

end

end JSPPenrose.SmoothInitialData

namespace JSPPenrose.CollarCoordinates

noncomputable section

open scoped ContDiff Manifold

theorem fullSmoothedMetric_eq_blend (reference difference joined : TensorField)
    (hequality : ∀ point : SpatialPoint, joined point = reference point + (point 0) • difference point)
    (scale : ℝ) (hscale : scale ≠ 0) (point : SpatialPoint) :
    fullSmoothedMetric reference difference scale point =
      (1 - CollarConstraint.fullMetricBlendWeight (scale * point 0)) • reference point +
        CollarConstraint.fullMetricBlendWeight (scale * point 0) • joined point := by
  rw [hequality point]
  have h := CollarConstraint.fullMetricBlendWeight_mul_time (scale * point 0)
  have hweight : CollarConstraint.fullMetricBlendWeight (scale * point 0) * point 0 =
      scale⁻¹ * CollarConstraint.gaussianSmoothingCutoff (scale * point 0) := by
    calc
      _ = scale⁻¹ * (CollarConstraint.fullMetricBlendWeight (scale * point 0) * (scale * point 0)) := by
        field_simp [hscale]
      _ = _ := by rw [h]
  ext row column
  simp only [fullSmoothedMetric, CollarConstraint.gaussianInterpolationWeight,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    _ = reference point row column +
        (CollarConstraint.fullMetricBlendWeight (scale * point 0) * point 0) * difference point row column := by
      rw [hweight]
    _ = _ := by ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem intrinsicBlend_coordinate_metric (chart : SmoothCoordinateChart M)
    (first second : SmoothInitialData M) (time : M → ℝ) (scale : ℝ)
    (point : SpatialPoint) (row column : SpatialIndex) :
    SmoothInitialData.fullMetricBlendForm first second time scale (chart.chart.symm point)
        (chart.inverseDifferential point (spatialDirection row))
        (chart.inverseDifferential point (spatialDirection column)) =
      ((1 - CollarConstraint.fullMetricBlendWeight (scale * time (chart.chart.symm point))) •
        chart.metricInCoordinates first point +
      CollarConstraint.fullMetricBlendWeight (scale * time (chart.chart.symm point)) •
        chart.metricInCoordinates second point) row column := rfl

theorem intrinsicBlend_eq_local_interpolation (chart : SmoothCoordinateChart M)
    (first second : SmoothInitialData M) (time : M → ℝ) (scale : ℝ) (hscale : scale ≠ 0)
    (difference : TensorField)
    (hequality : ∀ point : SpatialPoint, chart.metricInCoordinates second point =
      chart.metricInCoordinates first point + (point 0) • difference point)
    (point : SpatialPoint) (htime : time (chart.chart.symm point) = point 0)
    (row column : SpatialIndex) :
    SmoothInitialData.fullMetricBlendForm first second time scale (chart.chart.symm point)
        (chart.inverseDifferential point (spatialDirection row))
        (chart.inverseDifferential point (spatialDirection column)) =
      fullSmoothedMetric (chart.metricInCoordinates first) difference scale point row column := by
  rw [intrinsicBlend_coordinate_metric, htime]
  exact congrArg (fun matrix : CovariantTensor => matrix row column)
    (fullSmoothedMetric_eq_blend (chart.metricInCoordinates first) difference
      (chart.metricInCoordinates second) hequality scale hscale point).symm

end

end JSPPenrose.CollarCoordinates
