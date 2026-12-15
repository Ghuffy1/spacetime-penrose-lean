import JSPPenrose.FullMetricIntrinsicMomentum
import JSPPenrose.FullMetricOuterCutoff

/-!
One intrinsic metric and momentum interpolation with a fixed outer
metric cutoff. The momentum interpolation uses the original two
trace-reversed tensors throughout the construction.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000

namespace JSPPenrose.CollarConstraint

noncomputable section

open Set
open scoped ContDiff Manifold Topology

def fullExactBlendWeight (cutLeft cutRight scale time : ℝ) : ℝ :=
  gaussianMomentumCutoff cutLeft cutRight time * fullMetricBlendWeight (scale * time)

theorem fullExactBlendWeight_smooth (cutLeft cutRight scale : ℝ) :
    ContDiff ℝ ∞ (fullExactBlendWeight cutLeft cutRight scale) :=
  (gaussianMomentumCutoff_smooth cutLeft cutRight).mul
    (fullMetricBlendWeight_contDiff.comp (contDiff_const.mul contDiff_id))

theorem fullExactBlendWeight_range (cutLeft cutRight scale time : ℝ) :
    fullExactBlendWeight cutLeft cutRight scale time ∈ Icc (0 : ℝ) 1 := by
  have houter := gaussianMomentumCutoff_range cutLeft cutRight time
  have hinner := fullMetricBlendWeight_range (scale * time)
  exact ⟨mul_nonneg houter.1 hinner.1,
    (mul_le_mul_of_nonneg_right houter.2 hinner.1).trans (by simpa only [one_mul] using hinner.2)⟩

end

end JSPPenrose.CollarConstraint

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def fullExactMetricForm (first second : SmoothInitialData M) (time : M → ℝ)
    (cutLeft cutRight scale : ℝ) (point : M) :
    SpatialTangent point →L[ℝ] SpatialTangent point →L[ℝ] ℝ :=
  (1 - CollarConstraint.fullExactBlendWeight cutLeft cutRight scale (time point)) • first.metric.inner point +
    CollarConstraint.fullExactBlendWeight cutLeft cutRight scale (time point) • second.metric.inner point

theorem fullExactMetricForm_smooth (first second : SmoothInitialData M) (time : M → ℝ)
    (htime : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ time) (cutLeft cutRight scale : ℝ) :
    ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) ∞
      (fun point => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) point
        (fullExactMetricForm first second time cutLeft cutRight scale point)) := by
  have hweight := (CollarConstraint.fullExactBlendWeight_smooth cutLeft cutRight scale).comp_contMDiff htime
  exact ((contMDiff_const.sub hweight).smul_section first.metric.contMDiff).add_section
    (hweight.smul_section second.metric.contMDiff)

theorem fullExactMetricForm_pos (first second : SmoothInitialData M) (time : M → ℝ)
    (cutLeft cutRight scale : ℝ) (point : M) (vector : SpatialTangent point) (hvector : vector ≠ 0) :
    0 < fullExactMetricForm first second time cutLeft cutRight scale point vector vector := by
  let weight := CollarConstraint.fullExactBlendWeight cutLeft cutRight scale (time point)
  have hrange := CollarConstraint.fullExactBlendWeight_range cutLeft cutRight scale (time point)
  change 0 < (1 - weight) * first.metric.inner point vector vector +
    weight * second.metric.inner point vector vector
  by_cases hone : weight = 1
  · simp only [hone, sub_self, zero_mul, one_mul, zero_add]
    exact second.metric.pos point vector hvector
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr (lt_of_le_of_ne hrange.2 hone))
        (first.metric.pos point vector hvector))
      (mul_nonneg hrange.1 (second.metric.pos point vector hvector).le)

def fullExactMetric (first second : SmoothInitialData M) (time : M → ℝ)
    (htime : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ time) (cutLeft cutRight scale : ℝ) :
    ContMDiffRiemannianMetric (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) where
  inner := fullExactMetricForm first second time cutLeft cutRight scale
  symm point v w := by
    simp only [fullExactMetricForm, add_apply, smul_apply,
      first.metric.symm point v w, second.metric.symm point v w]
  pos point vector hvector := fullExactMetricForm_pos first second time cutLeft cutRight scale point vector hvector
  isVonNBounded point := by
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨first.metric.toRiemannianMetric⟩
    exact CoordinateInitialData.positiveForm_isVonNBounded _
      (fun vector hvector => fullExactMetricForm_pos first second time cutLeft cutRight scale point vector hvector)
  contMDiff := fullExactMetricForm_smooth first second time htime cutLeft cutRight scale

def fullExactMomentumData (first second : SmoothInitialData M) (time : M → ℝ)
    (htime : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ time)
    (cutLeft cutRight left right scale : ℝ) : SmoothInitialData M :=
  { first.fullBlendMomentumData second time htime left right scale with
    metric := first.fullExactMetric second time htime cutLeft cutRight scale }

def fullExactSmoothedData (first second : SmoothInitialData M) (time : M → ℝ)
    (htime : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ time)
    (cutLeft cutRight left right scale : ℝ) : SmoothInitialData M :=
  let base := first.fullExactMomentumData second time htime cutLeft cutRight left right scale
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
      exact base.tensor_smooth.sub_section (hhalf.smul_section base.metric.contMDiff) }

end

end JSPPenrose.SmoothInitialData

namespace JSPPenrose.CollarCoordinates

noncomputable section

theorem fullExactMetric_eq_blend (reference difference joined : TensorField)
    (hequality : ∀ point, joined point = reference point + (point 0) • difference point)
    (cutLeft cutRight scale : ℝ) (hscale : scale ≠ 0) (point : SpatialPoint) :
    fullSmoothedMetric reference (fullCutoffDifference difference cutLeft cutRight) scale point =
      (1 - CollarConstraint.fullExactBlendWeight cutLeft cutRight scale (point 0)) • reference point +
        CollarConstraint.fullExactBlendWeight cutLeft cutRight scale (point 0) • joined point := by
  have hweight := CollarConstraint.fullMetricBlendWeight_mul_time (scale * point 0)
  have hweightTime : CollarConstraint.fullMetricBlendWeight (scale * point 0) * point 0 =
      scale⁻¹ * CollarConstraint.gaussianSmoothingCutoff (scale * point 0) := by
    calc
      _ = scale⁻¹ * (CollarConstraint.fullMetricBlendWeight (scale * point 0) * (scale * point 0)) := by
        field_simp [hscale]
      _ = _ := by rw [hweight]
  rw [hequality point]
  ext row column
  simp only [fullSmoothedMetric, fullCutoffDifference, CollarConstraint.fullExactBlendWeight,
    CollarConstraint.gaussianInterpolationWeight, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    _ = reference point row column +
        CollarConstraint.gaussianMomentumCutoff cutLeft cutRight (point 0) *
          (CollarConstraint.fullMetricBlendWeight (scale * point 0) * point 0) * difference point row column := by
      rw [hweightTime]
      ring
    _ = _ := by ring

end

end JSPPenrose.CollarCoordinates
