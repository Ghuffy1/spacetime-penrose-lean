import JSPPenrose.FullMetricExactIntrinsic
import JSPPenrose.MetricAffineContractions

/-!
The intrinsic exact-ended interpolation recovers each input tensor when
both scalar weights select that input. This includes all nonpositive
times and the fixed positive outer region.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 100000

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem traceReversedData_intrinsicTrace (data : SmoothInitialData M) (point : M) :
    data.intrinsicTrace data.traceReversedData.secondFundamentalForm point =
      -2 * data.intrinsicTrace data.secondFundamentalForm point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let trace := data.intrinsicTrace data.secondFundamentalForm point
  have hdimension : Module.finrank ℝ (SpatialTangent point) = 3 := by
    change Module.finrank ℝ SpatialPoint = 3
    simp [SpatialPoint]
  have hmetric : (MetricContraction.metricInnerForm : SpatialTangent point →L[ℝ] SpatialTangent point →L[ℝ] ℝ) =
      data.metric.inner point := by ext a b; rfl
  have h := MetricContraction.trace_affine_inner (data.secondFundamentalForm point) 1 (-trace)
  rw [hdimension] at h
  change MetricContraction.trace
    (data.secondFundamentalForm point - trace • data.metric.inner point) = -2 * trace
  calc
    _ = 1 * MetricContraction.trace (data.secondFundamentalForm point) + (-trace) * (3 : ℝ) := by
      rw [hmetric, one_smul] at h
      norm_num at h
      have he : data.secondFundamentalForm point - trace • data.metric.inner point =
          data.secondFundamentalForm point + -trace • data.metric.inner point := by
        ext a b
        simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
        ring
      rw [he, one_mul, neg_mul]
      exact h
    _ = _ := by change 1 * trace + (-trace) * 3 = -2 * trace; ring

theorem inverse_traceReversedData (data : SmoothInitialData M) (point : M) :
    data.traceReversedData.secondFundamentalForm point -
        (data.intrinsicTrace data.traceReversedData.secondFundamentalForm point / 2) • data.metric.inner point =
      data.secondFundamentalForm point := by
  rw [traceReversedData_intrinsicTrace]
  ext first second
  simp only [sub_apply, smul_apply, smul_eq_mul,
    traceReversedData_apply]
  ring

theorem fullExactSmoothedData_selects
    (first second selected : SmoothInitialData M) (time : M → ℝ)
    (htime : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ time)
    (cutLeft cutRight left right scale : ℝ) (point : M)
    (hmetric : fullExactMetricForm first second time cutLeft cutRight scale point = selected.metric.inner point)
    (hmomentum : fullMomentumBlend first second time left right scale point =
      selected.traceReversedData.secondFundamentalForm point) :
    (first.fullExactSmoothedData second time htime cutLeft cutRight left right scale).metric.inner point =
        selected.metric.inner point ∧
      (first.fullExactSmoothedData second time htime cutLeft cutRight left right scale).secondFundamentalForm point =
        selected.secondFundamentalForm point := by
  let base := first.fullExactMomentumData second time htime cutLeft cutRight left right scale
  have htrace : base.intrinsicTrace base.secondFundamentalForm point =
      selected.intrinsicTrace selected.traceReversedData.secondFundamentalForm point := by
    let basis : Module.Basis SpatialIndex ℝ (SpatialTangent point) :=
      (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
    have hbase : base.intrinsicTrace base.secondFundamentalForm point =
        ∑ i, ∑ j, ((Matrix.of fun i j => base.metric.inner point (basis i) (basis j)) : CovariantTensor)⁻¹ i j *
          base.secondFundamentalForm point (basis i) (basis j) := by
      let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨base.metric.toRiemannianMetric⟩
      exact MetricContraction.trace_eq_inverse_gram basis (base.secondFundamentalForm point)
    have hselected : selected.intrinsicTrace selected.traceReversedData.secondFundamentalForm point =
        ∑ i, ∑ j, ((Matrix.of fun i j => selected.metric.inner point (basis i) (basis j)) : CovariantTensor)⁻¹ i j *
          selected.traceReversedData.secondFundamentalForm point (basis i) (basis j) := by
      let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨selected.metric.toRiemannianMetric⟩
      exact MetricContraction.trace_eq_inverse_gram basis (selected.traceReversedData.secondFundamentalForm point)
    rw [hbase, hselected]
    change (∑ i, ∑ j, ((Matrix.of fun i j => fullExactMetricForm first second time cutLeft cutRight scale point
        (basis i) (basis j)) : CovariantTensor)⁻¹ i j * fullMomentumBlend first second time left right scale point
          (basis i) (basis j)) = _
    rw [hmetric, hmomentum]
  refine ⟨hmetric, ?_⟩
  change base.secondFundamentalForm point -
    (base.intrinsicTrace base.secondFundamentalForm point / 2) • base.metric.inner point = _
  change fullMomentumBlend first second time left right scale point -
    (base.intrinsicTrace base.secondFundamentalForm point / 2) •
      fullExactMetricForm first second time cutLeft cutRight scale point = _
  rw [hmomentum, htrace, hmetric, inverse_traceReversedData]

theorem fullExactSmoothedData_joined_at
    (first second : SmoothInitialData M) (time : M → ℝ)
    (htime : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ time)
    (cutLeft cutRight left right scale : ℝ) (point : M)
    (hcutOrder : cutLeft < cutRight) (horder : left < right)
    (hcutTime : time point ≤ cutLeft) (hmetricTime : scale * time point ≤ 1 / 2)
    (hmomentumTime : scale * time point ≤ left) :
    (first.fullExactSmoothedData second time htime cutLeft cutRight left right scale).metric.inner point =
        second.metric.inner point ∧
      (first.fullExactSmoothedData second time htime cutLeft cutRight left right scale).secondFundamentalForm point =
        second.secondFundamentalForm point := by
  apply fullExactSmoothedData_selects first second second time htime cutLeft cutRight left right scale point
  · ext v w
    simp only [add_apply, smul_apply, smul_eq_mul, fullExactMetricForm, CollarConstraint.fullExactBlendWeight,
      CollarConstraint.gaussianMomentumCutoff_eq_one hcutOrder hcutTime,
      CollarConstraint.fullMetricBlendWeight_eq_one hmetricTime]
    ring
  · ext v w
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, fullMomentumBlend, CollarConstraint.gaussianMomentumCutoff_eq_one horder hmomentumTime]
    ring

theorem fullExactSmoothedData_original_at
    (first second : SmoothInitialData M) (time : M → ℝ)
    (htime : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ time)
    (cutLeft cutRight left right scale : ℝ) (point : M)
    (hcutOrder : cutLeft < cutRight) (horder : left < right)
    (hcutTime : cutRight ≤ time point) (hmomentumTime : right ≤ scale * time point) :
    (first.fullExactSmoothedData second time htime cutLeft cutRight left right scale).metric.inner point =
        first.metric.inner point ∧
      (first.fullExactSmoothedData second time htime cutLeft cutRight left right scale).secondFundamentalForm point =
        first.secondFundamentalForm point := by
  apply fullExactSmoothedData_selects first second first time htime cutLeft cutRight left right scale point
  · ext v w
    simp only [add_apply, smul_apply, smul_eq_mul, fullExactMetricForm, CollarConstraint.fullExactBlendWeight,
      CollarConstraint.gaussianMomentumCutoff_eq_zero hcutOrder hcutTime]
    ring
  · ext v w
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, fullMomentumBlend, CollarConstraint.gaussianMomentumCutoff_eq_zero horder hmomentumTime]
    ring

theorem fullExactSmoothedData_joined_germs
    (first second : SmoothInitialData M) (time : M → ℝ)
    (htime : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ time)
    (cutLeft cutRight left right scale : ℝ) (point : M)
    (hcutOrder : cutLeft < cutRight) (horder : left < right)
    (hcutLeft : 0 < cutLeft) (hleft : 0 < left) (hscale : 0 < scale)
    (hpoint : time point ≤ 0) :
    ∀ᶠ other in 𝓝 point,
      (first.fullExactSmoothedData second time htime cutLeft cutRight left right scale).metric.inner other =
          second.metric.inner other ∧
        (first.fullExactSmoothedData second time htime cutLeft cutRight left right scale).secondFundamentalForm other =
          second.secondFundamentalForm other := by
  have hcut : ∀ᶠ other in 𝓝 point, time other < cutLeft :=
    htime.continuous.continuousAt.eventually_lt continuousAt_const (hpoint.trans_lt hcutLeft)
  have hscaled : scale * time point < min (1 / 2) left :=
    lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hscale.le hpoint) (lt_min (by norm_num) hleft)
  have hnear : ∀ᶠ other in 𝓝 point, scale * time other < min (1 / 2) left :=
    (continuous_const.mul htime.continuous).continuousAt.eventually_lt continuousAt_const hscaled
  filter_upwards [hcut, hnear] with other hcut hscaled
  exact fullExactSmoothedData_joined_at first second time htime cutLeft cutRight left right scale other
    hcutOrder horder hcut.le (hscaled.trans_le (min_le_left _ _)).le
    (hscaled.trans_le (min_le_right _ _)).le

theorem fullExactSmoothedData_original_germs
    (first second : SmoothInitialData M) (time : M → ℝ)
    (htime : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ time)
    (cutLeft cutRight left right scale : ℝ) (point : M)
    (hcutOrder : cutLeft < cutRight) (horder : left < right)
    (hcutTime : cutRight < time point) (hmomentumTime : right < scale * time point) :
    ∀ᶠ other in 𝓝 point,
      (first.fullExactSmoothedData second time htime cutLeft cutRight left right scale).metric.inner other =
          first.metric.inner other ∧
        (first.fullExactSmoothedData second time htime cutLeft cutRight left right scale).secondFundamentalForm other =
          first.secondFundamentalForm other := by
  have hcut : ∀ᶠ other in 𝓝 point, cutRight < time other :=
    continuousAt_const.eventually_lt htime.continuous.continuousAt hcutTime
  have hscaled : ∀ᶠ other in 𝓝 point, right < scale * time other :=
    continuousAt_const.eventually_lt (continuous_const.mul htime.continuous).continuousAt hmomentumTime
  filter_upwards [hcut, hscaled] with other hcut hscaled
  exact fullExactSmoothedData_original_at first second time htime cutLeft cutRight left right scale other
    hcutOrder horder hcut.le hscaled.le

end

end JSPPenrose.SmoothInitialData
