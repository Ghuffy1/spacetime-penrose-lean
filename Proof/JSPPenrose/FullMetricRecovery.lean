import JSPPenrose.SeamJetBasics
import JSPPenrose.SeamMomentumFacts
import JSPPenrose.SeamCompactMargins
import JSPPenrose.FullMetricOuterMargin
import JSPPenrose.CoordinateConstraintLocality

/-!
Exact negative-side recovery for the full-metric interpolation and its
reconstructed tensor. The coordinate constraints follow from their germs.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Filter Matrix Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

theorem fullSmoothedMetric_eq_joined (reference difference joined : TensorField)
    (hequality : ∀ point : SpatialPoint, joined point = reference point + (point 0) • difference point)
    (scale : ℝ) (hscale : scale ≠ 0) (point : SpatialPoint) (hearly : scale * point 0 ≤ 1 / 2) :
    fullSmoothedMetric reference difference scale point = joined point := by
  have hweight : CollarConstraint.gaussianInterpolationWeight CollarConstraint.gaussianSmoothingCutoff
      scale (point 0) = point 0 := by
    rw [CollarConstraint.gaussianInterpolationWeight, CollarConstraint.gaussianSmoothingCutoff_eq_self hearly]
    rw [← mul_assoc, inv_mul_cancel₀ hscale, one_mul]
  rw [fullSmoothedMetric, hweight, ← hequality]

theorem fullSmoothedFields_joined_germ (reference difference joined : TensorField)
    (tensor tensorDifference : TensorField)
    (hequality : ∀ point : SpatialPoint, joined point = reference point + (point 0) • difference point)
    (left right scale : ℝ) (hleft : 0 < left) (horder : left < right) (hscale : 0 < scale)
    (point : SpatialPoint) (htime : point 0 ≤ 0) :
    fullSmoothedMetric reference difference scale =ᶠ[𝓝 point] joined ∧
    gaussianSmoothedMomentum tensor tensorDifference left right scale =ᶠ[𝓝 point]
      (fun other => tensor other + tensorDifference other) := by
  have hscaled : scale * point 0 < min (1 / 2) left :=
    lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hscale.le htime) (lt_min (by norm_num) hleft)
  have hnear : ∀ᶠ other : SpatialPoint in 𝓝 point, scale * other 0 < min (1 / 2) left :=
    (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous).continuousAt.eventually_lt
      continuousAt_const hscaled
  constructor
  · filter_upwards [hnear] with other hother
    exact fullSmoothedMetric_eq_joined reference difference joined hequality scale hscale.ne' other
      (hother.trans_le (min_le_left _ _)).le
  · filter_upwards [hnear] with other hother
    exact gaussianSmoothedMomentum_eq_joined tensor tensorDifference left right scale horder other
      (hother.trans_le (min_le_right _ _)).le

theorem fullInverseTraceReversal_congr
    {firstLeaf secondLeaf : TensorField} {firstTensor secondTensor : TensorField} {point : SpatialPoint}
    (hleaf : firstLeaf =ᶠ[𝓝 point] secondLeaf) (htensor : firstTensor =ᶠ[𝓝 point] secondTensor) :
    fullInverseTraceReversal firstLeaf firstTensor =ᶠ[𝓝 point]
      fullInverseTraceReversal secondLeaf secondTensor := by
  filter_upwards [hleaf, htensor] with other hleaf htensor
  simp only [fullInverseTraceReversal, fullReconstructedTensor, fullTensorTrace, hleaf, htensor]

theorem fullSmoothedFields_joined_constraints (reference difference joined : TensorField)
    (tensor tensorDifference : TensorField)
    (hequality : ∀ point : SpatialPoint, joined point = reference point + (point 0) • difference point)
    (left right scale : ℝ) (hleft : 0 < left) (horder : left < right) (hscale : 0 < scale)
    (point : SpatialPoint) (htime : point 0 ≤ 0) :
    let leaf := fullSmoothedMetric reference difference scale
    let momentum := gaussianSmoothedMomentum tensor tensorDifference left right scale
    energyDensity leaf (fullInverseTraceReversal leaf momentum) point -
        Real.sqrt (momentumNormSq leaf
          (fullInverseTraceReversal leaf momentum) point) =
      energyDensity joined
          (fullInverseTraceReversal joined (fun other => tensor other + tensorDifference other)) point -
        Real.sqrt (momentumNormSq joined
          (fullInverseTraceReversal joined (fun other => tensor other + tensorDifference other)) point) := by
  obtain ⟨hleaf, htensor⟩ := fullSmoothedFields_joined_germ reference difference joined tensor tensorDifference
    hequality left right scale hleft horder hscale point htime
  have hactual := fullInverseTraceReversal_congr hleaf htensor
  dsimp only
  rw [energyDensity_congr hleaf hactual, momentumNormSq_congr hleaf hactual]

end

end JSPPenrose.CollarCoordinates
