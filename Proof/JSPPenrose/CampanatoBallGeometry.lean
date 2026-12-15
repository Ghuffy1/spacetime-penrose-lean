module

public import JSPPenrose.CampanatoNormalization
public import JSPPenrose.NormalizedComparisonStep

/-!
Exact closed-ball volume ratios and the resulting normalized mean
increment. These identities use only three-dimensional Euclidean volume.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

theorem volume_real_closedBall_center (center : SpatialPoint) (radius : ℝ) :
    volume.real (closedBall center radius) = volume.real (closedBall (0 : SpatialPoint) radius) := by
  simp only [measureReal_def, EuclideanSpace.volume_closedBall_fin_three]

theorem volume_real_closedBall_mul (center : SpatialPoint) {scale : ℝ}
    (hscale : 0 < scale) (radius : ℝ) :
    volume.real (closedBall center (scale * radius)) =
      scale ^ 3 * volume.real (closedBall center radius) := by
  rw [volume_real_closedBall_affine center hscale radius, volume_real_closedBall_center center radius]

theorem closedBall_volume_ratio (center : SpatialPoint) {radius ratio : ℝ}
    (hradius : 0 < radius) (hratio : 0 < ratio) :
    volume.real (closedBall center radius) / volume.real (closedBall center (ratio * radius)) =
      (ratio ^ 3)⁻¹ := by
  rw [volume_real_closedBall_mul center hratio radius]
  have hvolume := closedBall_real_volume_positive center hradius
  field_simp [hvolume.ne', hratio.ne']

theorem closedBall_volume_sqrt_ratio (center : SpatialPoint) {radius ratio : ℝ}
    (hradius : 0 < radius) (hratio : 0 < ratio) :
    volume.real (closedBall center radius) =
      Real.sqrt ((ratio ^ 3)⁻¹) ^ 2 * volume.real (closedBall center (ratio * radius)) := by
  rw [Real.sq_sqrt (inv_nonneg.mpr (pow_nonneg hratio.le 3)),
    volume_real_closedBall_mul center hratio radius]
  field_simp [hratio.ne']

theorem comparison_radius_volume_ratio (center : SpatialPoint) {scale ratio : ℝ}
    (hscale : 0 < scale) (hratio : 0 < ratio) :
    volume.real (closedBall center (scale * 2)) /
      volume.real (closedBall center (scale * (ratio / 4096))) =
        ((ratio / 8192) ^ 3)⁻¹ := by
  have hradius : 0 < scale * 2 := by positivity
  have hq : 0 < ratio / 8192 := by positivity
  have h := closedBall_volume_ratio center hradius hq
  have hequal : ratio / 8192 * (scale * 2) = scale * (ratio / 4096) := by ring
  simpa only [hequal] using h

theorem hessian_mean_increment_closedBall
    (function : SpatialPoint → ℝ) (center : SpatialPoint) {radius ratio : ℝ}
    (hradius : 0 < radius) (hratio : 0 < ratio) (hratioOne : ratio ≤ 1)
    (hfunction : MemLp (frobeniusHessian function) 2 (volume.restrict (closedBall center radius))) :
    ‖hessianMean function (closedBall center (ratio * radius))‖ ≤
      ‖hessianMean function (closedBall center radius)‖ +
        Real.sqrt ((ratio ^ 3)⁻¹) * hessianRmsExcess function (closedBall center radius) := by
  let : IsFiniteMeasure (volume.restrict (closedBall center radius)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  let : IsFiniteMeasure (volume.restrict (closedBall center (ratio * radius))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  exact hessian_mean_increment_of_volume_ratio function
    (closedBall_subset_closedBall (by nlinarith))
    (closedBall_real_volume_positive center (mul_pos hratio hradius))
    (closedBall_real_volume_positive center hradius) hfunction
    (Real.sqrt ((ratio ^ 3)⁻¹)) (Real.sqrt_nonneg _)
    (closedBall_volume_sqrt_ratio center hradius hratio)

end

end JSPPenrose.CompactFlatHessian
