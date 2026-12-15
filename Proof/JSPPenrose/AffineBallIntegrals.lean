module

public import JSPPenrose.CoordinateConstraints
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Affine changes of variables in set integrals and Euclidean balls.
The identities also apply to total Bochner integrals of nonintegrable
functions, using the convention already proved for Haar dilation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open MeasureTheory Metric Set
open scoped Pointwise

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem setIntegral_affine_rescale (measure : Measure E) [Measure.IsAddHaarMeasure measure]
    (function : E → F) (region : Set E) (center : E) {scale : ℝ}
    (hscale : 0 < scale) :
    (∫ point in region, function (center + scale • point) ∂measure) =
      (scale ^ Module.finrank ℝ E)⁻¹ •
        ∫ point in (fun other => center + scale • other) '' region,
          function point ∂measure := by
  rw [Measure.setIntegral_comp_smul_of_pos measure
    (fun point => function (center + point)) region hscale]
  have htranslation := (measurePreserving_add_left measure center).setIntegral_image_emb
    (MeasurableEquiv.addLeft center).measurableEmbedding function (scale • region)
  simpa only [← Set.image_smul, Set.image_image] using
    congrArg (fun value : F => (scale ^ Module.finrank ℝ E)⁻¹ • value) htranslation.symm

theorem image_ball_affine_rescale (center : E) {scale : ℝ} (hscale : 0 < scale)
    (radius : ℝ) :
    (fun point => center + scale • point) '' ball (0 : E) radius =
      ball center (scale * radius) := by
  change ((fun point => center + point) ∘ (fun point : E => scale • point)) ''
    ball (0 : E) radius = _
  rw [Set.image_comp, Set.image_smul, _root_.smul_ball hscale.ne',
    smul_zero, Real.norm_of_nonneg hscale.le]
  change center +ᵥ ball (0 : E) (scale * radius) = _
  simpa only [vadd_eq_add, add_zero] using
    (Metric.vadd_ball center (0 : E) (scale * radius))

theorem image_closedBall_affine_rescale (center : E) {scale : ℝ} (hscale : 0 < scale)
    (radius : ℝ) :
    (fun point => center + scale • point) '' closedBall (0 : E) radius =
      closedBall center (scale * radius) := by
  change ((fun point => center + point) ∘ (fun point : E => scale • point)) ''
    closedBall (0 : E) radius = _
  rw [Set.image_comp, Set.image_smul, _root_.smul_closedBall' hscale.ne',
    smul_zero, Real.norm_of_nonneg hscale.le]
  change center +ᵥ closedBall (0 : E) (scale * radius) = _
  simpa only [vadd_eq_add, add_zero] using
    (Metric.vadd_closedBall center (0 : E) (scale * radius))

theorem integral_ball_affine_rescale (function : SpatialPoint → F)
    (center : SpatialPoint) {scale : ℝ} (hscale : 0 < scale) (radius : ℝ) :
    (∫ point in ball (0 : SpatialPoint) radius,
      function (center + scale • point)) =
      (scale ^ 3)⁻¹ • ∫ point in ball center (scale * radius), function point := by
  rw [setIntegral_affine_rescale volume function _ center hscale,
    image_ball_affine_rescale center hscale]
  simp only [SpatialPoint, SpatialIndex, finrank_euclideanSpace_fin]

theorem integral_closedBall_affine_rescale (function : SpatialPoint → F)
    (center : SpatialPoint) {scale : ℝ} (hscale : 0 < scale) (radius : ℝ) :
    (∫ point in closedBall (0 : SpatialPoint) radius,
      function (center + scale • point)) =
      (scale ^ 3)⁻¹ • ∫ point in closedBall center (scale * radius), function point := by
  rw [setIntegral_affine_rescale volume function _ center hscale,
    image_closedBall_affine_rescale center hscale]
  simp only [SpatialPoint, SpatialIndex, finrank_euclideanSpace_fin]

theorem volume_ball_affine_rescale (center : SpatialPoint) {scale : ℝ}
    (hscale : 0 < scale) (radius : ℝ) :
    volume (ball center (scale * radius)) =
      ENNReal.ofReal scale ^ 3 * volume (ball (0 : SpatialPoint) radius) := by
  rw [EuclideanSpace.volume_ball_fin_three, EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_mul hscale.le, mul_pow]
  ac_rfl

theorem volume_closedBall_affine_rescale (center : SpatialPoint) {scale : ℝ}
    (hscale : 0 < scale) (radius : ℝ) :
    volume (closedBall center (scale * radius)) =
      ENNReal.ofReal scale ^ 3 * volume (closedBall (0 : SpatialPoint) radius) := by
  rw [EuclideanSpace.volume_closedBall_fin_three, EuclideanSpace.volume_closedBall_fin_three,
    ENNReal.ofReal_mul hscale.le, mul_pow]
  ac_rfl

end

end JSPPenrose
