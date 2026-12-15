module

public import JSPPenrose.MeanPoincareUnitBall

/-! Scale-invariant mean-subtracted Poincare inequalities on three-dimensional balls. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Convolution Topology

private theorem affine_map_volume (center : SpatialPoint) {scale : ℝ} (hscale : 0 < scale) :
    Measure.map (fun point : SpatialPoint => center + scale • point) volume =
      ENNReal.ofReal ((scale ^ 3)⁻¹) • volume := by
  have hcomposition : (fun point : SpatialPoint => center + scale • point) =
      (fun point : SpatialPoint => center + point) ∘ (fun point : SpatialPoint => scale • point) := rfl
  rw [hcomposition, ← Measure.map_map
    (g := fun point : SpatialPoint => center + point)
    (f := fun point : SpatialPoint => scale • point)
    (by fun_prop) (by fun_prop), Measure.map_addHaar_smul volume hscale.ne', Measure.map_smul,
    (measurePreserving_add_left volume center).map_eq]
  · simp only [SpatialPoint, SpatialIndex, finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.mpr (pow_pos hscale 3))]
  · exact (measurable_const.add measurable_id).aemeasurable

private theorem affine_preimage_ball (center : SpatialPoint) {scale : ℝ} (hscale : 0 < scale) :
    (fun point : SpatialPoint => center + scale • point) ⁻¹' ball center scale =
      ball (0 : SpatialPoint) 1 := by
  ext point
  simp only [mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos hscale, sub_zero]
  exact mul_lt_iff_lt_one_right hscale

theorem eLpNorm_affine_unitBall (function : SpatialPoint → ℝ) (center : SpatialPoint)
    {scale : ℝ} (hscale : 0 < scale) (exponent : ℝ≥0∞) (hfinite : exponent ≠ ∞)
    (hmeasurable : AEStronglyMeasurable function (volume.restrict (ball center scale))) :
    eLpNorm (fun point => function (center + scale • point)) exponent
        (volume.restrict (ball (0 : SpatialPoint) 1)) =
      ENNReal.ofReal ((scale ^ 3)⁻¹) ^ (1 / exponent.toReal) *
        eLpNorm function exponent (volume.restrict (ball center scale)) := by
  let affine : SpatialPoint → SpatialPoint := fun point => center + scale • point
  have hembedding : MeasurableEmbedding affine :=
    (measurableEmbedding_addLeft center).comp (measurableEmbedding_const_smul₀ hscale.ne')
  have hmap : Measure.map affine (volume.restrict (ball (0 : SpatialPoint) 1)) =
      ENNReal.ofReal ((scale ^ 3)⁻¹) • volume.restrict (ball center scale) := by
    rw [← affine_preimage_ball center hscale, ← hembedding.restrict_map,
      affine_map_volume center hscale, Measure.restrict_smul]
  change eLpNorm (function ∘ affine) exponent (volume.restrict (ball (0 : SpatialPoint) 1)) = _
  rw [← hembedding.eLpNorm_map_measure, hmap]
  simpa only [ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using
    eLpNorm_smul_measure_of_ne_top hfinite function _ hmeasurable

theorem average_affine_unitBall (function : SpatialPoint → ℝ) (center : SpatialPoint)
    {scale : ℝ} (hscale : 0 < scale) :
    (⨍ point in ball (0 : SpatialPoint) 1, function (center + scale • point)) =
      ⨍ point in ball center scale, function point := by
  have hintegral := integral_ball_affine_rescale function center hscale 1
  have hvolume := volume_ball_affine_rescale center hscale 1
  simp only [mul_one] at hintegral hvolume
  rw [setAverage_eq, setAverage_eq, hintegral]
  have hvolumeReal : volume.real (ball center scale) =
      scale ^ 3 * volume.real (ball (0 : SpatialPoint) 1) := by
    rw [measureReal_def, hvolume, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hscale.le]
    rfl
  rw [hvolumeReal, mul_inv_rev]
  simp only [smul_eq_mul]
  ring

theorem exists_mean_poincare_ball_constant :
    ∃ constant > (0 : ℝ), ∀ (function : SpatialPoint → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) function → ∀ (center : SpatialPoint) {radius : ℝ}, 0 < radius →
      ∀ (exponent : ℝ≥0∞), 1 ≤ exponent → exponent ≠ ∞ →
      eLpNorm (fun point => function point -
          ⨍ other in ball center radius, function other) exponent (volume.restrict (ball center radius)) ≤
        ENNReal.ofReal (constant * radius) *
          eLpNorm (fderiv ℝ function) exponent (volume.restrict (ball center radius)) := by
  obtain ⟨constant, hconstant, hunit⟩ := exists_mean_poincare_unitBall_constant
  refine ⟨constant, hconstant, ?_⟩
  intro function hfunction center radius hradius exponent hexponent hfinite
  let affine : SpatialPoint → SpatialPoint := fun point => center + radius • point
  let pulled : SpatialPoint → ℝ := function ∘ affine
  have haffine : ContDiff ℝ (⊤ : ℕ∞) affine := by
    have hsmul : ContDiff ℝ (⊤ : ℕ∞) (fun point : SpatialPoint => radius • point) :=
      contDiff_id.const_smul radius
    change ContDiff ℝ (⊤ : ℕ∞) (fun point : SpatialPoint => center + radius • point)
    exact contDiff_const.add hsmul
  have hpulled : ContDiff ℝ (⊤ : ℕ∞) pulled := hfunction.comp haffine
  have hderivative (point : SpatialPoint) :
      fderiv ℝ pulled point = radius • fderiv ℝ function (affine point) := by
    have houter := ((hfunction.differentiable (by simp)) (affine point)).hasFDerivAt
    have hinner : HasFDerivAt affine (radius • ContinuousLinearMap.id ℝ SpatialPoint) point := by
      simpa only [affine, Pi.smul_apply, id_eq] using
        (((hasFDerivAt_id point).const_smul radius).const_add center)
    have h := houter.comp point hinner
    have hlinear : (fderiv ℝ function (affine point)).comp
        (radius • ContinuousLinearMap.id ℝ SpatialPoint) =
        radius • fderiv ℝ function (affine point) := by
      ext vector
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
    exact h.fderiv.trans hlinear
  have hnormDerivative : (fun point => ‖fderiv ℝ pulled point‖) =
      fun point => radius * ‖fderiv ℝ function (affine point)‖ := by
    funext point
    rw [hderivative, norm_smul, Real.norm_eq_abs, abs_of_pos hradius]
  have hpullMean := average_affine_unitBall function center hradius
  have hvalue := eLpNorm_affine_unitBall
    (fun point => function point - ⨍ other in ball center radius, function other)
    center hradius exponent hfinite
    (hfunction.continuous.sub continuous_const).aestronglyMeasurable
  have hgradient := eLpNorm_affine_unitBall
    (fun point => ‖fderiv ℝ function point‖) center hradius exponent hfinite
    (hfunction.continuous_fderiv (by simp)).norm.aestronglyMeasurable
  have hunitBound := hunit pulled hpulled exponent hexponent hfinite
  rw [show (fun point => pulled point - ⨍ other in ball (0 : SpatialPoint) 1, pulled other) =
      (fun point => function (center + radius • point) - ⨍ other in ball center radius, function other) by
        funext point
        change function (center + radius • point) -
          (⨍ other in ball (0 : SpatialPoint) 1, function (center + radius • other)) = _
        rw [hpullMean]] at hunitBound
  rw [hvalue] at hunitBound
  have hscaledGradient : eLpNorm (fderiv ℝ pulled) exponent (volume.restrict (ball (0 : SpatialPoint) 1)) =
      ENNReal.ofReal radius * (ENNReal.ofReal ((radius ^ 3)⁻¹) ^ (1 / exponent.toReal) *
        eLpNorm (fderiv ℝ function) exponent (volume.restrict (ball center radius))) := by
    rw [← eLpNorm_norm _ (hpulled.continuous_fderiv (by simp)).aestronglyMeasurable,
      hnormDerivative]
    change eLpNorm (radius • (fun point => ‖fderiv ℝ function (affine point)‖)) exponent
      (volume.restrict (ball (0 : SpatialPoint) 1)) = _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hradius.le, hgradient,
      eLpNorm_norm _ (hfunction.continuous_fderiv (by simp)).aestronglyMeasurable]
  rw [hscaledGradient] at hunitBound
  have hweightPositive : 0 < ENNReal.ofReal ((radius ^ 3)⁻¹) ^ (1 / exponent.toReal) :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hradius 3))) ENNReal.ofReal_ne_top
  have hweightFinite : ENNReal.ofReal ((radius ^ 3)⁻¹) ^ (1 / exponent.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  apply (ENNReal.mul_le_mul_iff_right hweightPositive.ne' hweightFinite).mp
  calc
    _ ≤ _ := hunitBound
    _ = _ := by rw [ENNReal.ofReal_mul hconstant.le]; ac_rfl

end JSPPenrose
