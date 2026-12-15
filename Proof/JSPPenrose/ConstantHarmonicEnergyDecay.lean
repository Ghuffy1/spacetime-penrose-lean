module

public import JSPPenrose.ConstantHarmonicGradientBound
public import PoissonPorts.GradientRescaling

/-! The gradient energy of a constant-coefficient harmonic scalar decays with volume. -/

@[expose] public section

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem exists_uniform_constant_harmonic_energy_decay
    (ellipticity operatorBound : ℝ) (hellipticity : 0 < ellipticity)
    (hoperatorBound : 0 ≤ operatorBound) :
    ∃ constant ≥ (0 : ℝ), ∀ (matrix : CovariantTensor) (function : SpatialPoint → ℝ)
      (center : SpatialPoint) {scale : ℝ}, 0 < scale →
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        inner ℝ (Elliptic.matrixCLM matrix vector) vector) →
      ‖Elliptic.matrixCLM matrix‖ ≤ operatorBound →
      (∀ point ∈ closedBall center (2 * scale), ContDiffAt ℝ (⊤ : ℕ∞) function point) →
      (∀ point ∈ closedBall center (2 * scale),
        principalValue (fun _ => matrix) function point = 0) →
      ∀ {ratio : ℝ}, 0 ≤ ratio → ratio ≤ 1 / 4 →
      (∫ point in closedBall center (scale * ratio), ‖gradient function point‖ ^ 2) ≤
        constant * ratio ^ 3 *
          ∫ point in closedBall center (2 * scale), ‖gradient function point‖ ^ 2 := by
  obtain ⟨pointwise, hpointwise, hgradient⟩ :=
    exists_uniform_constant_harmonic_gradient_bound ellipticity operatorBound
      hellipticity hoperatorBound
  let unitVolume := volume.real (closedBall (0 : SpatialPoint) 1)
  refine ⟨pointwise * unitVolume, by dsimp [unitVolume]; positivity, ?_⟩
  intro matrix function center scale hscale hcoercive hoperator hsmooth hequation ratio hratio hsmall
  let scaled := gradientRescale function center scale
  have hmap (radius : ℝ) (point : SpatialPoint)
      (hpoint : point ∈ closedBall (0 : SpatialPoint) radius) :
      center + scale • point ∈ closedBall center (scale * radius) := by
    rw [← image_closedBall_affine_rescale center hscale radius]
    exact mem_image_of_mem _ hpoint
  have hscaledSmooth (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      ContDiffAt ℝ (⊤ : ℕ∞) scaled point :=
    gradientRescale_contDiffAt function center scale point
      (hsmooth _ (by simpa only [mul_comm] using hmap 2 point hpoint))
  have hscaledEquation (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      principalValue (fun _ => matrix) scaled point = 0 := by
    rw [gradientRescale_principal matrix function center hscale point
      ((hsmooth _ (by simpa only [mul_comm] using hmap 2 point hpoint)).of_le (by simp)),
      hequation _ (by simpa only [mul_comm] using hmap 2 point hpoint), mul_zero]
  let energy := ∫ point in closedBall (0 : SpatialPoint) 2, ‖gradient scaled point‖ ^ 2
  have hscaledBound : ∀ point ∈ closedBall (0 : SpatialPoint) ratio,
      ‖gradient scaled point‖ ^ 2 ≤ pointwise * energy := by
    intro point hpoint
    exact hgradient matrix scaled hcoercive hoperator hscaledSmooth hscaledEquation point
      (closedBall_subset_closedBall hsmall hpoint)
  have hgradientContinuous : ContinuousOn (fun point => ‖gradient scaled point‖ ^ 2)
      (closedBall (0 : SpatialPoint) ratio) :=
    fun point hpoint =>
      ((coordinate_gradient_contDiffAt_one
        ((hscaledSmooth point (closedBall_subset_closedBall (by linarith) hpoint)).of_le
          (by simp))).continuousAt.norm.pow 2).continuousWithinAt
  let : IsFiniteMeasure (volume.restrict (closedBall (0 : SpatialPoint) ratio)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  have hlocal : (∫ point in closedBall (0 : SpatialPoint) ratio, ‖gradient scaled point‖ ^ 2) ≤
      pointwise * unitVolume * ratio ^ 3 * energy := by
    calc
      _ ≤ ∫ _point in closedBall (0 : SpatialPoint) ratio, pointwise * energy :=
        integral_mono_ae (hgradientContinuous.integrableOn_compact (isCompact_closedBall _ _))
          (integrable_const _) (ae_restrict_mem isClosed_closedBall.measurableSet |>.mono
            fun point hpoint => hscaledBound point hpoint)
      _ = _ := by
        rw [integral_const]
        have hvolume : volume.real (closedBall (0 : SpatialPoint) ratio) =
            unitVolume * ratio ^ 3 := by
          by_cases hzero : ratio = 0
          · subst ratio
            simp [unitVolume, measureReal_def, EuclideanSpace.volume_closedBall_fin_three]
          · have hpositive : 0 < ratio := lt_of_le_of_ne hratio (Ne.symm hzero)
            have h := volume_closedBall_affine_rescale (0 : SpatialPoint) hpositive (1 : ℝ)
            rw [mul_one] at h
            simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow,
              ENNReal.toReal_ofReal hratio, unitVolume, mul_comm] using
              congrArg ENNReal.toReal h
        rw [measureReal_restrict_apply_univ, hvolume]
        simp only [smul_eq_mul]
        ring
  have hscaleIntegral (radius : ℝ) :
      (∫ point in closedBall (0 : SpatialPoint) radius, ‖gradient scaled point‖ ^ 2) =
        (scale ^ 3)⁻¹ * ∫ point in closedBall center (scale * radius), ‖gradient function point‖ ^ 2 := by
    simp only [scaled, gradientRescale_gradient function center hscale]
    simpa only [smul_eq_mul] using integral_closedBall_affine_rescale
      (fun point => ‖gradient function point‖ ^ 2) center hscale radius
  dsimp only [energy] at hlocal
  rw [hscaleIntegral ratio, hscaleIntegral 2] at hlocal
  have hcancel := (mul_le_mul_iff_right₀ (inv_pos.mpr (pow_pos hscale 3))).mp
    (show (scale ^ 3)⁻¹ *
        (∫ point in closedBall center (scale * ratio), ‖gradient function point‖ ^ 2) ≤
      (scale ^ 3)⁻¹ * (pointwise * unitVolume * ratio ^ 3 *
        ∫ point in closedBall center (2 * scale), ‖gradient function point‖ ^ 2) by
      simpa only [mul_comm scale (2 : ℝ), mul_assoc, mul_left_comm] using hlocal)
  exact hcancel

end

end JSPPenrose.CompactFlatHessian
