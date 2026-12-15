module

public import JSPPenrose.GaussianInterpolationJets
public import JSPPenrose.GaussianMomentumInterpolation

/-!
The mixed horizontal and time derivative of the actual Gaussian
interpolation, with its uniform estimate on the outer tail.
-/

@[expose] public section

namespace JSPPenrose.CollarConstraint

noncomputable section

open Set
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem gaussianInterpolation_mixed_derivative (reference difference : ℝ → E → F)
    (hreference : ContDiff ℝ ∞ (Function.uncurry reference))
    (hdifference : ContDiff ℝ ∞ (Function.uncurry difference))
    (scale time : ℝ) (hscale : scale ≠ 0) (point : E) :
    fderiv ℝ (fun other => deriv (gaussianInterpolation
      (fun parameter => reference parameter other) (fun parameter => difference parameter other)
      gaussianSmoothingCutoff scale) time) point =
      fderiv ℝ (fun other => deriv (fun parameter => reference parameter other) time) point +
        (gaussianInterpolationWeight gaussianSmoothingCutoff scale time •
          fderiv ℝ (fun other => deriv (fun parameter => difference parameter other) time) point +
        deriv gaussianSmoothingCutoff (scale * time) • fderiv ℝ (difference time) point) := by
  have hreferenceTime := timeDerivative_joint_smooth reference hreference
  have hdifferenceTime := timeDerivative_joint_smooth difference hdifference
  have hreferenceSlice : ContDiff ℝ ∞
      (fun other => deriv (fun parameter => reference parameter other) time) :=
    hreferenceTime.comp (contDiff_const.prodMk contDiff_id)
  have hdifferenceSlice : ContDiff ℝ ∞
      (fun other => deriv (fun parameter => difference parameter other) time) :=
    hdifferenceTime.comp (contDiff_const.prodMk contDiff_id)
  have hdifferenceValue : ContDiff ℝ ∞ (difference time) :=
    hdifference.comp (contDiff_const.prodMk contDiff_id)
  have hfirst : (fun other => deriv (gaussianInterpolation
      (fun parameter => reference parameter other) (fun parameter => difference parameter other)
      gaussianSmoothingCutoff scale) time) =
      (fun other => deriv (fun parameter => reference parameter other) time +
        (gaussianInterpolationWeight gaussianSmoothingCutoff scale time •
          deriv (fun parameter => difference parameter other) time +
        deriv gaussianSmoothingCutoff (scale * time) • difference time other)) := by
    funext other
    exact gaussianInterpolation_deriv _ _ _
      ((hreference.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp))
      ((hdifference.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp))
      (gaussianSmoothingCutoff_smooth.differentiable (by simp)) scale time hscale
  rw [hfirst]
  change fderiv ℝ
    ((fun other => deriv (fun parameter => reference parameter other) time) +
      ((gaussianInterpolationWeight gaussianSmoothingCutoff scale time •
        fun other => deriv (fun parameter => difference parameter other) time) +
        deriv gaussianSmoothingCutoff (scale * time) • difference time)) point = _
  rw [fderiv_add (hreferenceSlice.differentiable (by simp) point)
    (((hdifferenceSlice.differentiable (by simp) point).const_smul _).add
      ((hdifferenceValue.differentiable (by simp) point).const_smul _)),
    fderiv_add ((hdifferenceSlice.differentiable (by simp) point).const_smul _)
      ((hdifferenceValue.differentiable (by simp) point).const_smul _),
    fderiv_const_smul (hdifferenceSlice.differentiable (by simp) point),
    fderiv_const_smul (hdifferenceValue.differentiable (by simp) point)]

theorem gaussianInterpolation_mixed_tail (reference difference : ℝ → E → F)
    (hreference : ContDiff ℝ ∞ (Function.uncurry reference))
    (hdifference : ContDiff ℝ ∞ (Function.uncurry difference))
    (scale time : ℝ) (hscale : scale ≠ 0) (htail : 1 ≤ scale * time) (point : E) :
    fderiv ℝ (fun other => deriv (gaussianInterpolation
      (fun parameter => reference parameter other) (fun parameter => difference parameter other)
      gaussianSmoothingCutoff scale) time) point -
        fderiv ℝ (fun other => deriv (fun parameter => reference parameter other) time) point =
      gaussianInterpolationWeight gaussianSmoothingCutoff scale time •
        fderiv ℝ (fun other => deriv (fun parameter => difference parameter other) time) point := by
  rw [gaussianInterpolation_mixed_derivative reference difference hreference hdifference
    scale time hscale point, gaussianSmoothingCutoff_deriv,
    gaussianCutoffWeight_eq_zero htail, zero_smul, add_zero, add_sub_cancel_left]

theorem exists_uniform_gaussian_mixed_tail_bound (reference difference : ℝ → E → F)
    (hreference : ContDiff ℝ ∞ (Function.uncurry reference))
    (hdifference : ContDiff ℝ ∞ (Function.uncurry difference))
    {times : Set ℝ} {points : Set E} (htimes : IsCompact times) (hpoints : IsCompact points)
    (htimesNonnegative : ∀ time ∈ times, 0 ≤ time) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ scale : ℝ, 0 < scale →
      ∀ time ∈ times, 1 ≤ scale * time → ∀ point ∈ points,
        ‖fderiv ℝ (fun other => deriv (gaussianInterpolation
          (fun parameter => reference parameter other) (fun parameter => difference parameter other)
          gaussianSmoothingCutoff scale) time) point -
            fderiv ℝ (fun other => deriv (fun parameter => reference parameter other) time) point‖ ≤
          bound / scale := by
  have htime := timeDerivative_joint_smooth difference hdifference
  have hmixed := horizontal_fderiv_smooth
    (fun time point => deriv (fun parameter => difference parameter point) time) htime
  obtain ⟨bound, hbound⟩ :=
    (htimes.prod hpoints).bddAbove_image hmixed.continuous.norm.continuousOn
  refine ⟨|bound| + 1, by positivity, ?_⟩
  intro scale hscale time htimeMember htail point hpoint
  rw [gaussianInterpolation_mixed_tail reference difference hreference hdifference
    scale time hscale.ne' htail point]
  have hpointBound := hbound (mem_image_of_mem _
    (show (time, point) ∈ times ×ˢ points from ⟨htimeMember, hpoint⟩))
  have hnorm : ‖fderiv ℝ (fun other => deriv (fun parameter => difference parameter other) time) point‖ ≤
      |bound| + 1 := by linarith only [hpointBound, le_abs_self bound]
  simpa only [gaussianInterpolation, add_sub_cancel_left] using gaussianInterpolation_sub_norm_le
    (fun _ => (0 : E →L[ℝ] F))
    (fun _ => fderiv ℝ (fun other => deriv (fun parameter => difference parameter other) time) point)
    scale time (|bound| + 1) hscale (htimesNonnegative time htimeMember) hnorm

end

end JSPPenrose.CollarConstraint
