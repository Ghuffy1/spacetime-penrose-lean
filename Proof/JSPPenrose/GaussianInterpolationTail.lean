module

public import JSPPenrose.GaussianInterpolationJets
public import JSPPenrose.GaussianMomentumInterpolation

/-!
On the fixed outer part of the smoothing collar, the actual interpolation
and its first two normal derivatives differ from the reference by O(1/scale).
-/

@[expose] public section

namespace JSPPenrose.CollarConstraint

noncomputable section

open Set
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem gaussianInterpolation_normal_tail_derivatives (reference difference : ℝ → F)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (scale time : ℝ) (hscale : scale ≠ 0) (htail : 1 ≤ scale * time) :
    deriv (gaussianInterpolation reference difference gaussianSmoothingCutoff scale) time -
        deriv reference time =
      gaussianInterpolationWeight gaussianSmoothingCutoff scale time • deriv difference time ∧
    deriv (deriv (gaussianInterpolation reference difference gaussianSmoothingCutoff scale)) time -
        deriv (deriv reference) time =
      gaussianInterpolationWeight gaussianSmoothingCutoff scale time • deriv (deriv difference) time := by
  have hfirst : deriv gaussianSmoothingCutoff (scale * time) = 0 := by
    rw [gaussianSmoothingCutoff_deriv, gaussianCutoffWeight_eq_zero htail]
  have hsecond : deriv (deriv gaussianSmoothingCutoff) (scale * time) = 0 := by
    rw [gaussianSmoothingCutoff_secondDerivative,
      gaussianCutoffBump_eq_zero (Or.inr htail), mul_zero, neg_zero]
  constructor
  · rw [gaussianInterpolation_deriv reference difference gaussianSmoothingCutoff
      (hreference.differentiable (by simp)) (hdifference.differentiable (by simp))
      (gaussianSmoothingCutoff_smooth.differentiable (by simp)) scale time hscale,
      hfirst, zero_smul, add_zero, add_sub_cancel_left]
  · rw [gaussianInterpolation_second_deriv reference difference gaussianSmoothingCutoff
      hreference hdifference gaussianSmoothingCutoff_smooth scale time hscale,
      hfirst, hsecond]
    simp only [mul_zero, zero_smul, add_zero, add_sub_cancel_left]

theorem exists_uniform_gaussian_outer_jet_bound (reference difference : ℝ → E → F)
    (hreference : ContDiff ℝ ∞ (Function.uncurry reference))
    (hdifference : ContDiff ℝ ∞ (Function.uncurry difference))
    {times : Set ℝ} {points : Set E} (htimes : IsCompact times) (hpoints : IsCompact points)
    (htimesNonnegative : ∀ time ∈ times, 0 ≤ time) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ scale : ℝ, 0 < scale →
      ∀ time ∈ times, 1 ≤ scale * time → ∀ point ∈ points,
        ‖gaussianInterpolation (fun parameter => reference parameter point)
          (fun parameter => difference parameter point) gaussianSmoothingCutoff scale time -
            reference time point‖ ≤ bound / scale ∧
        ‖deriv (gaussianInterpolation (fun parameter => reference parameter point)
          (fun parameter => difference parameter point) gaussianSmoothingCutoff scale) time -
            deriv (fun parameter => reference parameter point) time‖ ≤ bound / scale ∧
        ‖deriv (deriv (gaussianInterpolation (fun parameter => reference parameter point)
          (fun parameter => difference parameter point) gaussianSmoothingCutoff scale)) time -
            deriv (deriv (fun parameter => reference parameter point)) time‖ ≤ bound / scale ∧
        ‖fderiv ℝ (fun other => gaussianInterpolation (fun parameter => reference parameter other)
          (fun parameter => difference parameter other) gaussianSmoothingCutoff scale time) point -
            fderiv ℝ (reference time) point‖ ≤ bound / scale ∧
        ‖fderiv ℝ (fderiv ℝ (fun other => gaussianInterpolation
          (fun parameter => reference parameter other) (fun parameter => difference parameter other)
          gaussianSmoothingCutoff scale time)) point -
            fderiv ℝ (fderiv ℝ (reference time)) point‖ ≤ bound / scale := by
  obtain ⟨horizontalBound, hhorizontalBound, hhorizontal⟩ :=
    exists_uniform_gaussian_horizontal_bound reference difference hreference hdifference
      htimes hpoints htimesNonnegative
  let firstTime : ℝ → E → F := fun time point => deriv (fun other => difference other point) time
  let secondTime : ℝ → E → F := fun time point => deriv (deriv (fun other => difference other point)) time
  have hfirstTime : ContDiff ℝ ∞ (Function.uncurry firstTime) :=
    timeDerivative_joint_smooth difference hdifference
  have hsecondTime : ContDiff ℝ ∞ (Function.uncurry secondTime) :=
    timeDerivative_joint_smooth firstTime hfirstTime
  have hcompact := htimes.prod hpoints
  obtain ⟨firstBound, hfirstBound⟩ := hcompact.bddAbove_image hfirstTime.continuous.norm.continuousOn
  obtain ⟨secondBound, hsecondBound⟩ := hcompact.bddAbove_image hsecondTime.continuous.norm.continuousOn
  let bound := horizontalBound + |firstBound| + |secondBound| + 1
  have hboundPositive : 0 < bound := by
    dsimp only [bound]
    linarith only [hhorizontalBound, abs_nonneg firstBound, abs_nonneg secondBound]
  have hhorizontalLe : horizontalBound ≤ bound := by
    dsimp only [bound]
    linarith only [abs_nonneg firstBound, abs_nonneg secondBound]
  have hfirstLe : firstBound ≤ bound := by
    dsimp only [bound]
    linarith only [le_abs_self firstBound, abs_nonneg secondBound, hhorizontalBound]
  have hsecondLe : secondBound ≤ bound := by
    dsimp only [bound]
    linarith only [le_abs_self secondBound, abs_nonneg firstBound, hhorizontalBound]
  refine ⟨bound, hboundPositive, ?_⟩
  intro scale hscale time htime htail point hpoint
  have hhorizontalPoint := hhorizontal scale hscale time htime point hpoint
  have hquotient : horizontalBound / scale ≤ bound / scale :=
    div_le_div_of_nonneg_right hhorizontalLe hscale.le
  have hnormal := gaussianInterpolation_normal_tail_derivatives
    (fun parameter => reference parameter point) (fun parameter => difference parameter point)
    (hreference.comp (contDiff_id.prodMk contDiff_const))
    (hdifference.comp (contDiff_id.prodMk contDiff_const)) scale time hscale.ne' htail
  have hfirstPoint : ‖deriv (fun parameter => difference parameter point) time‖ ≤ bound := by
    simpa +instances only [Function.uncurry, firstTime] using!
      (hfirstBound (mem_image_of_mem _
        (show (time, point) ∈ times ×ˢ points from ⟨htime, hpoint⟩))).trans hfirstLe
  have hsecondPoint : ‖deriv (deriv (fun parameter => difference parameter point)) time‖ ≤ bound := by
    simpa +instances only [Function.uncurry, secondTime] using!
      (hsecondBound (mem_image_of_mem _
        (show (time, point) ∈ times ×ˢ points from ⟨htime, hpoint⟩))).trans hsecondLe
  refine ⟨hhorizontalPoint.1.trans hquotient, ?_, ?_,
    hhorizontalPoint.2.1.trans hquotient, hhorizontalPoint.2.2.trans hquotient⟩
  · rw [hnormal.1]
    simpa only [gaussianInterpolation, add_sub_cancel_left] using gaussianInterpolation_sub_norm_le
      (fun _ => (0 : F)) (fun _ => deriv (fun parameter => difference parameter point) time)
      scale time bound hscale (htimesNonnegative time htime) hfirstPoint
  · rw [hnormal.2]
    simpa only [gaussianInterpolation, add_sub_cancel_left] using gaussianInterpolation_sub_norm_le
      (fun _ => (0 : F)) (fun _ => deriv (deriv (fun parameter => difference parameter point)) time)
      scale time bound hscale (htimesNonnegative time htime) hsecondPoint

end

end JSPPenrose.CollarConstraint
