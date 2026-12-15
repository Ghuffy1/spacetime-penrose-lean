module

public import JSPPenrose.GaussianSmoothingCutoff
public import JSPPenrose.SmoothDividedDifference
public import Mathlib.Tactic.Module

/-!
Actual first and second normal derivatives of the Gaussian metric
interpolation, including the isolated large second-derivative term.
-/

@[expose] public section

namespace JSPPenrose.CollarConstraint

noncomputable section

open Set
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def gaussianInterpolationWeight (cutoff : ℝ → ℝ) (scale time : ℝ) : ℝ :=
  scale⁻¹ * cutoff (scale * time)

def gaussianInterpolation (reference difference : ℝ → F) (cutoff : ℝ → ℝ)
    (scale time : ℝ) : F :=
  reference time + gaussianInterpolationWeight cutoff scale time • difference time

theorem gaussianInterpolationWeight_hasDerivAt (cutoff : ℝ → ℝ)
    (hcutoff : Differentiable ℝ cutoff) (scale time : ℝ) (hscale : scale ≠ 0) :
    HasDerivAt (gaussianInterpolationWeight cutoff scale)
      (deriv cutoff (scale * time)) time := by
  have hcompose := (hcutoff (scale * time)).hasDerivAt.scomp time
    (hasDerivAt_const_mul scale)
  have hproduct := hcompose.const_mul scale⁻¹
  simpa +instances only [gaussianInterpolationWeight, Function.comp_apply, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hscale, one_mul] using! hproduct

theorem gaussianInterpolation_hasDerivAt (reference difference : ℝ → F)
    (cutoff : ℝ → ℝ) (hreference : Differentiable ℝ reference)
    (hdifference : Differentiable ℝ difference) (hcutoff : Differentiable ℝ cutoff)
    (scale time : ℝ) (hscale : scale ≠ 0) :
    HasDerivAt (gaussianInterpolation reference difference cutoff scale)
      (deriv reference time +
        (gaussianInterpolationWeight cutoff scale time • deriv difference time +
          deriv cutoff (scale * time) • difference time)) time := by
  exact (hreference time).hasDerivAt.add
    ((gaussianInterpolationWeight_hasDerivAt cutoff hcutoff scale time hscale).smul
      (hdifference time).hasDerivAt)

theorem gaussianInterpolation_deriv (reference difference : ℝ → F)
    (cutoff : ℝ → ℝ) (hreference : Differentiable ℝ reference)
    (hdifference : Differentiable ℝ difference) (hcutoff : Differentiable ℝ cutoff)
    (scale time : ℝ) (hscale : scale ≠ 0) :
    deriv (gaussianInterpolation reference difference cutoff scale) time =
      deriv reference time +
        (gaussianInterpolationWeight cutoff scale time • deriv difference time +
          deriv cutoff (scale * time) • difference time) :=
  (gaussianInterpolation_hasDerivAt reference difference cutoff hreference hdifference
    hcutoff scale time hscale).deriv

theorem gaussianInterpolation_second_deriv (reference difference : ℝ → F)
    (cutoff : ℝ → ℝ) (hreference : ContDiff ℝ ∞ reference)
    (hdifference : ContDiff ℝ ∞ difference) (hcutoff : ContDiff ℝ ∞ cutoff)
    (scale time : ℝ) (hscale : scale ≠ 0) :
    deriv (deriv (gaussianInterpolation reference difference cutoff scale)) time =
      deriv (deriv reference) time +
        (scale * deriv (deriv cutoff) (scale * time)) • difference time +
        (2 * deriv cutoff (scale * time)) • deriv difference time +
        gaussianInterpolationWeight cutoff scale time • deriv (deriv difference) time := by
  have hreference' := (contDiff_infty_iff_deriv.mp hreference).2
  have hdifference' := (contDiff_infty_iff_deriv.mp hdifference).2
  have hcutoff' := (contDiff_infty_iff_deriv.mp hcutoff).2
  have hfirst : deriv (gaussianInterpolation reference difference cutoff scale) =
      (fun other => deriv reference other +
        (gaussianInterpolationWeight cutoff scale other • deriv difference other +
          deriv cutoff (scale * other) • difference other)) := by
    funext other
    exact gaussianInterpolation_deriv reference difference cutoff
      (hreference.differentiable (by simp)) (hdifference.differentiable (by simp))
      (hcutoff.differentiable (by simp)) scale other hscale
  have hcutoffDerivative : HasDerivAt (fun other => deriv cutoff (scale * other))
      (scale * deriv (deriv cutoff) (scale * time)) time := by
    simpa +instances only [Function.comp_apply, smul_eq_mul] using!
      ((hcutoff'.differentiable (by simp) (scale * time)).hasDerivAt.scomp time
        (hasDerivAt_const_mul scale))
  have hderivative := (hreference'.differentiable (by simp) time).hasDerivAt.add
    (((gaussianInterpolationWeight_hasDerivAt cutoff (hcutoff.differentiable (by simp))
      scale time hscale).smul (hdifference'.differentiable (by simp) time).hasDerivAt).add
      (hcutoffDerivative.smul (hdifference.differentiable (by simp) time).hasDerivAt))
  rw [hfirst]
  exact hderivative.deriv.trans (by module)

theorem gaussianInterpolation_smooth (reference difference : ℝ → F)
    (cutoff : ℝ → ℝ) (hreference : ContDiff ℝ ∞ reference)
    (hdifference : ContDiff ℝ ∞ difference) (hcutoff : ContDiff ℝ ∞ cutoff)
    (scale : ℝ) : ContDiff ℝ ∞ (gaussianInterpolation reference difference cutoff scale) :=
  hreference.add ((contDiff_const.mul
    (hcutoff.comp (contDiff_const.mul contDiff_id))).smul hdifference)

theorem gaussianInterpolation_eq_joined (reference difference joined : ℝ → F)
    (scale time : ℝ) (hscale : scale ≠ 0) (hearly : scale * time ≤ 1 / 2)
    (hjoined : time • difference time = joined time - reference time) :
    gaussianInterpolation reference difference gaussianSmoothingCutoff scale time = joined time := by
  have hweight : gaussianInterpolationWeight gaussianSmoothingCutoff scale time = time := by
    rw [gaussianInterpolationWeight, gaussianSmoothingCutoff_eq_self hearly]
    rw [← mul_assoc, inv_mul_cancel₀ hscale, one_mul]
  rw [gaussianInterpolation, hweight, hjoined]
  abel

theorem gaussianInterpolationWeight_abs_le (scale time : ℝ)
    (hscale : 0 < scale) (htime : 0 ≤ time) :
    |gaussianInterpolationWeight gaussianSmoothingCutoff scale time| ≤ scale⁻¹ := by
  have hcutoff := gaussianSmoothingCutoff_range_of_nonneg (mul_nonneg hscale.le htime)
  rw [gaussianInterpolationWeight, abs_mul, abs_of_pos (inv_pos.mpr hscale),
    abs_of_nonneg hcutoff.1]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hcutoff.2 (inv_nonneg.mpr hscale.le)

theorem gaussianInterpolation_sub_norm_le (reference difference : ℝ → F)
    (scale time bound : ℝ) (hscale : 0 < scale) (htime : 0 ≤ time)
    (hbound : ‖difference time‖ ≤ bound) :
    ‖gaussianInterpolation reference difference gaussianSmoothingCutoff scale time - reference time‖ ≤
      bound / scale := by
  change ‖reference time +
    gaussianInterpolationWeight gaussianSmoothingCutoff scale time • difference time - reference time‖ ≤ _
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hproduct := mul_le_mul
    (gaussianInterpolationWeight_abs_le scale time hscale htime) hbound
    (norm_nonneg _) (inv_nonneg.mpr hscale.le)
  simpa only [div_eq_mul_inv, mul_comm] using hproduct

theorem gaussianInterpolation_normal_bounds (reference difference : ℝ → F)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (scale time bound : ℝ) (hscale : 1 ≤ scale) (htime : 0 ≤ time)
    (hreferenceOne : ‖deriv reference time‖ ≤ bound)
    (hreferenceTwo : ‖deriv (deriv reference) time‖ ≤ bound)
    (hdifferenceZero : ‖difference time‖ ≤ bound)
    (hdifferenceOne : ‖deriv difference time‖ ≤ bound)
    (hdifferenceTwo : ‖deriv (deriv difference) time‖ ≤ bound) :
    ‖deriv (gaussianInterpolation reference difference gaussianSmoothingCutoff scale) time‖ ≤ 3 * bound ∧
    ‖deriv (deriv (gaussianInterpolation reference difference gaussianSmoothingCutoff scale)) time -
        (scale * deriv (deriv gaussianSmoothingCutoff) (scale * time)) • difference time‖ ≤ 4 * bound := by
  have hscalePositive : 0 < scale := zero_lt_one.trans_le hscale
  have hweight : |gaussianInterpolationWeight gaussianSmoothingCutoff scale time| ≤ 1 :=
    (gaussianInterpolationWeight_abs_le scale time hscalePositive htime).trans
      ((inv_le_one₀ hscalePositive).mpr hscale)
  have hcutoff : |deriv gaussianSmoothingCutoff (scale * time)| ≤ 1 := by
    rw [gaussianSmoothingCutoff_deriv, abs_of_nonneg (gaussianCutoffWeight_range _).1]
    exact (gaussianCutoffWeight_range _).2
  have htermWeight (vector : F) (hvector : ‖vector‖ ≤ bound) :
      ‖gaussianInterpolationWeight gaussianSmoothingCutoff scale time • vector‖ ≤ bound := by
    rw [norm_smul, Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul hweight hvector (norm_nonneg _) zero_le_one
  have htermCutoff : ‖deriv gaussianSmoothingCutoff (scale * time) • difference time‖ ≤ bound := by
    rw [norm_smul, Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul hcutoff hdifferenceZero (norm_nonneg _) zero_le_one
  have htermTwice : ‖(2 * deriv gaussianSmoothingCutoff (scale * time)) • deriv difference time‖ ≤
      2 * bound := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hfactor : 2 * |deriv gaussianSmoothingCutoff (scale * time)| ≤ 2 := by
      linarith only [hcutoff]
    exact mul_le_mul hfactor hdifferenceOne (norm_nonneg _) (by norm_num)
  constructor
  · rw [gaussianInterpolation_deriv reference difference gaussianSmoothingCutoff
      (hreference.differentiable (by simp)) (hdifference.differentiable (by simp))
      (gaussianSmoothingCutoff_smooth.differentiable (by simp)) scale time hscalePositive.ne']
    calc
      _ ≤ ‖deriv reference time‖ +
          (‖gaussianInterpolationWeight gaussianSmoothingCutoff scale time • deriv difference time‖ +
            ‖deriv gaussianSmoothingCutoff (scale * time) • difference time‖) :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ 3 * bound := by linarith only [hreferenceOne, htermWeight _ hdifferenceOne, htermCutoff]
  · rw [gaussianInterpolation_second_deriv reference difference gaussianSmoothingCutoff
      hreference hdifference gaussianSmoothingCutoff_smooth scale time hscalePositive.ne']
    have hcancel :
        deriv (deriv reference) time +
          (scale * deriv (deriv gaussianSmoothingCutoff) (scale * time)) • difference time +
          (2 * deriv gaussianSmoothingCutoff (scale * time)) • deriv difference time +
          gaussianInterpolationWeight gaussianSmoothingCutoff scale time • deriv (deriv difference) time -
          (scale * deriv (deriv gaussianSmoothingCutoff) (scale * time)) • difference time =
        deriv (deriv reference) time +
          ((2 * deriv gaussianSmoothingCutoff (scale * time)) • deriv difference time +
            gaussianInterpolationWeight gaussianSmoothingCutoff scale time • deriv (deriv difference) time) := by
      module
    rw [hcancel]
    calc
      _ ≤ ‖deriv (deriv reference) time‖ +
          (‖(2 * deriv gaussianSmoothingCutoff (scale * time)) • deriv difference time‖ +
            ‖gaussianInterpolationWeight gaussianSmoothingCutoff scale time • deriv (deriv difference) time‖) :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ 4 * bound := by linarith only [hreferenceTwo, htermTwice, htermWeight _ hdifferenceTwo]

section Horizontal

variable [CompleteSpace F]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem gaussianInterpolation_joint_smooth (reference difference : ℝ → E → F)
    (cutoff : ℝ → ℝ) (hreference : ContDiff ℝ ∞ (Function.uncurry reference))
    (hdifference : ContDiff ℝ ∞ (Function.uncurry difference))
    (hcutoff : ContDiff ℝ ∞ cutoff) (scale : ℝ) :
    ContDiff ℝ ∞ (fun pair : ℝ × E => gaussianInterpolation
      (fun time => reference time pair.2) (fun time => difference time pair.2) cutoff scale pair.1) := by
  exact hreference.add ((contDiff_const.mul
    (hcutoff.comp (contDiff_const.mul contDiff_fst))).smul hdifference)

theorem gaussianInterpolation_horizontal_derivatives (reference difference : ℝ → E → F)
    (cutoff : ℝ → ℝ) (hreference : ContDiff ℝ ∞ (Function.uncurry reference))
    (hdifference : ContDiff ℝ ∞ (Function.uncurry difference))
    (scale time : ℝ) (point : E) :
    fderiv ℝ (fun other => gaussianInterpolation
      (fun parameter => reference parameter other) (fun parameter => difference parameter other)
      cutoff scale time) point =
      fderiv ℝ (reference time) point +
        gaussianInterpolationWeight cutoff scale time • fderiv ℝ (difference time) point ∧
    fderiv ℝ (fderiv ℝ (fun other => gaussianInterpolation
      (fun parameter => reference parameter other) (fun parameter => difference parameter other)
      cutoff scale time)) point =
      fderiv ℝ (fderiv ℝ (reference time)) point +
        gaussianInterpolationWeight cutoff scale time • fderiv ℝ (fderiv ℝ (difference time)) point := by
  have hreferenceSlice : ContDiff ℝ ∞ (reference time) :=
    hreference.comp (contDiff_const.prodMk contDiff_id)
  have hdifferenceSlice : ContDiff ℝ ∞ (difference time) :=
    hdifference.comp (contDiff_const.prodMk contDiff_id)
  have hfirst : fderiv ℝ (fun other => gaussianInterpolation
      (fun parameter => reference parameter other) (fun parameter => difference parameter other)
      cutoff scale time) =
      (fun other => fderiv ℝ (reference time) other +
        gaussianInterpolationWeight cutoff scale time • fderiv ℝ (difference time) other) := by
    funext other
    change fderiv ℝ (fun other => reference time other +
      gaussianInterpolationWeight cutoff scale time • difference time other) other = _
    have hsum := ((hreferenceSlice.differentiable (by simp) other).hasFDerivAt).add
      (((hdifferenceSlice.differentiable (by simp) other).hasFDerivAt).const_smul
        (gaussianInterpolationWeight cutoff scale time))
    simpa +instances only [Pi.add_apply, Pi.smul_apply] using! hsum.fderiv
  refine ⟨congrFun hfirst point, ?_⟩
  rw [hfirst]
  have hsum :=
    (((hreferenceSlice.fderiv_right (m := ∞) (by simp)).differentiable (by simp) point).hasFDerivAt).add
      ((((hdifferenceSlice.fderiv_right (m := ∞) (by simp)).differentiable (by simp) point).hasFDerivAt).const_smul
        (gaussianInterpolationWeight cutoff scale time))
  simpa +instances only [Pi.add_apply, Pi.smul_apply] using! hsum.fderiv

theorem exists_uniform_gaussian_horizontal_bound (reference difference : ℝ → E → F)
    (hreference : ContDiff ℝ ∞ (Function.uncurry reference))
    (hdifference : ContDiff ℝ ∞ (Function.uncurry difference))
    {times : Set ℝ} {points : Set E} (htimes : IsCompact times) (hpoints : IsCompact points)
    (htimesNonnegative : ∀ time ∈ times, 0 ≤ time) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ scale : ℝ, 0 < scale →
      ∀ time ∈ times, ∀ point ∈ points,
        ‖gaussianInterpolation (fun parameter => reference parameter point)
          (fun parameter => difference parameter point) gaussianSmoothingCutoff scale time -
            reference time point‖ ≤ bound / scale ∧
        ‖fderiv ℝ (fun other => gaussianInterpolation (fun parameter => reference parameter other)
          (fun parameter => difference parameter other) gaussianSmoothingCutoff scale time) point -
            fderiv ℝ (reference time) point‖ ≤ bound / scale ∧
        ‖fderiv ℝ (fderiv ℝ (fun other => gaussianInterpolation
          (fun parameter => reference parameter other) (fun parameter => difference parameter other)
          gaussianSmoothingCutoff scale time)) point -
            fderiv ℝ (fderiv ℝ (reference time)) point‖ ≤ bound / scale := by
  have hfirst := horizontal_fderiv_smooth difference hdifference
  have hsecond := horizontal_fderiv_smooth
    (fun time point => fderiv ℝ (difference time) point) hfirst
  have hcompact := htimes.prod hpoints
  obtain ⟨boundZero, hboundZero⟩ := hcompact.bddAbove_image hdifference.continuous.norm.continuousOn
  obtain ⟨boundOne, hboundOne⟩ := hcompact.bddAbove_image hfirst.continuous.norm.continuousOn
  obtain ⟨boundTwo, hboundTwo⟩ := hcompact.bddAbove_image hsecond.continuous.norm.continuousOn
  let bound := |boundZero| + |boundOne| + |boundTwo| + 1
  have hboundPositive : 0 < bound := by
    dsimp only [bound]
    linarith only [abs_nonneg boundZero, abs_nonneg boundOne, abs_nonneg boundTwo]
  have hzero : boundZero ≤ bound := by
    dsimp only [bound]
    linarith only [le_abs_self boundZero, abs_nonneg boundOne, abs_nonneg boundTwo]
  have hone : boundOne ≤ bound := by
    dsimp only [bound]
    linarith only [le_abs_self boundOne, abs_nonneg boundZero, abs_nonneg boundTwo]
  have htwo : boundTwo ≤ bound := by
    dsimp only [bound]
    linarith only [le_abs_self boundTwo, abs_nonneg boundZero, abs_nonneg boundOne]
  refine ⟨bound, hboundPositive, ?_⟩
  intro scale hscale time htime point hpoint
  have hvalue : ‖difference time point‖ ≤ bound := by
    simpa +instances only [Function.uncurry] using!
      (hboundZero (mem_image_of_mem _
        (show (time, point) ∈ times ×ˢ points from ⟨htime, hpoint⟩))).trans hzero
  have hderivative : ‖fderiv ℝ (difference time) point‖ ≤ bound := by
    simpa +instances only [Function.uncurry] using!
      (hboundOne (mem_image_of_mem _
        (show (time, point) ∈ times ×ˢ points from ⟨htime, hpoint⟩))).trans hone
  have hsecondDerivative : ‖fderiv ℝ (fderiv ℝ (difference time)) point‖ ≤ bound := by
    simpa +instances only [Function.uncurry] using!
      (hboundTwo (mem_image_of_mem _
        (show (time, point) ∈ times ×ˢ points from ⟨htime, hpoint⟩))).trans htwo
  have hidentities := gaussianInterpolation_horizontal_derivatives reference difference
    gaussianSmoothingCutoff hreference hdifference scale time point
  refine ⟨gaussianInterpolation_sub_norm_le _ _ scale time bound hscale
    (htimesNonnegative time htime) hvalue, ?_, ?_⟩
  · rw [hidentities.1, add_sub_cancel_left]
    simpa only [gaussianInterpolation, add_sub_cancel_left] using
      gaussianInterpolation_sub_norm_le (fun _ => fderiv ℝ (reference time) point)
        (fun _ => fderiv ℝ (difference time) point) scale time bound hscale
        (htimesNonnegative time htime) hderivative
  · rw [hidentities.2, add_sub_cancel_left]
    simpa only [gaussianInterpolation, add_sub_cancel_left] using
      gaussianInterpolation_sub_norm_le (fun _ => fderiv ℝ (fderiv ℝ (reference time)) point)
        (fun _ => fderiv ℝ (fderiv ℝ (difference time)) point) scale time bound hscale
        (htimesNonnegative time htime) hsecondDerivative

end Horizontal

end

end JSPPenrose.CollarConstraint
