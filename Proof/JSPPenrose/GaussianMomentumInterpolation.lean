module

public import JSPPenrose.SmoothDividedDifference
public import JSPPenrose.CollarTimeCutoffs
public import Mathlib.Tactic.Module

/-!
An actual tensor interpolation has uniformly bounded normal-row derivatives
when its two normal rows agree at the seam.
-/

@[expose] public section

namespace JSPPenrose.CollarConstraint

noncomputable section

open Filter Set
open scoped ContDiff Topology

def gaussianMomentumCutoff (left right time : ℝ) : ℝ :=
  1 - Real.smoothTransition ((time - left) / (right - left))

theorem gaussianMomentumCutoff_smooth (left right : ℝ) :
    ContDiff ℝ ∞ (gaussianMomentumCutoff left right) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const (right - left)))

theorem gaussianMomentumCutoff_range (left right time : ℝ) :
    gaussianMomentumCutoff left right time ∈ Icc (0 : ℝ) 1 := by
  have hlower := Real.smoothTransition.nonneg ((time - left) / (right - left))
  have hupper := Real.smoothTransition.le_one ((time - left) / (right - left))
  constructor <;> dsimp only [gaussianMomentumCutoff] <;> linarith

theorem gaussianMomentumCutoff_eq_one {left right time : ℝ} (horder : left < right)
    (htime : time ≤ left) : gaussianMomentumCutoff left right time = 1 := by
  have hratio : (time - left) / (right - left) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htime) (sub_pos.mpr horder).le
  simp only [gaussianMomentumCutoff, Real.smoothTransition.zero_of_nonpos hratio, sub_zero]

theorem gaussianMomentumCutoff_eq_zero {left right time : ℝ} (horder : left < right)
    (htime : right ≤ time) : gaussianMomentumCutoff left right time = 0 := by
  have hratio : 1 ≤ (time - left) / (right - left) :=
    (le_div_iff₀ (sub_pos.mpr horder)).mpr (by linarith)
  simp only [gaussianMomentumCutoff, Real.smoothTransition.one_of_one_le hratio, sub_self]

theorem gaussianMomentumCutoff_deriv_zero {left right time : ℝ} (horder : left < right)
    (htime : time < left ∨ right < time) :
    deriv (gaussianMomentumCutoff left right) time = 0 := by
  rcases htime with hleft | hright
  · have hlocal : gaussianMomentumCutoff left right =ᶠ[𝓝 time] fun _ => (1 : ℝ) := by
      filter_upwards [gt_mem_nhds hleft] with other hother
      exact gaussianMomentumCutoff_eq_one horder hother.le
    simpa only [deriv_const] using hlocal.deriv_eq
  · have hlocal : gaussianMomentumCutoff left right =ᶠ[𝓝 time] fun _ => (0 : ℝ) := by
      filter_upwards [lt_mem_nhds hright] with other hother
      exact gaussianMomentumCutoff_eq_zero horder hother.le
    simpa only [deriv_const] using hlocal.deriv_eq

theorem exists_gaussianMomentumCutoff_weighted_derivative_bound (left right : ℝ)
    (horder : left < right) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ time : ℝ,
      |time * deriv (gaussianMomentumCutoff left right) time| ≤ bound := by
  have hcontinuous : Continuous
      (fun time => |time * deriv (gaussianMomentumCutoff left right) time|) :=
    (continuous_id.mul ((gaussianMomentumCutoff_smooth left right).continuous_deriv (by simp))).abs
  obtain ⟨bound, hbound⟩ := isCompact_Icc.bddAbove_image hcontinuous.continuousOn
  refine ⟨|bound| + 1, by positivity, ?_⟩
  intro time
  by_cases htime : time ∈ Icc left right
  · have h := hbound (mem_image_of_mem _ htime)
    linarith only [h, le_abs_self bound]
  · have houtside : time < left ∨ right < time := by
      simpa only [mem_Icc, not_and_or, not_le] using htime
    rw [gaussianMomentumCutoff_deriv_zero horder houtside, mul_zero, abs_zero]
    positivity

def gaussianMomentumCorrection {F : Type*} [SMul ℝ F]
    (difference : ℝ → F) (left right scale time : ℝ) : F :=
  gaussianMomentumCutoff left right (scale * time) • difference time

section Fields

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem timeDerivative_joint_smooth (function : ℝ → E → F)
    (hsmooth : ContDiff ℝ ∞ (Function.uncurry function)) :
    ContDiff ℝ ∞ (fun pair : ℝ × E => deriv (fun time => function time pair.2) pair.1) := by
  have hpartial := horizontal_fderiv_smooth (fun point time => function time point)
    (hsmooth.comp (contDiff_snd.prodMk contDiff_fst))
  have h := hpartial.comp (contDiff_snd.prodMk contDiff_fst)
  simpa only [deriv, Function.comp_apply] using h.clm_apply
    (show ContDiff ℝ ∞ (fun _ : ℝ × E => (1 : ℝ)) from contDiff_const)

theorem gaussianMomentumCorrection_deriv (difference : ℝ → E → F)
    (hsmooth : ContDiff ℝ ∞ (Function.uncurry difference))
    (hzero : ∀ point, difference 0 point = 0) (left right scale time : ℝ) (point : E) :
    deriv (fun other => gaussianMomentumCorrection (fun parameter => difference parameter point)
      left right scale other) time =
      gaussianMomentumCutoff left right (scale * time) • deriv (fun other => difference other point) time +
        ((scale * time) * deriv (gaussianMomentumCutoff left right) (scale * time)) •
          smoothDividedDifference difference time point := by
  have htime : ContDiff ℝ ∞ (fun other => difference other point) :=
    hsmooth.comp (contDiff_id.prodMk contDiff_const)
  have hcutoff := (((gaussianMomentumCutoff_smooth left right).differentiable (by simp)
    (scale * time)).hasDerivAt.scomp time (hasDerivAt_const_mul scale))
  have hderivative := hcutoff.smul (htime.differentiable (by simp) time).hasDerivAt
  have hderivativeValue := hderivative.deriv
  change deriv (fun other => gaussianMomentumCutoff left right (scale * other) • difference other point) time =
    gaussianMomentumCutoff left right (scale * time) • deriv (fun other => difference other point) time +
      (scale * deriv (gaussianMomentumCutoff left right) (scale * time)) • difference time point
    at hderivativeValue
  have hfactor := time_smul_smoothDividedDifference_of_zero difference hsmooth hzero time point
  calc
    _ = gaussianMomentumCutoff left right (scale * time) •
        deriv (fun other => difference other point) time +
        (scale * deriv (gaussianMomentumCutoff left right) (scale * time)) • difference time point := by
      simpa only [gaussianMomentumCorrection] using hderivativeValue
    _ = _ := by rw [← hfactor]; module

theorem exists_uniform_gaussianMomentumCorrection_derivative_bound
    (difference : ℝ → E → F) (hsmooth : ContDiff ℝ ∞ (Function.uncurry difference))
    (hzero : ∀ point, difference 0 point = 0)
    {times : Set ℝ} {points : Set E} (htimes : IsCompact times) (hpoints : IsCompact points)
    (left right : ℝ) (horder : left < right) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ scale : ℝ, ∀ time ∈ times, ∀ point ∈ points,
      ‖deriv (fun other => gaussianMomentumCorrection (fun parameter => difference parameter point)
        left right scale other) time‖ ≤ bound := by
  obtain ⟨cutoffBound, hcutoffBound, hcutoffEstimate⟩ :=
    exists_gaussianMomentumCutoff_weighted_derivative_bound left right horder
  have hderivative := timeDerivative_joint_smooth difference hsmooth
  have hdivided := smoothDividedDifference_smooth difference hsmooth
  have hcompact := htimes.prod hpoints
  obtain ⟨derivativeBound, hderivativeBound⟩ :=
    hcompact.bddAbove_image hderivative.continuous.norm.continuousOn
  obtain ⟨dividedBound, hdividedBound⟩ :=
    hcompact.bddAbove_image hdivided.continuous.norm.continuousOn
  let bound := |derivativeBound| + cutoffBound * |dividedBound| + 1
  have hboundPositive : 0 < bound := by
    dsimp only [bound]
    positivity
  refine ⟨bound, hboundPositive, ?_⟩
  intro scale time htime point hpoint
  rw [gaussianMomentumCorrection_deriv difference hsmooth hzero]
  have hfirst : ‖gaussianMomentumCutoff left right (scale * time) •
      deriv (fun other => difference other point) time‖ ≤ |derivativeBound| := by
    have hpointBound := hderivativeBound (mem_image_of_mem _
      (show (time, point) ∈ times ×ˢ points from ⟨htime, hpoint⟩))
    have hcutoff := gaussianMomentumCutoff_range left right (scale * time)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcutoff.1]
    exact (mul_le_mul_of_nonneg_right hcutoff.2 (norm_nonneg _)).trans
      (by simpa only [one_mul] using hpointBound.trans (le_abs_self derivativeBound))
  have hsecond : ‖((scale * time) * deriv (gaussianMomentumCutoff left right) (scale * time)) •
      smoothDividedDifference difference time point‖ ≤ cutoffBound * |dividedBound| := by
    have hpointBound := hdividedBound (mem_image_of_mem _
      (show (time, point) ∈ times ×ˢ points from ⟨htime, hpoint⟩))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hcutoffEstimate (scale * time))
      (hpointBound.trans (le_abs_self dividedBound)) (norm_nonneg _) hcutoffBound.le
  have hsum := (norm_add_le _ _).trans (add_le_add hfirst hsecond)
  dsimp only [bound]
  linarith only [hsum]

end Fields

end

end JSPPenrose.CollarConstraint
