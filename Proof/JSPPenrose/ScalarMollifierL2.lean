module

public import JSPPenrose.CoordinateConstraints
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.MeasureTheory.Function.L2Space

/-! Normalized nonnegative scalar mollification contracts the actual L2 integral. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open ContinuousLinearMap Filter MeasureTheory
open scoped Convolution ENNReal

theorem normed_mollifier_square_le_convolution
    (bump : ContDiffBump (0 : SpatialPoint)) (function : SpatialPoint → ℝ)
    (hfunction : MemLp function 2 volume) (point : SpatialPoint) :
    (bump.normed volume ⋆[lsmul ℝ ℝ, volume] function) point ^ 2 ≤
      (bump.normed volume ⋆[lsmul ℝ ℝ, volume] (fun other => function other ^ 2)) point := by
  let kernel := bump.normed volume
  let average := (kernel ⋆[lsmul ℝ ℝ, volume] function) point
  have hfirst : Integrable (fun other => kernel other * function (point - other)) volume := by
    simpa only [ConvolutionExistsAt, lsmul_apply, smul_eq_mul] using
      (bump.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
        bump.continuous_normed (hfunction.locallyIntegrable (by norm_num)) point)
  have hsecond : Integrable (fun other => kernel other * function (point - other) ^ 2) volume := by
    simpa only [ConvolutionExistsAt, lsmul_apply, smul_eq_mul] using
      (bump.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
        bump.continuous_normed hfunction.integrable_sq.locallyIntegrable point)
  have hkernel : Integrable kernel volume := bump.integrable_normed
  have hfirstValue : (∫ other, kernel other * function (point - other)) = average := by
    simp only [average, convolution_def, lsmul_apply, smul_eq_mul]
  have hkernelValue : (∫ other, kernel other) = 1 := bump.integral_normed
  have hvariance : 0 ≤ ∫ other, kernel other * (function (point - other) - average) ^ 2 :=
    integral_nonneg (fun other => mul_nonneg (bump.nonneg_normed other) (sq_nonneg _))
  have hexpansion : (∫ other, kernel other * (function (point - other) - average) ^ 2) =
      (kernel ⋆[lsmul ℝ ℝ, volume] (fun other => function other ^ 2)) point - average ^ 2 := by
    calc
      _ = ∫ other, (kernel other * function (point - other) ^ 2 -
          (2 * average) * (kernel other * function (point - other))) + average ^ 2 * kernel other := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun other => by ring)
      _ = (∫ other, kernel other * function (point - other) ^ 2) -
          (2 * average) * (∫ other, kernel other * function (point - other)) +
            average ^ 2 * (∫ other, kernel other) := by
        have hsub : Integrable (fun other => kernel other * function (point - other) ^ 2 -
            (2 * average) * (kernel other * function (point - other))) volume := by
          exact (hsecond.sub (hfirst.const_mul (2 * average))).congr
            (Eventually.of_forall fun _ => rfl)
        rw [integral_add hsub (hkernel.const_mul (average ^ 2)),
          integral_sub hsecond (hfirst.const_mul (2 * average)),
          integral_const_mul, integral_const_mul]
      _ = _ := by
        rw [hfirstValue, hkernelValue]
        simp only [convolution_def, lsmul_apply, smul_eq_mul]
        ring
  rw [hexpansion] at hvariance
  exact sub_nonneg.mp hvariance

theorem normed_mollifier_memLp_and_integral_square_le
    (bump : ContDiffBump (0 : SpatialPoint)) (function : SpatialPoint → ℝ)
    (hfunction : MemLp function 2 volume) :
    MemLp (bump.normed volume ⋆[lsmul ℝ ℝ, volume] function) 2 volume ∧
      (∫ point, (bump.normed volume ⋆[lsmul ℝ ℝ, volume] function) point ^ 2) ≤
        ∫ point, function point ^ 2 := by
  let mollified := bump.normed volume ⋆[lsmul ℝ ℝ, volume] function
  let majorant := bump.normed volume ⋆[lsmul ℝ ℝ, volume] (fun point => function point ^ 2)
  have hmajorant : Integrable majorant volume :=
    bump.integrable_normed.integrable_convolution (lsmul ℝ ℝ) hfunction.integrable_sq
  have hcontinuous : Continuous mollified :=
    bump.hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
      bump.continuous_normed (hfunction.locallyIntegrable (by norm_num))
  have hbound (point : SpatialPoint) : mollified point ^ 2 ≤ majorant point :=
    normed_mollifier_square_le_convolution bump function hfunction point
  have hmeasurable : AEStronglyMeasurable (fun point => mollified point ^ 2) volume := by
    exact ((hcontinuous.pow 2).aestronglyMeasurable
      (μ := (volume : Measure SpatialPoint))).congr (Eventually.of_forall fun _ => rfl)
  have hsquare : Integrable (fun point => mollified point ^ 2) volume :=
    hmajorant.mono_nonneg hmeasurable (Eventually.of_forall (fun point => sq_nonneg _))
      (Eventually.of_forall hbound)
  refine ⟨(memLp_two_iff_integrable_sq hcontinuous.aestronglyMeasurable).mpr hsquare, ?_⟩
  calc
    _ ≤ ∫ point, majorant point := integral_mono hsquare hmajorant hbound
    _ = ∫ point, function point ^ 2 := by
      rw [show (∫ point, majorant point) =
          (lsmul ℝ ℝ) (∫ point, bump.normed volume point) (∫ point, function point ^ 2) from
        integral_convolution (lsmul ℝ ℝ) bump.integrable_normed hfunction.integrable_sq]
      simp only [bump.integral_normed, lsmul_apply, smul_eq_mul, one_mul]

theorem right_normed_mollifier_memLp_and_integral_square_le
    (bump : ContDiffBump (0 : SpatialPoint)) (function : SpatialPoint → ℝ)
    (hfunction : MemLp function 2 volume) :
    MemLp (function ⋆[lsmul ℝ ℝ, volume] bump.normed volume) 2 volume ∧
      (∫ point, (function ⋆[lsmul ℝ ℝ, volume] bump.normed volume) point ^ 2) ≤
        ∫ point, function point ^ 2 := by
  have hflip : (lsmul ℝ ℝ).flip = lsmul ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro first
    apply ContinuousLinearMap.ext
    intro second
    simp only [ContinuousLinearMap.flip_apply, lsmul_apply, smul_eq_mul]
    exact mul_comm second first
  have hcommute : (function ⋆[lsmul ℝ ℝ, volume] bump.normed volume) =
      (bump.normed volume ⋆[lsmul ℝ ℝ, volume] function) :=
    convolution_symm (lsmul ℝ ℝ) hflip
  rw [hcommute]
  exact normed_mollifier_memLp_and_integral_square_le bump function hfunction

end

end JSPPenrose
