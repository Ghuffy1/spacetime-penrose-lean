module

public import JSPPenrose.LevelTensorTrace
public import JSPPenrose.AffineScalarDifferential

/-!
Adding a constant to a defining function preserves its gradient,
normalized gradient, level mean curvature and level tensor trace.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem gradient_sub_const (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (constant : ℝ) (point : M) :
    data.gradient (fun other => function other - constant) point = data.gradient function point := by
  have h := data.gradient_affine (point := point) (hfunction.mdifferentiableAt (by simp)) (-constant) 1
  simpa only [one_mul, sub_eq_add_neg, add_comm, one_smul] using h

theorem unitGradient_sub_const (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (constant : ℝ) (point : M) :
    data.unitGradient (fun other => function other - constant) point = data.unitGradient function point := by
  unfold unitGradient
  rw [data.gradient_sub_const function hfunction constant point]

theorem hessianTensor_sub_const (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (constant : ℝ) (point : M) :
    data.hessianTensor (fun other => function other - constant) point = data.hessianTensor function point := by
  ext direction vector
  have h := data.hessianTensor_affine function hfunction (-constant) 1 point direction vector
  simpa only [one_mul, sub_eq_add_neg, add_comm] using h

theorem laplacian_sub_const (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (constant : ℝ) (point : M) :
    data.laplacian (fun other => function other - constant) point = data.laplacian function point := by
  have h := data.laplacian_affine function hfunction (-constant) 1 point
  simpa only [one_mul, sub_eq_add_neg, add_comm] using h

theorem levelMeanCurvature_sub_const (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (constant : ℝ) (point : M) :
    data.levelMeanCurvature (fun other => function other - constant) point =
      data.levelMeanCurvature function point := by
  unfold levelMeanCurvature
  rw [data.laplacian_sub_const function hfunction constant point,
    data.hessianTensor_sub_const function hfunction constant point,
    data.unitGradient_sub_const function hfunction constant point,
    data.gradient_sub_const function hfunction constant point]

theorem levelTensorTrace_sub_const (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (constant : ℝ) (point : M) :
    data.levelTensorTrace (fun other => function other - constant) point =
      data.levelTensorTrace function point := by
  unfold levelTensorTrace
  rw [data.unitGradient_sub_const function hfunction constant point]

theorem levelExpansion_smoothAt (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (sign : HorizonSign)
    {point : M} (hregular : mvfderiv (I := 𝓡∂ 3) function point ≠ 0) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun other => data.levelMeanCurvature function other +
      sign.factor * data.levelTensorTrace function other) point := by
  have hmean := (data.joint_levelMeanCurvature_smoothAt function (fun _ => 1)
    hfunction contMDiff_const hregular).comp point (contMDiffAt_const.prodMk contMDiffAt_id)
  have htensor := (data.joint_levelTensorTrace_smoothAt function (fun _ => 1)
    hfunction contMDiff_const hregular).comp point (contMDiffAt_const.prodMk contMDiffAt_id)
  have hconstant : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun _ : M => sign.factor) point := contMDiffAt_const
  have hsum := hmean.add (hconstant.mul htensor)
  have hequal :
      (fun other : M => data.levelMeanCurvature function other +
        sign.factor * data.levelTensorTrace function other) =
      ((fun parameterPoint : ℝ × M => data.levelMeanCurvature
          (fun other => function other - parameterPoint.1 * 1) parameterPoint.2) ∘ Prod.mk (0 : ℝ)) +
        (fun _ : M => sign.factor) *
          ((fun parameterPoint : ℝ × M => data.levelTensorTrace
            (fun other => function other - parameterPoint.1 * 1) parameterPoint.2) ∘ Prod.mk (0 : ℝ)) := by
    funext other
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, zero_mul, sub_zero]
  rw [← hequal] at hsum
  exact hsum

end

end JSPPenrose.SmoothInitialData
