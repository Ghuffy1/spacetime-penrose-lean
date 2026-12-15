module

public import JSPPenrose.JangPrincipal
public import JSPPenrose.MinimumHessian
public import JSPPenrose.AffineScalarDifferential

/-!
The regularized intrinsic Jang operator is written using the actual
metric gradient, Hessian, and trace. Interior extrema give a capillarity
height bound, which extends to compact domains with prescribed boundary
height bounds.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def jangWeight (data : SmoothInitialData M) (function : M → ℝ) (point : M) : ℝ :=
  Real.sqrt (1 + data.tangentNorm point (data.gradient function point) ^ 2)

def jangMeanCurvature (data : SmoothInitialData M) (function : M → ℝ) (point : M) : ℝ :=
  data.laplacian function point / data.jangWeight function point -
    data.hessianTensor function point (data.gradient function point) (data.gradient function point) /
      data.jangWeight function point ^ 3

def jangTensorTrace (data : SmoothInitialData M) (tensor : IntrinsicTensorField M)
    (function : M → ℝ) (point : M) : ℝ :=
  data.intrinsicTrace tensor point -
    tensor point (data.gradient function point) (data.gradient function point) /
      data.jangWeight function point ^ 2

def regularizedJang (data : SmoothInitialData M) (tensor : IntrinsicTensorField M)
    (parameter : ℝ) (function : M → ℝ) (point : M) : ℝ :=
  data.jangMeanCurvature function point - data.jangTensorTrace tensor function point -
    parameter * function point

theorem jangWeight_pos (data : SmoothInitialData M) (function : M → ℝ) (point : M) :
    0 < data.jangWeight function point := Real.sqrt_pos.mpr (by positivity)

theorem jangMeanCurvature_at_zero_gradient (data : SmoothInitialData M)
    (function : M → ℝ) (point : M) (hgradient : data.gradient function point = 0) :
    data.jangMeanCurvature function point = data.laplacian function point := by
  simp only [jangMeanCurvature, jangWeight, hgradient, data.tangentNorm_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_one, one_pow,
    div_one, map_zero, ContinuousLinearMap.zero_apply, sub_zero]

theorem jangTensorTrace_at_zero_gradient (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) (function : M → ℝ) (point : M)
    (hgradient : data.gradient function point = 0) :
    data.jangTensorTrace tensor function point = data.intrinsicTrace tensor point := by
  simp only [jangTensorTrace, hgradient, map_zero, ContinuousLinearMap.zero_apply,
    zero_div, sub_zero]

theorem regularizedJang_at_zero_gradient (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) (parameter : ℝ) (function : M → ℝ) (point : M)
    (hgradient : data.gradient function point = 0) :
    data.regularizedJang tensor parameter function point = data.laplacian function point -
      data.intrinsicTrace tensor point - parameter * function point := by
  rw [regularizedJang, data.jangMeanCurvature_at_zero_gradient function point hgradient,
    data.jangTensorTrace_at_zero_gradient tensor function point hgradient]

theorem jang_capillarity_lower_bound_at_minimum (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) (parameter bound : ℝ) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (point : M)
    (hinterior : (𝓡∂ 3).IsInteriorPoint point) (hminimum : IsLocalMin function point)
    (hequation : data.regularizedJang tensor parameter function point = 0)
    (htrace : |data.intrinsicTrace tensor point| ≤ bound) :
    -bound ≤ parameter * function point := by
  have hgradient := data.gradient_eq_zero_at_interior_minimum function
    (hsmooth.mdifferentiableAt (by simp)) hinterior hminimum
  have hlaplacian := data.laplacian_nonneg_at_interior_minimum function hsmooth hinterior hminimum
  rw [data.regularizedJang_at_zero_gradient tensor parameter function point hgradient] at hequation
  have hupperTrace := (abs_le.mp htrace).2
  linarith

theorem jang_capillarity_upper_bound_at_maximum (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) (parameter bound : ℝ) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (point : M)
    (hinterior : (𝓡∂ 3).IsInteriorPoint point) (hmaximum : IsLocalMax function point)
    (hequation : data.regularizedJang tensor parameter function point = 0)
    (htrace : |data.intrinsicTrace tensor point| ≤ bound) :
    parameter * function point ≤ bound := by
  have hnegativeGradient : data.gradient (fun other => -function other) point =
      -data.gradient function point := by
    simpa only [zero_add, neg_one_mul, neg_one_smul] using
      data.gradient_affine (hsmooth.mdifferentiableAt (by simp)) 0 (-1)
  have hgradient := data.gradient_eq_zero_at_interior_minimum (fun other => -function other)
    (hsmooth.neg.mdifferentiableAt (by simp)) hinterior hmaximum.neg
  rw [hnegativeGradient] at hgradient
  have hzeroGradient : data.gradient function point = 0 := neg_eq_zero.mp hgradient
  have hnegativeLaplacian : data.laplacian (fun other => -function other) point =
      -data.laplacian function point := by
    simpa only [zero_add, neg_one_mul] using data.laplacian_affine function hsmooth 0 (-1) point
  have hlaplacian := data.laplacian_nonneg_at_interior_minimum
    (fun other => -function other) hsmooth.neg hinterior hmaximum.neg
  rw [hnegativeLaplacian] at hlaplacian
  rw [data.regularizedJang_at_zero_gradient tensor parameter function point hzeroGradient] at hequation
  have hlowerTrace := (abs_le.mp htrace).1
  linarith

theorem regularizedJang_abs_le_on_compact (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) (parameter bound : ℝ) (hparameter : 0 < parameter)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (region : Set M) (hcompact : IsCompact region)
    (hinterior : ∀ point ∈ interior region, (𝓡∂ 3).IsInteriorPoint point)
    (hboundary : ∀ point ∈ region, point ∉ interior region → |function point| ≤ bound)
    (htrace : ∀ point ∈ interior region, |data.intrinsicTrace tensor point| ≤ parameter * bound)
    (hequation : ∀ point ∈ interior region, data.regularizedJang tensor parameter function point = 0) :
    ∀ point ∈ region, |function point| ≤ bound := by
  intro point hpoint
  obtain ⟨maximum, hmaximumRegion, hmaximum⟩ :=
    hcompact.exists_isMaxOn ⟨point, hpoint⟩ hsmooth.continuous.continuousOn
  have hupper : function maximum ≤ bound := by
    by_cases hmaximumInterior : maximum ∈ interior region
    · have hbound := data.jang_capillarity_upper_bound_at_maximum tensor parameter
        (parameter * bound) function hsmooth maximum (hinterior maximum hmaximumInterior)
        (hmaximum.isLocalMax (mem_interior_iff_mem_nhds.mp hmaximumInterior))
        (hequation maximum hmaximumInterior) (htrace maximum hmaximumInterior)
      exact (mul_le_mul_iff_right₀ hparameter).mp hbound
    · exact (abs_le.mp (hboundary maximum hmaximumRegion hmaximumInterior)).2
  obtain ⟨minimum, hminimumRegion, hminimum⟩ :=
    hcompact.exists_isMinOn ⟨point, hpoint⟩ hsmooth.continuous.continuousOn
  have hlower : -bound ≤ function minimum := by
    by_cases hminimumInterior : minimum ∈ interior region
    · have hbound := data.jang_capillarity_lower_bound_at_minimum tensor parameter
        (parameter * bound) function hsmooth minimum (hinterior minimum hminimumInterior)
        (hminimum.isLocalMin (mem_interior_iff_mem_nhds.mp hminimumInterior))
        (hequation minimum hminimumInterior) (htrace minimum hminimumInterior)
      apply (mul_le_mul_iff_right₀ hparameter).mp
      nlinarith only [hbound]
    · exact (abs_le.mp (hboundary minimum hminimumRegion hminimumInterior)).1
  exact abs_le.mpr ⟨hlower.trans (hminimum hpoint), (hmaximum hpoint).trans hupper⟩

end

end JSPPenrose.SmoothInitialData
