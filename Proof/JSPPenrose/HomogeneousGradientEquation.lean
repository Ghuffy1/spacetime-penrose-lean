module

public import JSPPenrose.DriftStrongMaximum

/-!
The normalized gradient represents the homogeneous scalar equation as a
linear drift equation, including at critical points. Its metric norm is
bounded by one, so the bounded-drift strong maximum principle applies.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem unitGradient_norm_le_one (data : SmoothInitialData M)
    (function : M → ℝ) (point : M) :
    data.tangentNorm point (data.unitGradient function point) ≤ 1 := by
  rw [unitGradient, data.tangentNorm_smul, abs_inv,
    abs_of_nonneg (data.tangentNorm_nonneg _ _)]
  by_cases hzero : data.tangentNorm point (data.gradient function point) = 0
  · simp [hzero]
  · rw [inv_mul_cancel₀ hzero]

theorem unitGradient_derivative_eq_norm (data : SmoothInitialData M)
    (function : M → ℝ) (point : M) :
    mvfderiv (I := 𝓡∂ 3) function point (data.unitGradient function point) =
      data.tangentNorm point (data.gradient function point) := by
  rw [unitGradient, map_smul, smul_eq_mul, ← data.gradient_pairing,
    ← data.tangentNorm_sq]
  by_cases hzero : data.tangentNorm point (data.gradient function point) = 0
  · simp [hzero]
  · field_simp

def gradientDrift (data : SmoothInitialData M) (coefficient function : M → ℝ) :
    SpatialVectorField M :=
  fun point => coefficient point • data.unitGradient function point

theorem gradientDrift_norm_le (data : SmoothInitialData M)
    (coefficient function : M → ℝ) (point : M) :
    data.tangentNorm point (data.gradientDrift coefficient function point) ≤ |coefficient point| := by
  rw [gradientDrift, data.tangentNorm_smul]
  exact (mul_le_mul_of_nonneg_left (data.unitGradient_norm_le_one function point)
    (abs_nonneg _)).trans_eq (mul_one _)

theorem gradientDrift_operator (data : SmoothInitialData M)
    (coefficient function : M → ℝ) (point : M) :
    data.driftLaplacian (data.gradientDrift coefficient function) function point =
      data.laplacian function point +
        coefficient point * data.tangentNorm point (data.gradient function point) := by
  rw [driftLaplacian, gradientDrift, map_smul, smul_eq_mul,
    data.unitGradient_derivative_eq_norm]

theorem constant_of_homogeneous_gradient_equation [PreconnectedSpace M]
    (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (coefficient : M → ℝ) (hcoefficient : Continuous coefficient)
    (hequation : ∀ point ∈ (𝓡∂ 3).interior M,
      -data.laplacian function point =
        coefficient point * data.tangentNorm point (data.gradient function point))
    (point : M) (hpoint : (𝓡∂ 3).IsInteriorPoint point)
    (hmaximum : ∀ other, function other ≤ function point) :
    ∀ other, function other = function point := by
  apply data.strong_maximum_principle_with_drift function hsmooth
    (data.gradientDrift coefficient function) (fun other => |coefficient other|)
    hcoefficient.abs (data.gradientDrift_norm_le coefficient function) ?_ point hpoint hmaximum
  intro other hother
  rw [data.gradientDrift_operator]
  linarith [hequation other hother]

end

end JSPPenrose.SmoothInitialData
