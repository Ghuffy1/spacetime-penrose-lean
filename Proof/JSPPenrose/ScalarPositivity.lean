module

public import JSPPenrose.MinimumHessian

/-!
Strict superharmonicity, a negative inward boundary derivative and a
zero limit at infinity force positivity. The constructed regularized
scalar equation supplies the required strict Laplacian sign.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace SmoothInitialData

theorem nonnegative_of_laplacian_neg (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hlimit : Tendsto function (cocompact M) (𝓝 0))
    (hboundary : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) < 0)
    (hlaplacian : ∀ point : M, (𝓡∂ 3).IsInteriorPoint point → data.laplacian function point < 0)
    (point : M) : 0 ≤ function point := by
  by_contra hnegative
  obtain ⟨minimum, hminimum, _⟩ := exists_negative_global_minimum function hfunction.continuous
    hlimit point (lt_of_not_ge hnegative)
  have hinterior := data.global_minimum_isInterior_of_inwardDerivative_neg function hfunction hboundary hminimum
  have hnonnegative := data.laplacian_nonneg_at_interior_minimum function hfunction hinterior
    (hminimum.isLocalMin (by simp))
  exact (not_lt_of_ge hnonnegative) (hlaplacian minimum hinterior)

theorem positive_of_laplacian_neg (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hlimit : Tendsto function (cocompact M) (𝓝 0))
    (hboundary : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) < 0)
    (hlaplacian : ∀ point : M, (𝓡∂ 3).IsInteriorPoint point → data.laplacian function point < 0)
    (point : M) : 0 < function point := by
  have hnonnegative := data.nonnegative_of_laplacian_neg function hfunction hlimit hboundary hlaplacian
  by_contra hpositive
  have hzero : function point = 0 := le_antisymm (le_of_not_gt hpositive) (hnonnegative point)
  have hminimum : IsMinOn function univ point := by
    intro other _
    change function point ≤ function other
    rw [hzero]
    exact hnonnegative other
  have hinterior := data.global_minimum_isInterior_of_inwardDerivative_neg function hfunction hboundary hminimum
  have hnonnegativeLaplacian := data.laplacian_nonneg_at_interior_minimum function hfunction hinterior
    (hminimum.isLocalMin (by simp))
  exact (not_lt_of_ge hnonnegativeLaplacian) (hlaplacian point hinterior)

end SmoothInitialData

namespace ScalarEquationCoefficients

variable {endChart : AsymptoticEnd M} {data : SmoothInitialData M}

theorem laplacian_neg_of_equation (coefficients : ScalarEquationCoefficients endChart data)
    (function : M → ℝ)
    (hequation : ∀ point, data.laplacian function point + data.regularizedLaplacianSource function
      coefficients.drift coefficients.regularizer coefficients.forcing point = 0) (point : M) :
    data.laplacian function point < 0 := by
  have hdrift : 0 ≤ coefficients.drift point := (Real.sqrt_nonneg _).trans (coefficients.drift_dominates point)
  have hsource : 0 < data.regularizedLaplacianSource function coefficients.drift
      coefficients.regularizer coefficients.forcing point :=
    add_pos_of_nonneg_of_pos (mul_nonneg hdrift (Real.sqrt_nonneg _)) (coefficients.forcing_pos point)
  have h := hequation point
  linarith

theorem solution_positive_of_limit (coefficients : ScalarEquationCoefficients endChart data)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hlimit : Tendsto function (cocompact M) (𝓝 0))
    (hboundary : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) < 0)
    (hequation : ∀ point, data.laplacian function point + data.regularizedLaplacianSource function
      coefficients.drift coefficients.regularizer coefficients.forcing point = 0) :
    ∀ point : M, 0 < function point :=
  data.positive_of_laplacian_neg function hfunction hlimit hboundary
    (fun point _ => coefficients.laplacian_neg_of_equation function hequation point)

theorem solution_positive_of_decay [T2Space M] [ConnectedSpace M]
    (coefficients : ScalarEquationCoefficients endChart data) (hcore : endChart.compactSet.Nonempty)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hdecay : endChart.HasRequiredDecay data)
    (hfunctionDecay : DerivativeDecay 1 1 (function ∘ endChart.chart.symm))
    (hboundary : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) < 0)
    (hequation : ∀ point, data.laplacian function point + data.regularizedLaplacianSource function
      coefficients.drift coefficients.regularizer coefficients.forcing point = 0) :
    ∀ point : M, 0 < function point := by
  have hlimit : Tendsto function (cocompact M) (𝓝 0) :=
    (endChart.tendsto_cocompact_iff_coordinates data hdecay hcore function 0).mpr
      (hfunctionDecay.tendsto_zero (by norm_num))
  exact coefficients.solution_positive_of_limit function hfunction hlimit hboundary hequation

end ScalarEquationCoefficients

end

end JSPPenrose
