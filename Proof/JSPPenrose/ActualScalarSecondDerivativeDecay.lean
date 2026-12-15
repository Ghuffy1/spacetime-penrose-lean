module

public import JSPPenrose.ExteriorScalarSecondDerivativeDecay
public import JSPPenrose.DifferentiatedScalarCoefficients

/-!
The actual positive smooth scalar can be chosen with inverse-square
first derivative decay and inverse-cube second derivative decay by selecting the differentiated coefficient
package before solving the scalar equation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_positive_smooth_scalar_with_second_derivative_decay
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty) :
    ∃ coefficients : ScalarEquationCoefficients endChart data,
      ∃ function : M → ℝ,
        ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function ∧
        (∀ point, 0 < function point) ∧
        (∀ point : BoundaryPoint M,
          mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = -1) ∧
        Tendsto function (cocompact M) (𝓝 0) ∧
        LocalScalarWeakEquations data function coefficients.drift coefficients.regularizer coefficients.forcing ∧
        (∀ point, data.laplacian function point + data.regularizedLaplacianSource function
          coefficients.drift coefficients.regularizer coefficients.forcing point = 0) ∧
        DerivativeDecay 2 1 (function ∘ endChart.chart.symm) := by
  obtain ⟨coefficients, hdrift, hregularizer, hforcing⟩ :=
    endChart.exists_scalarEquationCoefficients_with_derivative_decay data hdecay hcore
  obtain ⟨function, hsmooth, hpositive, hneumann, hlimit, hweak, hequation, hvalue⟩ :=
    coefficients.exists_decaying_smooth_positive_solution_with_value_decay hdecay hcore
  have hsecond := endChart.second_derivative_decay_of_regularized_equation data coefficients hdecay
    hdrift hregularizer hforcing function hsmooth hvalue (fun point => by
      have h := hequation point
      linarith)
  exact ⟨coefficients, function, hsmooth, hpositive, hneumann, hlimit, hweak, hequation, hsecond⟩

end

end JSPPenrose.AsymptoticEnd
