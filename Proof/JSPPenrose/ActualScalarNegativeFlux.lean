module

public import JSPPenrose.ActualScalarFirstDerivativeDecay
public import JSPPenrose.ScalarNegativeFlux

/-!
The original asymptotically flat data have a positive smooth scalar
with the required physical Neumann derivative and inverse-radius decay
through first order. Its weighted and Euclidean radial fluxes converge
to the same strictly negative value.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_positive_smooth_scalar_with_negative_flux
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty) :
    ∃ coefficients : ScalarEquationCoefficients endChart data,
      ∃ function : M → ℝ,
        ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function ∧
        (∀ point, 0 < function point) ∧
        (∀ point : BoundaryPoint M,
          mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = -1) ∧
        Tendsto function (cocompact M) (𝓝 0) ∧
        LocalScalarWeakEquations data function coefficients.drift
          coefficients.regularizer coefficients.forcing ∧
        (∀ point, data.laplacian function point + data.regularizedLaplacianSource function
          coefficients.drift coefficients.regularizer coefficients.forcing point = 0) ∧
        DerivativeDecay 1 1 (function ∘ endChart.chart.symm) ∧
        ∃ flux < (0 : ℝ),
          Tendsto (endChart.laplacianFlux data function) atTop (𝓝 flux) ∧
          Tendsto (fun radius => coordinateSphereIntegral radius
            (radialDerivative (function ∘ endChart.chart.symm))) atTop (𝓝 flux) := by
  obtain ⟨coefficients, function, hsmooth, hpositive, hneumann, hlimit,
    hweak, hequation, hfirst⟩ :=
      endChart.exists_positive_smooth_scalar_with_first_derivative_decay data hdecay hcore
  obtain ⟨flux, hnegative, hweighted, hradial⟩ :=
    coefficients.exists_negative_flux_limits_of_positive_solution hdecay hcore
      function hsmooth hpositive hfirst hequation
  exact ⟨coefficients, function, hsmooth, hpositive, hneumann, hlimit,
    hweak, hequation, hfirst, flux, hnegative, hweighted, hradial⟩

end

end JSPPenrose.AsymptoticEnd
