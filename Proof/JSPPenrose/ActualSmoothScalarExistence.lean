module

public import JSPPenrose.ActualScalarExistence
public import JSPPenrose.GlobalScalarSmoothness
public import JSPPenrose.SmoothScalarEquation
public import JSPPenrose.ScalarValueDecay

/-!
The actual decaying C2 solution is smooth by the local weak-equation
bootstrap. Its equation extends to every manifold point by continuity.
The original coefficient positivity and inward Neumann datum then imply
strict positivity of this same scalar.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ScalarEquationCoefficients

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {endChart : AsymptoticEnd M} {data : SmoothInitialData M}

theorem exists_decaying_smooth_positive_solution
    (coefficients : ScalarEquationCoefficients endChart data)
    (hdecay : endChart.HasRequiredDecay data) (hcoreNonempty : endChart.compactSet.Nonempty) :
    ∃ solution : M → ℝ,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ solution ∧
      (∀ point, 0 < solution point) ∧
      (∀ point : BoundaryPoint M,
        mvfderiv (I := 𝓡∂ 3) solution point.val (data.boundaryUnitNormal.value point) = -1) ∧
      Tendsto solution (cocompact M) (𝓝 0) ∧
      LocalScalarWeakEquations data solution coefficients.drift coefficients.regularizer coefficients.forcing ∧
      ∀ point, data.laplacian solution point + data.regularizedLaplacianSource solution
        coefficients.drift coefficients.regularizer coefficients.forcing point = 0 := by
  obtain ⟨solution, hC2, hneumann, hlimit, hweak, hequation⟩ :=
    coefficients.exists_decaying_C2_solution hdecay hcoreNonempty
  obtain ⟨lift, hlift, _hsupport, _hnonpositive, _hboundary, hliftNeumann⟩ :=
    data.exists_compact_neumann_lift endChart
  have hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ solution :=
    LocalScalarWeakEquations.smooth_of_C2 data solution
      coefficients.drift coefficients.regularizer coefficients.forcing lift
      hC2 coefficients.drift_smooth coefficients.regularizer_smooth coefficients.forcing_smooth
      hlift coefficients.regularizer_pos hliftNeumann hweak
  obtain ⟨hpositive, heverywhere⟩ := coefficients.positive_and_equation_of_smooth_limit
    solution hsmooth hlimit hneumann hequation
  exact ⟨solution, hsmooth, hpositive, hneumann, hlimit, hweak, heverywhere⟩

theorem exists_decaying_smooth_positive_solution_with_value_decay
    (coefficients : ScalarEquationCoefficients endChart data)
    (hdecay : endChart.HasRequiredDecay data) (hcoreNonempty : endChart.compactSet.Nonempty) :
    ∃ solution : M → ℝ,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ solution ∧
      (∀ point, 0 < solution point) ∧
      (∀ point : BoundaryPoint M,
        mvfderiv (I := 𝓡∂ 3) solution point.val (data.boundaryUnitNormal.value point) = -1) ∧
      Tendsto solution (cocompact M) (𝓝 0) ∧
      LocalScalarWeakEquations data solution coefficients.drift coefficients.regularizer coefficients.forcing ∧
      (∀ point, data.laplacian solution point + data.regularizedLaplacianSource solution
        coefficients.drift coefficients.regularizer coefficients.forcing point = 0) ∧
      DerivativeDecay 0 1 (solution ∘ endChart.chart.symm) := by
  obtain ⟨solution, hsmooth, hpositive, hneumann, hlimit, hweak, hequation⟩ :=
    coefficients.exists_decaying_smooth_positive_solution hdecay hcoreNonempty
  exact ⟨solution, hsmooth, hpositive, hneumann, hlimit, hweak, hequation,
    coefficients.value_decay_of_zero_limit hdecay hcoreNonempty solution hsmooth
      (fun point => (hpositive point).le) hlimit (fun point _ => hequation point)⟩

end

end JSPPenrose.ScalarEquationCoefficients
