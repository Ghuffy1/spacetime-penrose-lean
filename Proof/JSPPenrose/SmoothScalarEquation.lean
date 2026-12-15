module

public import JSPPenrose.ScalarPositivity
public import JSPPenrose.InteriorConnectivity
public import JSPPenrose.CofinalScalarWeakSolution

/-!
The continuous equation of a smooth scalar holds at every manifold point
when it holds on the dense manifold interior. The actual scalar
coefficients then give strict positivity from the zero limit at infinity
and the prescribed negative inward derivative.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

namespace SmoothInitialData

theorem regularized_equation_everywhere_of_interior
    (data : SmoothInitialData M) (function drift regularizer forcing : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing)
    (hequation : ∀ point, (𝓡∂ 3).IsInteriorPoint point →
      -data.laplacian function point =
        data.regularizedLaplacianSource function drift regularizer forcing point) :
    ∀ point, data.laplacian function point +
      data.regularizedLaplacianSource function drift regularizer forcing point = 0 := by
  have hlaplacian : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.laplacian function) :=
    fun point => data.laplacian_smoothAt (hfunction.contMDiffAt (x := point))
  have hcontinuous : Continuous (fun point => data.laplacian function point +
      data.regularizedLaplacianSource function drift regularizer forcing point) :=
    hlaplacian.continuous.add
      (data.regularizedLaplacianSource_continuous function drift regularizer forcing
        hfunction hdrift hregularizer hforcing)
  have hinterior : EqOn (fun point => data.laplacian function point +
      data.regularizedLaplacianSource function drift regularizer forcing point)
      (fun _ => 0) ((𝓡∂ 3).interior M) := by
    intro point hpoint
    have h := hequation point hpoint
    linarith
  intro point
  exact hinterior.closure hcontinuous continuous_const (manifoldInterior_dense point)

end SmoothInitialData

namespace ScalarEquationCoefficients

variable {endChart : AsymptoticEnd M} {data : SmoothInitialData M}

theorem positive_and_equation_of_smooth_limit
    (coefficients : ScalarEquationCoefficients endChart data)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hlimit : Tendsto function (cocompact M) (𝓝 0))
    (hneumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = -1)
    (hequation : ∀ point, (𝓡∂ 3).IsInteriorPoint point →
      -data.laplacian function point = data.regularizedLaplacianSource function
        coefficients.drift coefficients.regularizer coefficients.forcing point) :
    (∀ point, 0 < function point) ∧
      ∀ point, data.laplacian function point + data.regularizedLaplacianSource function
        coefficients.drift coefficients.regularizer coefficients.forcing point = 0 := by
  have heverywhere := data.regularized_equation_everywhere_of_interior
    function coefficients.drift coefficients.regularizer coefficients.forcing hfunction
    coefficients.drift_smooth.continuous coefficients.regularizer_smooth.continuous
    coefficients.forcing_smooth.continuous hequation
  refine ⟨coefficients.solution_positive_of_limit function hfunction hlimit ?_ heverywhere, heverywhere⟩
  intro point
  rw [hneumann point]
  norm_num

end ScalarEquationCoefficients

end

end JSPPenrose
