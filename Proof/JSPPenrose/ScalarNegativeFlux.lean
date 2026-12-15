module

public import JSPPenrose.ExteriorScalarLowerBound
public import JSPPenrose.RadialFluxSign
public import JSPPenrose.ScalarEquationFlux

/-!
For a positive smooth solution, first-derivative inverse-radius decay
gives finite weighted and Euclidean radial flux limits. The derived
positive inverse-radius lower bound makes their common limit negative.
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

theorem exists_negative_flux_limits_of_positive_solution
    (coefficients : ScalarEquationCoefficients endChart data)
    (hdecay : endChart.HasRequiredDecay data) (hcoreNonempty : endChart.compactSet.Nonempty)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hpositive : ∀ point, 0 < function point)
    (hfunctionDecay : DerivativeDecay 1 1 (function ∘ endChart.chart.symm))
    (hequation : ∀ point, data.laplacian function point + data.regularizedLaplacianSource function
      coefficients.drift coefficients.regularizer coefficients.forcing point = 0) :
    ∃ flux < (0 : ℝ),
      Tendsto (endChart.laplacianFlux data function) atTop (𝓝 flux) ∧
      Tendsto (fun radius => coordinateSphereIntegral radius
        (radialDerivative (function ∘ endChart.chart.symm))) atTop (𝓝 flux) := by
  have hlimit : Tendsto function (cocompact M) (𝓝 0) :=
    (endChart.tendsto_cocompact_iff_coordinates data hdecay hcoreNonempty function 0).mpr
      (hfunctionDecay.tendsto_zero (by norm_num))
  obtain ⟨constant, hconstant, radius, hradius, hrend, hlower⟩ :=
    coefficients.inverse_radius_lower_bound_of_positive_solution hdecay hcoreNonempty
      function hfunction hpositive hlimit hequation
  obtain ⟨flux, hweighted, hradial⟩ := endChart.exists_flux_limits_of_regularized_equation
    data function coefficients.drift coefficients.regularizer coefficients.forcing hfunction
    coefficients.drift_smooth.continuous coefficients.regularizer_smooth.continuous
    coefficients.forcing_smooth.continuous hdecay hfunctionDecay
    coefficients.beta coefficients.delta coefficients.beta_pos coefficients.delta_pos
    coefficients.drift_decay coefficients.regularizer_decay coefficients.forcing_decay
    (fun point _ => hequation point)
  have hcoordinateSmooth (point : SpatialPoint) (hpoint : radius < ‖point‖) :
      ContDiffAt ℝ ∞ (function ∘ endChart.chart.symm) point := by
    apply endChart.scalarInCoordinates_contDiffAt function hfunction
    rw [endChart.chart_target]
    exact hrend.trans_lt hpoint
  have hnegative := radialFluxLimit_neg_of_inverse_radius_rpow_lower_bound
    hradius hconstant hcoordinateSmooth (hfunctionDecay.tendsto_zero (by norm_num)) hlower hradial
  exact ⟨flux, hnegative.2, hweighted, hradial⟩

end

end JSPPenrose.ScalarEquationCoefficients
