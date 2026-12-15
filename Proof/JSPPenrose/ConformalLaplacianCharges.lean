module

public import JSPPenrose.LaplacianRadialFlux

/-!
An integrable Laplacian and inverse-radius decay produce the radial
flux limit used by the conformal ADM formulas. The same limit controls
the charges of every nonnegative parameter in the affine family.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold NNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

theorem exists_conformalPerturbation_chargeFamily_of_integrable_laplacian
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (direction : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction)
    (hnonnegative : ∀ point, 0 ≤ direction point)
    (hdecay : endChart.HasRequiredDecay data)
    (hdirection : DerivativeDecay 2 1 (fun point => direction (endChart.chart.symm point)))
    (hintegrable : Integrable (data.laplacian direction) data.volume)
    (original : ADMCharges (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data)) :
    ∃ radialFlux : ℝ,
      Tendsto (fun radius => coordinateSphereIntegral radius
        (radialDerivative (fun point => direction (endChart.chart.symm point)))) atTop (𝓝 radialFlux) ∧
      ∀ (parameter : ℝ) (hparameter : 0 ≤ parameter),
        ∃ transformed : ADMCharges
            (endChart.metricInCoordinates
              (data.conformalPerturbation direction hsmooth hnonnegative parameter hparameter))
            (endChart.tensorInCoordinates
              (data.conformalPerturbation direction hsmooth hnonnegative parameter hparameter)),
          transformed.energy = original.energy - parameter * radialFlux / (2 * Real.pi) ∧
            transformed.momentum = original.momentum := by
  obtain ⟨radialFlux, hflux⟩ := endChart.exists_radialFlux_limit_of_integrable_laplacian
    data direction hsmooth hdecay (hdirection.mono_order (by norm_num)) hintegrable
  refine ⟨radialFlux, hflux, ?_⟩
  intro parameter hparameter
  exact endChart.exists_conformalPerturbation_admCharges data direction hsmooth hnonnegative
    parameter hparameter hdecay 1 (by norm_num) hdirection original radialFlux hflux

variable [ConnectedSpace M]

theorem penrose_of_conformalPerturbation_bounds_of_integrable_laplacian
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hcore : endChart.compactSet.Nonempty) (direction : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction)
    (hnonnegative : ∀ point, 0 ≤ direction point)
    (hdecay : endChart.HasRequiredDecay data)
    (hdirection : DerivativeDecay 2 1 (fun point => direction (endChart.chart.symm point)))
    (hintegrable : Integrable (data.laplacian direction) data.volume)
    (original : ADMCharges (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data))
    (hstrictBounds : ∀ (parameter : ℝ≥0), 0 < parameter →
      ∀ transformed : ADMCharges
          (endChart.metricInCoordinates
            (data.conformalPerturbation direction hsmooth hnonnegative parameter parameter.property))
          (endChart.tensorInCoordinates
            (data.conformalPerturbation direction hsmooth hnonnegative parameter parameter.property)),
        penroseAreaRadius
            (data.conformalPerturbation direction hsmooth hnonnegative parameter parameter.property).minimumSmoothEnclosingArea ≤
          transformed.mass) :
    penroseAreaRadius data.minimumSmoothEnclosingArea ≤ original.mass := by
  obtain ⟨radialFlux, hflux⟩ := endChart.exists_radialFlux_limit_of_integrable_laplacian
    data direction hsmooth hdecay (hdirection.mono_order (by norm_num)) hintegrable
  exact endChart.penrose_of_conformalPerturbation_bounds_of_decay data hcore direction hsmooth
    hnonnegative hdecay 1 (by norm_num) hdirection original radialFlux hflux hstrictBounds

end

end JSPPenrose.AsymptoticEnd
