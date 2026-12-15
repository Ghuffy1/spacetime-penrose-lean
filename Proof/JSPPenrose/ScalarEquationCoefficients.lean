module

public import JSPPenrose.RegularizedDrift

/-!
Construction of smooth coefficients for the regularized scalar equation
from the original asymptotically flat data. The scalar solution remains
an input to the subsequent flux and strict-energy implications.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

structure ScalarEquationCoefficients (endChart : AsymptoticEnd M) (data : SmoothInitialData M) where
  beta : ℝ
  beta_pos : 0 < beta
  delta : ℝ
  delta_pos : 0 < delta
  delta_lt_beta : delta < beta
  delta_lt_one : delta < 1
  drift : M → ℝ
  regularizer : M → ℝ
  forcing : M → ℝ
  drift_smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift
  regularizer_smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer
  forcing_smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing
  drift_dominates : ∀ point, Real.sqrt (data.intrinsicTensorNormSq data.secondFundamentalForm point) ≤ drift point
  regularizer_pos : ∀ point, 0 < regularizer point
  forcing_pos : ∀ point, 0 < forcing point
  drift_decay : DerivativeDecay 0 (1 + beta) (drift ∘ endChart.chart.symm)
  regularizer_decay : DerivativeDecay 0 2 (regularizer ∘ endChart.chart.symm)
  forcing_decay : DerivativeDecay 0 (3 + delta) (forcing ∘ endChart.chart.symm)

namespace AsymptoticEnd

theorem exists_scalarEquationCoefficients [T2Space M] (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    Nonempty (ScalarEquationCoefficients endChart data) := by
  have horiginal := hdecay
  obtain ⟨rate, hrate, _, htensor⟩ := horiginal
  let beta := rate / 2
  have hbeta : 0 < beta := by dsimp [beta]; linarith
  let delta := min (beta / 2) (1 / 2)
  have hdelta : 0 < delta := lt_min (by positivity) (by norm_num)
  have hdeltabeta : delta < beta := (min_le_left _ _).trans_lt (by linarith)
  have hdeltaone : delta < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have htensorSlower : TensorDecay 1 (1 + beta) (endChart.tensorInCoordinates data) := by
    change DerivativeDecay 1 (1 + beta) (endChart.tensorInCoordinates data)
    exact (show DerivativeDecay 1 (rate + 1) (endChart.tensorInCoordinates data) from htensor).mono_rate
      (by dsimp [beta]; linarith)
  obtain ⟨driftRegularizer, hdriftRegularizer, hdriftRegularizerValues, hdriftRegularizerDecay⟩ :=
    endChart.exists_smooth_positive_decay_weight data hdecay (1 + beta) (by linarith)
  obtain ⟨regularizer, hregularizer, hregularizerValues, hregularizerDecay⟩ :=
    endChart.exists_smooth_positive_decay_weight data hdecay 2 (by norm_num)
  obtain ⟨forcing, hforcing, hforcingValues, hforcingDecay⟩ :=
    endChart.exists_smooth_positive_decay_weight data hdecay (3 + delta) (by linarith)
  exact ⟨{
    beta := beta
    beta_pos := hbeta
    delta := delta
    delta_pos := hdelta
    delta_lt_beta := hdeltabeta
    delta_lt_one := hdeltaone
    drift := data.regularizedDrift driftRegularizer
    regularizer := regularizer
    forcing := forcing
    drift_smooth := data.regularizedDrift_smooth driftRegularizer hdriftRegularizer
      (fun point => (hdriftRegularizerValues point).1)
    regularizer_smooth := hregularizer
    forcing_smooth := hforcing
    drift_dominates := data.regularizedDrift_dominates driftRegularizer
    regularizer_pos := fun point => (hregularizerValues point).1
    forcing_pos := fun point => (hforcingValues point).1
    drift_decay := endChart.regularizedDrift_decay data hdecay driftRegularizer (1 + beta)
      htensorSlower hdriftRegularizerDecay
    regularizer_decay := hregularizerDecay
    forcing_decay := hforcingDecay
  }⟩

end AsymptoticEnd

namespace ScalarEquationCoefficients

variable {endChart : AsymptoticEnd M} {data : SmoothInitialData M}

theorem source_integrable (coefficients : ScalarEquationCoefficients endChart data)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hdecay : endChart.HasRequiredDecay data)
    (hfunction : DerivativeDecay 1 1 (function ∘ endChart.chart.symm)) :
    ∃ radius ≥ (1 : ℝ), endChart.radius ≤ radius ∧
      IntegrableOn (data.regularizedLaplacianSource function coefficients.drift coefficients.regularizer
        coefficients.forcing ∘ endChart.chart.symm)
        {point : SpatialPoint | radius < ‖point‖} (volume : Measure SpatialPoint) :=
  endChart.exists_radius_regularizedSource_integrable data function coefficients.drift
    coefficients.regularizer coefficients.forcing hsmooth coefficients.drift_smooth.continuous
    coefficients.regularizer_smooth.continuous coefficients.forcing_smooth.continuous hdecay hfunction
    coefficients.beta coefficients.delta coefficients.beta_pos coefficients.delta_pos
    coefficients.drift_decay coefficients.regularizer_decay coefficients.forcing_decay

theorem strictDominantEnergy (coefficients : ScalarEquationCoefficients endChart data)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hnonnegative : ∀ point, 0 ≤ function point)
    (hequation : ∀ point, data.laplacian function point + data.regularizedLaplacianSource function
      coefficients.drift coefficients.regularizer coefficients.forcing point = 0)
    (hdominant : data.SatisfiesDominantEnergyCondition) (parameter : ℝ) (hparameter : 0 < parameter)
    (point : M) :
    Real.sqrt ((data.conformalPerturbation function hsmooth hnonnegative parameter hparameter.le).intrinsicMomentumNormSq point) <
      (data.conformalPerturbation function hsmooth hnonnegative parameter hparameter.le).intrinsicEnergyDensity point :=
  data.conformalPerturbation_strictDominantEnergy_of_regularized_equation function coefficients.drift
    coefficients.regularizer coefficients.forcing hsmooth hnonnegative coefficients.drift_dominates
    coefficients.forcing_pos hequation hdominant parameter hparameter point

theorem chargeFamily (coefficients : ScalarEquationCoefficients endChart data)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hnonnegative : ∀ point, 0 ≤ function point) (hdecay : endChart.HasRequiredDecay data)
    (hfunction : DerivativeDecay 2 1 (function ∘ endChart.chart.symm))
    (hequation : ∀ point, data.laplacian function point + data.regularizedLaplacianSource function
      coefficients.drift coefficients.regularizer coefficients.forcing point = 0)
    (original : ADMCharges (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data)) :
    ∃ radialFlux : ℝ,
      Tendsto (fun radius => coordinateSphereIntegral radius
        (radialDerivative (function ∘ endChart.chart.symm))) atTop (𝓝 radialFlux) ∧
      ∀ (parameter : ℝ) (hparameter : 0 ≤ parameter),
        ∃ transformed : ADMCharges
            (endChart.metricInCoordinates
              (data.conformalPerturbation function hsmooth hnonnegative parameter hparameter))
            (endChart.tensorInCoordinates
              (data.conformalPerturbation function hsmooth hnonnegative parameter hparameter)),
          transformed.energy = original.energy - parameter * radialFlux / (2 * Real.pi) ∧
            transformed.momentum = original.momentum :=
  endChart.exists_conformalCharges_of_regularized_equation data function coefficients.drift
    coefficients.regularizer coefficients.forcing hsmooth hnonnegative coefficients.drift_smooth.continuous
    coefficients.regularizer_smooth.continuous coefficients.forcing_smooth.continuous hdecay hfunction
    coefficients.beta coefficients.delta coefficients.beta_pos coefficients.delta_pos
    coefficients.drift_decay coefficients.regularizer_decay coefficients.forcing_decay
    (fun point _ => hequation point) original

end ScalarEquationCoefficients

end

end JSPPenrose
