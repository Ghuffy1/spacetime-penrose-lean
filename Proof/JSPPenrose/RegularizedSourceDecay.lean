module

public import JSPPenrose.ScalarEquationCoefficients

/-!
Pointwise power decay of the full regularized scalar source. The gradient
term decays quadratically, and the coefficient rates give source decay
strictly faster than the inverse cube of the end radius.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace AsymptoticEnd

theorem regularizedGradientNorm_decay (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (function regularizer : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hdecay : endChart.HasRequiredDecay data)
    (hfunction : DerivativeDecay 1 1 (function ∘ endChart.chart.symm))
    (hregularizer : DerivativeDecay 0 2 (regularizer ∘ endChart.chart.symm)) :
    DerivativeDecay 0 2
      (data.regularizedGradientNorm function regularizer ∘ endChart.chart.symm) := by
  obtain ⟨gradientConstant, hgradientConstant, gradientRadius, hgradientRadius, _, hgradient⟩ :=
    endChart.exists_radius_gradientNorm_bound data function hsmooth hdecay hfunction
  obtain ⟨regularizerConstant, hregularizerConstant, regularizerRadius, _, hregularizerBound⟩ := hregularizer
  refine ⟨gradientConstant + regularizerConstant, add_pos hgradientConstant hregularizerConstant,
    max gradientRadius regularizerRadius, hgradientRadius.trans_le (le_max_left _ _), ?_⟩
  intro order horder point hpoint
  have hzero : order = 0 := Nat.eq_zero_of_le_zero horder
  subst order
  simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero, Function.comp_def]
  have hnonnegative : 0 ≤ data.regularizedGradientNorm function regularizer (endChart.chart.symm point) :=
    Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg hnonnegative]
  have hregularizerValue : ‖regularizer (endChart.chart.symm point)‖ ≤
      regularizerConstant * ‖point‖ ^ (-2 : ℝ) := by
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero, Function.comp_def] using
      hregularizerBound 0 (by rfl) point ((le_max_right _ _).trans_lt hpoint)
  calc
    _ ≤ data.tangentNorm (endChart.chart.symm point)
          (data.gradient function (endChart.chart.symm point)) + ‖regularizer (endChart.chart.symm point)‖ :=
      data.regularizedGradientNorm_le function regularizer _
    _ ≤ gradientConstant * ‖point‖ ^ (-2 : ℝ) + regularizerConstant * ‖point‖ ^ (-2 : ℝ) :=
      add_le_add (hgradient point ((le_max_left _ _).trans_lt hpoint)) hregularizerValue
    _ = _ := by ring

end AsymptoticEnd

namespace ScalarEquationCoefficients

variable {endChart : AsymptoticEnd M} {data : SmoothInitialData M}

theorem source_decay (coefficients : ScalarEquationCoefficients endChart data)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hdecay : endChart.HasRequiredDecay data)
    (hfunction : DerivativeDecay 1 1 (function ∘ endChart.chart.symm)) :
    DerivativeDecay 0 (3 + coefficients.delta)
      (data.regularizedLaplacianSource function coefficients.drift coefficients.regularizer
        coefficients.forcing ∘ endChart.chart.symm) := by
  have hdrift := coefficients.drift_decay.mono_rate
    (show 1 + coefficients.delta ≤ 1 + coefficients.beta by linarith [coefficients.delta_lt_beta])
  obtain ⟨driftConstant, hdriftConstant, driftRadius, hdriftRadius, hdriftBound⟩ := hdrift
  obtain ⟨gradientConstant, hgradientConstant, gradientRadius, _, hgradientBound⟩ :=
    endChart.regularizedGradientNorm_decay data function coefficients.regularizer hsmooth hdecay
      hfunction coefficients.regularizer_decay
  obtain ⟨forcingConstant, hforcingConstant, forcingRadius, _, hforcingBound⟩ := coefficients.forcing_decay
  let radius := max driftRadius (max gradientRadius forcingRadius)
  refine ⟨driftConstant * gradientConstant + forcingConstant, by positivity,
    radius, hdriftRadius.trans_le (le_max_left _ _), ?_⟩
  intro order horder point hpoint
  have hzero : order = 0 := Nat.eq_zero_of_le_zero horder
  subst order
  simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero, Function.comp_def]
  have hd : ‖coefficients.drift (endChart.chart.symm point)‖ ≤
      driftConstant * ‖point‖ ^ (-(1 + coefficients.delta)) := by
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero, Function.comp_def] using
      hdriftBound 0 (by rfl) point ((le_max_left _ _).trans_lt hpoint)
  have hg : ‖data.regularizedGradientNorm function coefficients.regularizer (endChart.chart.symm point)‖ ≤
      gradientConstant * ‖point‖ ^ (-2 : ℝ) := by
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero, Function.comp_def] using
      hgradientBound 0 (by rfl) point
        (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hpoint)
  have hf : ‖coefficients.forcing (endChart.chart.symm point)‖ ≤
      forcingConstant * ‖point‖ ^ (-(3 + coefficients.delta)) := by
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero, Function.comp_def] using
      hforcingBound 0 (by rfl) point
        (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hpoint)
  have hp : 0 < ‖point‖ := (hdriftRadius.trans_le (le_max_left _ _)).trans hpoint
  unfold SmoothInitialData.regularizedLaplacianSource
  calc
    _ ≤ ‖coefficients.drift (endChart.chart.symm point) *
          data.regularizedGradientNorm function coefficients.regularizer (endChart.chart.symm point)‖ +
        ‖coefficients.forcing (endChart.chart.symm point)‖ := norm_add_le _ _
    _ ≤ (driftConstant * ‖point‖ ^ (-(1 + coefficients.delta))) *
          (gradientConstant * ‖point‖ ^ (-2 : ℝ)) +
        forcingConstant * ‖point‖ ^ (-(3 + coefficients.delta)) := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul hd hg (norm_nonneg _) (by positivity)) hf
    _ = _ := by
      rw [mul_mul_mul_comm, ← Real.rpow_add hp]
      rw [show -(1 + coefficients.delta) + (-2 : ℝ) = -(3 + coefficients.delta) by ring]
      ring

end ScalarEquationCoefficients

end

end JSPPenrose
