module

public import JSPPenrose.LocalScalarComparison
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-!
The regularized norm is Lipschitz in its vector and regularizer, with
constant one even when the regularizer vanishes. Consequently the
nonlinear scalar source is uniformly Lipschitz in the gradient on each
fixed compact set. The error from scaling the regularizer and forcing
to zero is uniform over all scalar functions.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal

namespace RegularizedNorm

variable {V : Type*} [NormedAddCommGroup V]

theorem value_abs_sub_le_value (first second : V) (firstRegularizer secondRegularizer : ℝ) :
    |value firstRegularizer first - value secondRegularizer second| ≤
      value (firstRegularizer - secondRegularizer) (first - second) := by
  simpa only [value, WithLp.prod_norm_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd,
    WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs] using
    (abs_norm_sub_norm_le (WithLp.toLp 2 (first, firstRegularizer))
      (WithLp.toLp 2 (second, secondRegularizer)))

theorem value_le_norm_add_abs (regularizer : ℝ) (vector : V) :
    value regularizer vector ≤ ‖vector‖ + |regularizer| := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (norm_nonneg _) (abs_nonneg _), ?_⟩
  have hregularizer : |regularizer| ^ 2 = regularizer ^ 2 := sq_abs regularizer
  nlinarith [mul_nonneg (norm_nonneg vector) (abs_nonneg regularizer)]

theorem value_abs_sub_le_norm_add_abs (first second : V)
    (firstRegularizer secondRegularizer : ℝ) :
    |value firstRegularizer first - value secondRegularizer second| ≤
      ‖first - second‖ + |firstRegularizer - secondRegularizer| :=
  (value_abs_sub_le_value first second firstRegularizer secondRegularizer).trans
    (value_le_norm_add_abs _ _)

theorem value_abs_sub_le_norm (regularizer : ℝ) (first second : V) :
    |value regularizer first - value regularizer second| ≤ ‖first - second‖ := by
  simpa only [sub_self, abs_zero, add_zero] using
    value_abs_sub_le_norm_add_abs first second regularizer regularizer

end RegularizedNorm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace SmoothInitialData

theorem regularizedGradientNorm_abs_sub_le (data : SmoothInitialData M)
    (first second firstRegularizer secondRegularizer : M → ℝ) (point : M) :
    |data.regularizedGradientNorm first firstRegularizer point -
        data.regularizedGradientNorm second secondRegularizer point| ≤
      data.tangentNorm point (data.gradient first point - data.gradient second point) +
        |firstRegularizer point - secondRegularizer point| := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  simpa only [regularizedGradientNorm, RegularizedNorm.value, data.tangentNorm_eq_bundle_norm] using
    RegularizedNorm.value_abs_sub_le_norm_add_abs (data.gradient first point)
      (data.gradient second point) (firstRegularizer point) (secondRegularizer point)

theorem regularizedLaplacianSource_abs_sub_le (data : SmoothInitialData M)
    (first second drift firstRegularizer secondRegularizer firstForcing secondForcing : M → ℝ)
    (point : M) :
    |data.regularizedLaplacianSource first drift firstRegularizer firstForcing point -
        data.regularizedLaplacianSource second drift secondRegularizer secondForcing point| ≤
      |drift point| *
        (data.tangentNorm point (data.gradient first point - data.gradient second point) +
          |firstRegularizer point - secondRegularizer point|) +
        |firstForcing point - secondForcing point| := by
  have hnorm := data.regularizedGradientNorm_abs_sub_le first second firstRegularizer
    secondRegularizer point
  unfold regularizedLaplacianSource
  rw [show drift point * data.regularizedGradientNorm first firstRegularizer point + firstForcing point -
      (drift point * data.regularizedGradientNorm second secondRegularizer point + secondForcing point) =
      drift point * (data.regularizedGradientNorm first firstRegularizer point -
        data.regularizedGradientNorm second secondRegularizer point) +
        (firstForcing point - secondForcing point) by ring]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)) le_rfl)

theorem regularizedLaplacianSource_abs_sub_le_gradient_sub_at (data : SmoothInitialData M)
    (first second drift regularizer forcing : M → ℝ) (point : M)
    (hfirst : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) first point)
    (hsecond : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) second point) :
    |data.regularizedLaplacianSource first drift regularizer forcing point -
        data.regularizedLaplacianSource second drift regularizer forcing point| ≤
      |drift point| * data.tangentNorm point
        (data.gradient (fun other => first other - second other) point) := by
  rw [data.gradient_sub_at first second point hfirst hsecond]
  simpa only [sub_self, abs_zero, add_zero] using
    data.regularizedLaplacianSource_abs_sub_le first second drift regularizer regularizer forcing forcing point

theorem regularizedLaplacianSource_eLpNorm_sub_le [MeasurableSpace M]
    (data : SmoothInitialData M) (first second drift regularizer forcing : M → ℝ)
    (exponent : ℝ≥0∞) (measure : Measure M) (constant : ℝ)
    (hmeasurable : AEStronglyMeasurable (fun point =>
      data.regularizedLaplacianSource first drift regularizer forcing point -
        data.regularizedLaplacianSource second drift regularizer forcing point) measure)
    (hdrift : ∀ᵐ point ∂measure, |drift point| ≤ constant) :
    eLpNorm (fun point =>
      data.regularizedLaplacianSource first drift regularizer forcing point -
        data.regularizedLaplacianSource second drift regularizer forcing point) exponent measure ≤
      ENNReal.ofReal constant * eLpNorm
        (fun point => data.tangentNorm point (data.gradient first point - data.gradient second point))
        exponent measure := by
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeasurable _ exponent
  filter_upwards [hdrift] with point hpoint
  have hsource := data.regularizedLaplacianSource_abs_sub_le first second drift
    regularizer regularizer forcing forcing point
  simp only [sub_self, abs_zero, add_zero] at hsource
  simpa only [Real.norm_eq_abs, abs_of_nonneg (data.tangentNorm_nonneg _ _)] using
    hsource.trans (mul_le_mul_of_nonneg_right hpoint (data.tangentNorm_nonneg _ _))

theorem scaled_regularizedLaplacianSource_error (data : SmoothInitialData M)
    (function drift regularizer forcing : M → ℝ) (scale : ℝ) (point : M) :
    |data.regularizedLaplacianSource function drift (fun other => scale * regularizer other)
        (fun other => scale * forcing other) point -
      drift point * data.tangentNorm point (data.gradient function point)| ≤
      |scale| * (|drift point| * |regularizer point| + |forcing point|) := by
  have hzero : data.regularizedGradientNorm function (fun _ => 0) point =
      data.tangentNorm point (data.gradient function point) := by
    simp only [regularizedGradientNorm, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (data.tangentNorm_nonneg _ _)]
  have hsource := data.regularizedLaplacianSource_abs_sub_le function function drift
    (fun other => scale * regularizer other) (fun _ => 0)
    (fun other => scale * forcing other) (fun _ => 0) point
  simp only [regularizedLaplacianSource, hzero, sub_self, data.tangentNorm_zero,
    zero_add, add_zero, sub_zero, abs_mul] at hsource
  unfold regularizedLaplacianSource
  convert hsource using 1
  ring

end SmoothInitialData

namespace ScalarEquationCoefficients

variable {endChart : AsymptoticEnd M} {data : SmoothInitialData M}

theorem exists_uniform_source_lipschitz_on_compact
    (coefficients : ScalarEquationCoefficients endChart data)
    (region : Set M) (hregion : IsCompact region) :
    ∃ constant ≥ (0 : ℝ), ∀ first second regularizer forcing : M → ℝ,
      ∀ point ∈ region,
        |data.regularizedLaplacianSource first coefficients.drift regularizer forcing point -
            data.regularizedLaplacianSource second coefficients.drift regularizer forcing point| ≤
          constant * data.tangentNorm point (data.gradient first point - data.gradient second point) := by
  obtain ⟨constant, hconstant⟩ := hregion.exists_bound_of_continuousOn
    coefficients.drift_smooth.continuous.continuousOn
  refine ⟨max 0 constant, le_max_left _ _, ?_⟩
  intro first second regularizer forcing point hpoint
  have hnormBound : |coefficients.drift point| ≤ constant := by
    simpa only [Real.norm_eq_abs] using hconstant point hpoint
  have hdrift : |coefficients.drift point| ≤ max 0 constant :=
    hnormBound.trans (le_max_right _ _)
  have hsource := data.regularizedLaplacianSource_abs_sub_le first second coefficients.drift
    regularizer regularizer forcing forcing point
  simp only [sub_self, abs_zero, add_zero] at hsource
  exact hsource.trans (mul_le_mul_of_nonneg_right hdrift (data.tangentNorm_nonneg _ _))

theorem exists_uniform_scaled_source_error_on_compact
    (coefficients : ScalarEquationCoefficients endChart data)
    (region : Set M) (hregion : IsCompact region) :
    ∃ constant ≥ (0 : ℝ), ∀ function : M → ℝ, ∀ scale : ℝ, ∀ point ∈ region,
      |data.regularizedLaplacianSource function coefficients.drift
          (fun other => scale * coefficients.regularizer other)
          (fun other => scale * coefficients.forcing other) point -
        coefficients.drift point * data.tangentNorm point (data.gradient function point)| ≤
        |scale| * constant := by
  let weight := fun point =>
    |coefficients.drift point| * |coefficients.regularizer point| + |coefficients.forcing point|
  have hweight : Continuous weight :=
    (coefficients.drift_smooth.continuous.abs.mul
      coefficients.regularizer_smooth.continuous.abs).add coefficients.forcing_smooth.continuous.abs
  obtain ⟨constant, hconstant⟩ := hregion.exists_bound_of_continuousOn hweight.continuousOn
  refine ⟨max 0 constant, le_max_left _ _, ?_⟩
  intro function scale point hpoint
  have hnormBound : |weight point| ≤ constant := by
    simpa only [Real.norm_eq_abs] using hconstant point hpoint
  have hpointBound : weight point ≤ max 0 constant :=
    (le_abs_self _).trans (hnormBound.trans (le_max_right _ _))
  exact (data.scaled_regularizedLaplacianSource_error function coefficients.drift
    coefficients.regularizer coefficients.forcing scale point).trans
      (mul_le_mul_of_nonneg_left hpointBound (abs_nonneg scale))

end ScalarEquationCoefficients

end

end JSPPenrose
