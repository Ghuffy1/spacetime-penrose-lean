module

public import JSPPenrose.IntrinsicScalarSource
public import JSPPenrose.IntrinsicPoincare
public import JSPPenrose.IntrinsicH1Compactness
public import JSPPenrose.CompletionBilinear
public import JSPPenrose.FiniteTensorContinuity

/-!
Continuous intrinsic coefficients define the original weighted gradient form
on the mixed energy completion. Compact coercivity gives the same unique
variational solve at finite coefficient regularity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance continuousWeightedFormMeasurableSpace : MeasurableSpace M := borel M
local instance continuousWeightedFormBorelSpace : BorelSpace M := ⟨rfl⟩

structure ContinuousIntrinsicWeightedCoefficient (data : SmoothInitialData M) (domain : Set M) where
  tensor : IntrinsicTensorField M
  weight : M → ℝ
  tensor_continuous : ∀ point ∈ domain, ContMDiffAt (𝓡∂ 3)
    ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) 0
    (fun other => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
      other (tensor other)) point
  weight_continuous_at : ∀ point ∈ domain, ContinuousAt weight point
  upper : ℝ
  upper_nonneg : 0 ≤ upper
  upper_bound : ∀ point ∈ domain, ∀ first second : SpatialTangent point,
    |4 * weight point * tensor point first second| ≤
      upper * data.tangentNorm point first * data.tangentNorm point second
  lower : ℝ
  lower_pos : 0 < lower
  lower_bound : ∀ point ∈ domain, ∀ vector : SpatialTangent point,
    lower * data.tangentNorm point vector ^ 2 ≤
      4 * weight point * tensor point vector vector

namespace ContinuousIntrinsicWeightedCoefficient

variable {data : SmoothInitialData M} {domain : Set M}

def density (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (first second : M → ℝ) (point : M) : ℝ :=
  4 * coefficient.weight point *
    coefficient.tensor point (data.gradient first point) (data.gradient second point)

theorem density_continuousAt (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    {first second : M → ℝ} {point : M} (hpoint : point ∈ domain)
    (hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second) :
    ContinuousAt (coefficient.density first second) point := by
  have hpair := (SmoothInitialData.tensorEvaluation_contMDiffAt_zero
    (coefficient.tensor_continuous point hpoint)
    ((data.gradient_smooth (hfirst.contMDiffAt (x := point))).of_le (by simp))
    ((data.gradient_smooth (hsecond.contMDiffAt (x := point))).of_le (by simp))).continuousAt
  exact (continuousAt_const.mul (coefficient.weight_continuous_at point hpoint)).mul hpair

variable (hcompact : IsCompact (closure domain))

private theorem gradient_zero_outside (function : EnergyGenerator data domain hcompact)
    {point : M} (hpoint : point ∉ domain) :
    data.gradient (EnergyGenerator.toSmooth data hcompact function) point = 0 := by
  have hgerm := generator_zero_near_artificial_boundary
    (EnergyGenerator.toSmooth data hcompact function) hpoint
  rw [data.gradient_eq_of_eventuallyEq hgerm]
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  unfold SmoothInitialData.gradient
  simp only [mvfderiv_zero, map_zero]

theorem density_continuous (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (first second : EnergyGenerator data domain hcompact) :
    Continuous (coefficient.density (EnergyGenerator.toSmooth data hcompact first)
      (EnergyGenerator.toSmooth data hcompact second)) := by
  apply continuous_iff_continuousAt.mpr
  intro point
  by_cases hpoint : point ∈ domain
  · exact coefficient.density_continuousAt hpoint
      (EnergyGenerator.toSmooth data hcompact first).property.1
      (EnergyGenerator.toSmooth data hcompact second).property.1
  · have hgerm := generator_zero_near_artificial_boundary
      (EnergyGenerator.toSmooth data hcompact first) hpoint
    have hdensity : coefficient.density (EnergyGenerator.toSmooth data hcompact first)
        (EnergyGenerator.toSmooth data hcompact second) =ᶠ[𝓝 point] 0 := by
      filter_upwards [hgerm.eventuallyEq_nhds] with other hother
      have hzero : data.gradient (EnergyGenerator.toSmooth data hcompact first) other = 0 := by
        rw [data.gradient_eq_of_eventuallyEq hother]
        letI : RiemannianBundle (SpatialTangent : M → Type _) :=
          ⟨data.metric.toRiemannianMetric⟩
        unfold SmoothInitialData.gradient
        simp only [mvfderiv_zero, map_zero]
      simp only [density, hzero, map_zero, ContinuousLinearMap.zero_apply, mul_zero, Pi.zero_apply]
    exact hdensity.continuousAt

theorem density_bound (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (first second : EnergyGenerator data domain hcompact) (point : M) :
    |coefficient.density (EnergyGenerator.toSmooth data hcompact first)
        (EnergyGenerator.toSmooth data hcompact second) point| ≤
      coefficient.upper * EnergyGenerator.gradientSize data hcompact first point *
        EnergyGenerator.gradientSize data hcompact second point := by
  by_cases hpoint : point ∈ domain
  · exact coefficient.upper_bound point hpoint _ _
  · have hzero := gradient_zero_outside hcompact first hpoint
    rw [density, hzero, map_zero, ContinuousLinearMap.zero_apply, mul_zero, abs_zero]
    exact mul_nonneg
      (mul_nonneg coefficient.upper_nonneg (data.tangentNorm_nonneg _ _))
      (data.tangentNorm_nonneg _ _)

theorem density_integrable (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (first second : EnergyGenerator data domain hcompact) :
    Integrable (coefficient.density (EnergyGenerator.toSmooth data hcompact first)
      (EnergyGenerator.toSmooth data hcompact second)) data.volume := by
  have hproduct := (EnergyGenerator.gradientSize_memLp data hcompact first).integrable_mul
    (EnergyGenerator.gradientSize_memLp data hcompact second)
  apply (hproduct.const_mul coefficient.upper).mono'
    (coefficient.density_continuous hcompact first second).aestronglyMeasurable
  exact Eventually.of_forall fun point => by
    simpa only [Real.norm_eq_abs, Pi.mul_apply, mul_assoc] using
      coefficient.density_bound hcompact first second point

def pairing (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (first second : EnergyGenerator data domain hcompact) : ℝ :=
  ∫ point, coefficient.density (EnergyGenerator.toSmooth data hcompact first)
    (EnergyGenerator.toSmooth data hcompact second) point ∂data.volume

theorem pairing_bound (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (first second : EnergyGenerator data domain hcompact) :
    |coefficient.pairing hcompact first second| ≤ coefficient.upper * ‖first‖ * ‖second‖ := by
  have hproduct := (EnergyGenerator.gradientSize_memLp data hcompact first).integrable_mul
    (EnergyGenerator.gradientSize_memLp data hcompact second)
  have hproductIntegral :
      (∫ point, EnergyGenerator.gradientSize data hcompact first point *
        EnergyGenerator.gradientSize data hcompact second point ∂data.volume) =
      inner ℝ (EnergyGenerator.gradientSizeLp data hcompact first)
        (EnergyGenerator.gradientSizeLp data hcompact second) := by
    simpa only [EnergyGenerator.gradientSizeLp, Real.inner_apply] using
      (EllipticPdes.H1Graph.inner_toLp_toLp
        (EnergyGenerator.gradientSize_memLp data hcompact first)
        (EnergyGenerator.gradientSize_memLp data hcompact second)).symm
  calc
    |coefficient.pairing hcompact first second| ≤
        ∫ point, |coefficient.density (EnergyGenerator.toSmooth data hcompact first)
          (EnergyGenerator.toSmooth data hcompact second) point| ∂data.volume :=
      abs_integral_le_integral_abs
    _ ≤ ∫ point, coefficient.upper * EnergyGenerator.gradientSize data hcompact first point *
        EnergyGenerator.gradientSize data hcompact second point ∂data.volume := by
      apply integral_mono
        (by simpa only [Real.norm_eq_abs] using (coefficient.density_integrable hcompact first second).norm)
        (by simpa only [Pi.mul_apply, mul_assoc] using hproduct.const_mul coefficient.upper)
      exact coefficient.density_bound hcompact first second
    _ = coefficient.upper *
        inner ℝ (EnergyGenerator.gradientSizeLp data hcompact first)
          (EnergyGenerator.gradientSizeLp data hcompact second) := by
      rw [← hproductIntegral, ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun point => by ring
    _ ≤ coefficient.upper *
        (‖EnergyGenerator.gradientSizeLp data hcompact first‖ *
          ‖EnergyGenerator.gradientSizeLp data hcompact second‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) coefficient.upper_nonneg
    _ ≤ coefficient.upper * (‖first‖ * ‖second‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (EnergyGenerator.gradientSizeLp_norm_le data hcompact first)
          (EnergyGenerator.gradientSizeLp_norm_le data hcompact second) (norm_nonneg _) (norm_nonneg _))
        coefficient.upper_nonneg
    _ = _ := (mul_assoc _ _ _).symm

private theorem gradient_add (first second : EnergyGenerator data domain hcompact) (point : M) :
    data.gradient (EnergyGenerator.toSmooth data hcompact (first + second)) point =
      data.gradient (EnergyGenerator.toSmooth data hcompact first) point +
        data.gradient (EnergyGenerator.toSmooth data hcompact second) point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  change data.gradient ((EnergyGenerator.toSmooth data hcompact first : M → ℝ) +
    (EnergyGenerator.toSmooth data hcompact second : M → ℝ)) point = _
  unfold SmoothInitialData.gradient
  rw [mvfderiv_add ((EnergyGenerator.toSmooth data hcompact first).property.1.mdifferentiableAt (by simp))
    ((EnergyGenerator.toSmooth data hcompact second).property.1.mdifferentiableAt (by simp)), map_add]

private theorem gradient_smul (scalar : ℝ) (function : EnergyGenerator data domain hcompact) (point : M) :
    data.gradient (EnergyGenerator.toSmooth data hcompact (scalar • function)) point =
      scalar • data.gradient (EnergyGenerator.toSmooth data hcompact function) point := by
  change data.gradient (fun point => scalar *
    (EnergyGenerator.toSmooth data hcompact function : M → ℝ) point) point = _
  simpa only [zero_add] using data.gradient_affine
    ((EnergyGenerator.toSmooth data hcompact function).property.1.mdifferentiableAt (by simp)) 0 scalar

theorem pairing_add_left (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (first second third : EnergyGenerator data domain hcompact) :
    coefficient.pairing hcompact (first + second) third =
      coefficient.pairing hcompact first third + coefficient.pairing hcompact second third := by
  have hdensity : coefficient.density (EnergyGenerator.toSmooth data hcompact (first + second))
      (EnergyGenerator.toSmooth data hcompact third) = fun point =>
    coefficient.density (EnergyGenerator.toSmooth data hcompact first) (EnergyGenerator.toSmooth data hcompact third) point +
      coefficient.density (EnergyGenerator.toSmooth data hcompact second) (EnergyGenerator.toSmooth data hcompact third) point := by
    funext point
    simp only [density, gradient_add hcompact, map_add, ContinuousLinearMap.add_apply, mul_add]
  simpa only [pairing, hdensity] using
    integral_add (coefficient.density_integrable hcompact first third)
      (coefficient.density_integrable hcompact second third)

theorem pairing_add_right (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (first second third : EnergyGenerator data domain hcompact) :
    coefficient.pairing hcompact first (second + third) =
      coefficient.pairing hcompact first second + coefficient.pairing hcompact first third := by
  have hdensity : coefficient.density (EnergyGenerator.toSmooth data hcompact first)
      (EnergyGenerator.toSmooth data hcompact (second + third)) = fun point =>
    coefficient.density (EnergyGenerator.toSmooth data hcompact first) (EnergyGenerator.toSmooth data hcompact second) point +
      coefficient.density (EnergyGenerator.toSmooth data hcompact first) (EnergyGenerator.toSmooth data hcompact third) point := by
    funext point
    simp only [density, gradient_add hcompact, map_add, mul_add]
  simpa only [pairing, hdensity] using
    integral_add (coefficient.density_integrable hcompact first second)
      (coefficient.density_integrable hcompact first third)

theorem pairing_smul_left (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (scalar : ℝ) (first second : EnergyGenerator data domain hcompact) :
    coefficient.pairing hcompact (scalar • first) second = scalar * coefficient.pairing hcompact first second := by
  have hdensity : coefficient.density (EnergyGenerator.toSmooth data hcompact (scalar • first))
      (EnergyGenerator.toSmooth data hcompact second) = fun point =>
    scalar * coefficient.density (EnergyGenerator.toSmooth data hcompact first)
      (EnergyGenerator.toSmooth data hcompact second) point := by
    funext point
    simp only [density, gradient_smul hcompact, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  simpa only [pairing, hdensity] using integral_const_mul scalar
    (coefficient.density (EnergyGenerator.toSmooth data hcompact first)
      (EnergyGenerator.toSmooth data hcompact second))

theorem pairing_smul_right (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (scalar : ℝ) (first second : EnergyGenerator data domain hcompact) :
    coefficient.pairing hcompact first (scalar • second) = scalar * coefficient.pairing hcompact first second := by
  have hdensity : coefficient.density (EnergyGenerator.toSmooth data hcompact first)
      (EnergyGenerator.toSmooth data hcompact (scalar • second)) = fun point =>
    scalar * coefficient.density (EnergyGenerator.toSmooth data hcompact first)
      (EnergyGenerator.toSmooth data hcompact second) point := by
    funext point
    simp only [density, gradient_smul hcompact, map_smul, smul_eq_mul]
    ring
  simpa only [pairing, hdensity] using integral_const_mul scalar
    (coefficient.density (EnergyGenerator.toSmooth data hcompact first)
      (EnergyGenerator.toSmooth data hcompact second))

def generatorForm (coefficient : ContinuousIntrinsicWeightedCoefficient data domain) :
    EnergyGenerator data domain hcompact →L[ℝ] EnergyGenerator data domain hcompact →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (coefficient.pairing hcompact)
    (coefficient.pairing_add_left hcompact)
    (fun scalar first second => by simpa only [smul_eq_mul] using coefficient.pairing_smul_left hcompact scalar first second)
    (coefficient.pairing_add_right hcompact)
    (fun scalar first second => by simpa only [smul_eq_mul] using coefficient.pairing_smul_right hcompact scalar first second)).mkContinuous₂
      coefficient.upper (fun first second => by
        simpa only [LinearMap.mk₂_apply, Real.norm_eq_abs] using coefficient.pairing_bound hcompact first second)

def form (coefficient : ContinuousIntrinsicWeightedCoefficient data domain) :
    IntrinsicH1 data domain hcompact →L[ℝ] IntrinsicH1 data domain hcompact →L[ℝ] ℝ :=
  completionBilinear (coefficient.generatorForm hcompact)

theorem form_coe (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (first second : EnergyGenerator data domain hcompact) :
    coefficient.form hcompact (first : IntrinsicH1 data domain hcompact) second =
      coefficient.pairing hcompact first second := by
  exact completionBilinear_coe (coefficient.generatorForm hcompact) first second

theorem form_bound (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (first second : IntrinsicH1 data domain hcompact) :
    |coefficient.form hcompact first second| ≤ coefficient.upper * ‖first‖ * ‖second‖ := by
  exact completionBilinear_bound (coefficient.generatorForm hcompact) coefficient.upper
    (coefficient.pairing_bound hcompact) first second

theorem form_lower (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (function : IntrinsicH1 data domain hcompact) :
    coefficient.lower * IntrinsicH1.dirichletForm data hcompact function function ≤
      coefficient.form hcompact function function := by
  refine UniformSpace.Completion.induction_on function ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro generator
    rw [form_coe, IntrinsicH1.dirichletForm_coe, pairing, ← integral_const_mul]
    apply integral_mono
      ((scalarGradientPairingDensity_integrable data
        (EnergyGenerator.toSmooth data hcompact generator)
        (EnergyGenerator.toSmooth data hcompact generator)
        (EnergyGenerator.toSmooth data hcompact generator).property.1
        (EnergyGenerator.toSmooth data hcompact generator).property.1
        (generator_compact_support hcompact (EnergyGenerator.toSmooth data hcompact generator))).const_mul coefficient.lower)
      (coefficient.density_integrable hcompact generator generator)
    intro point
    by_cases hpoint : point ∈ domain
    · simpa only [density, scalarGradientPairingDensity, data.tangentNorm_sq] using
        coefficient.lower_bound point hpoint
          (data.gradient (EnergyGenerator.toSmooth data hcompact generator) point)
    · have hzero := gradient_zero_outside hcompact generator hpoint
      simp only [density, scalarGradientPairingDensity, hzero, map_zero,
        ContinuousLinearMap.zero_apply, mul_zero, le_refl]

theorem form_coercive_bound (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (poincare : ℝ) (hpoincare : 0 ≤ poincare)
    (hvalue : ∀ function : IntrinsicH1 data domain hcompact,
      ‖IntrinsicH1.valueMap data hcompact function‖ ^ 2 ≤
        poincare * IntrinsicH1.dirichletForm data hcompact function function)
    (function : IntrinsicH1 data domain hcompact) :
    coefficient.lower / (poincare + 1) * ‖function‖ * ‖function‖ ≤
      coefficient.form hcompact function function := by
  have hnorm : ‖function‖ ^ 2 ≤ (poincare + 1) *
      IntrinsicH1.dirichletForm data hcompact function function := by
    have hp := hvalue function
    rw [IntrinsicH1.dirichletForm_self] at hp ⊢
    nlinarith
  have hdenominator : 0 < poincare + 1 := by linarith
  calc
    coefficient.lower / (poincare + 1) * ‖function‖ * ‖function‖ =
        coefficient.lower * (‖function‖ ^ 2 / (poincare + 1)) := by ring
    _ ≤ coefficient.lower * IntrinsicH1.dirichletForm data hcompact function function :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hdenominator).mpr (by simpa only [mul_comm] using hnorm))
        coefficient.lower_pos.le
    _ ≤ _ := coefficient.form_lower hcompact function

theorem form_isCoercive (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (poincare : ℝ) (hpoincare : 0 ≤ poincare)
    (hvalue : ∀ function : IntrinsicH1 data domain hcompact,
      ‖IntrinsicH1.valueMap data hcompact function‖ ^ 2 ≤
        poincare * IntrinsicH1.dirichletForm data hcompact function function) :
    IsCoercive (coefficient.form hcompact) :=
  ⟨coefficient.lower / (poincare + 1), div_pos coefficient.lower_pos (by linarith),
    coefficient.form_coercive_bound hcompact poincare hpoincare hvalue⟩

theorem existsUnique_solution (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (poincare : ℝ) (hpoincare : 0 ≤ poincare)
    (hvalue : ∀ function : IntrinsicH1 data domain hcompact,
      ‖IntrinsicH1.valueMap data hcompact function‖ ^ 2 ≤
        poincare * IntrinsicH1.dirichletForm data hcompact function function)
    (source : IntrinsicH1 data domain hcompact →L[ℝ] ℝ) :
    (∃! solution : IntrinsicH1 data domain hcompact,
      ∀ test, coefficient.form hcompact solution test = source test) ∧
      ∀ solution : IntrinsicH1 data domain hcompact,
        (∀ test, coefficient.form hcompact solution test = source test) →
        ‖solution‖ ≤ (poincare + 1) / coefficient.lower * ‖source‖ := by
  refine ⟨(coefficient.form_isCoercive hcompact poincare hpoincare hvalue).existsUnique_apply_eq source, ?_⟩
  intro solution hequation
  simpa only [inv_div] using EllipticPdes.norm_weak_solution_le
    (div_pos coefficient.lower_pos (by linarith : 0 < poincare + 1))
    (coefficient.form_coercive_bound hcompact poincare hpoincare hvalue) hequation

theorem existsUnique_on_actual_truncation [ConnectedSpace M]
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (radius : ℝ) (hradius : endChart.radius ≤ radius)
    (hcompact : IsCompact (closure (interior (endChart.outerTail radius)ᶜ)))
    (coefficient : ContinuousIntrinsicWeightedCoefficient data (interior (endChart.outerTail radius)ᶜ))
    (source : IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact →L[ℝ] ℝ) :
    ∃ poincare : ℝ, 0 < poincare ∧
      (∃! solution : IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact,
        ∀ test, coefficient.form hcompact solution test = source test) ∧
      ∀ solution : IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact,
        (∀ test, coefficient.form hcompact solution test = source test) →
        ‖solution‖ ≤ (poincare + 1) / coefficient.lower * ‖source‖ := by
  obtain ⟨poincare, hpoincare, hvalue⟩ :=
    IntrinsicH1.exists_poincare_of_compact_value_on_actual_truncation data endChart hdecay hcore
      radius hradius hcompact (IntrinsicH1.isCompactOperator_valueMap endChart data hcompact)
  exact ⟨poincare, hpoincare, coefficient.existsUnique_solution hcompact poincare hpoincare.le hvalue source⟩

end ContinuousIntrinsicWeightedCoefficient

end

end JSPPenrose.ManifoldMixedGraph
