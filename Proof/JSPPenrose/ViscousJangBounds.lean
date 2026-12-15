module

public import JSPPenrose.ViscousJangExistence
public import JSPPenrose.IntrinsicPositivePart
public import Mathlib.MeasureTheory.Function.LpOrder

/-!
Positive-part testing gives an essential-supremum bound for the actual
positive-viscosity weak Jang equation. The bound is independent of the
viscosity. The bounded tensor source is first transported through the
dense generators using the closed order of L2.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance viscousBoundsMeasurableSpace : MeasurableSpace M := borel M
local instance viscousBoundsBorelSpace : BorelSpace M := ⟨rfl⟩

namespace EnergyGenerator

theorem jangFluxPairing_smoothComposition_nonnegative
    (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (hderivative : ∀ value, 0 ≤ deriv scalar value)
    (function : EnergyGenerator data domain hcompact) :
    0 ≤ jangFluxPairing data hcompact function
      (smoothComposition data hcompact scalar hscalar hzero function) := by
  apply integral_nonneg
  intro point
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  change 0 ≤ data.metric.inner point (data.jangFlux (toSmooth data hcompact function) point)
    (data.gradient (toSmooth data hcompact
      (smoothComposition data hcompact scalar hscalar hzero function)) point)
  rw [smoothComposition_gradient]
  change 0 ≤ inner ℝ ((data.jangWeight (toSmooth data hcompact function) point)⁻¹ •
    data.gradient (toSmooth data hcompact function) point)
    (deriv scalar ((toSmooth data hcompact function : M → ℝ) point) •
      data.gradient (toSmooth data hcompact function) point)
  simp only [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq]
  exact mul_nonneg (hderivative _)
    (mul_nonneg (inv_pos.mpr (data.jangWeight_pos _ _)).le (sq_nonneg _))

theorem jangFluxExtendedFunctional_neg
    (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
    (function : EnergyGenerator data domain hcompact) :
    jangFluxExtendedFunctional data hcompact (-function) =
      -jangFluxExtendedFunctional data hcompact function := by
  apply ContinuousLinearMap.ext
  intro test
  refine UniformSpace.Completion.induction_on test ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro generator
    rw [jangFluxExtendedFunctional_coe, _root_.neg_apply,
      jangFluxExtendedFunctional_coe]
    unfold jangFluxPairing
    rw [← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun point => by
      let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      have hgradient : data.gradient (toSmooth data hcompact (-function)) point =
          -data.gradient (toSmooth data hcompact function) point := by
        change data.gradient (fun other => -(toSmooth data hcompact function : M → ℝ) other) point = _
        unfold SmoothInitialData.gradient
        rw [mvfderiv_fun_neg, map_neg]
      have hweight : data.jangWeight (toSmooth data hcompact (-function)) point =
          data.jangWeight (toSmooth data hcompact function) point := by
        simp only [SmoothInitialData.jangWeight, hgradient,
          data.tangentNorm_eq_bundle_norm, norm_neg]
      change inner ℝ ((data.jangWeight (toSmooth data hcompact (-function)) point)⁻¹ •
        data.gradient (toSmooth data hcompact (-function)) point)
        (data.gradient (toSmooth data hcompact generator) point) =
        -inner ℝ ((data.jangWeight (toSmooth data hcompact function) point)⁻¹ •
          data.gradient (toSmooth data hcompact function) point)
          (data.gradient (toSmooth data hcompact generator) point)
      rw [hweight, hgradient, smul_neg, inner_neg_left]

end EnergyGenerator

namespace IntrinsicH1

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))

theorem exists_jangTensorSource_pointwise_bound : ∃ bound ≥ (0 : ℝ),
    ∀ function : IntrinsicH1 data domain hcompact,
      ∀ᵐ point ∂data.volume, |jangTensorSource data hcompact function point| ≤ bound := by
  obtain ⟨tensorBound, hpositive, htensor⟩ :=
    data.exists_compact_tensor_pair_bound (closure domain) hcompact
  let majorant := compactRestrictionLp data (closure domain) hcompact
    (fun _ : M => 4 * tensorBound) continuous_const
  have horder (function : IntrinsicH1 data domain hcompact) :
      |jangTensorSource data hcompact function| ≤ majorant := by
    refine UniformSpace.Completion.induction_on function ?_ ?_
    · apply isClosed_le _ continuous_const
      change Continuous (fun y => jangTensorSource data hcompact y ⊔ -jangTensorSource data hcompact y)
      exact (jangTensorSource_continuous data hcompact).sup (jangTensorSource_continuous data hcompact).neg
    · intro generator
      rw [jangTensorSource_coe]
      apply (Lp.coeFn_le _ _).mp
      filter_upwards [Lp.coeFn_abs (EnergyGenerator.jangTensorSource data hcompact generator),
        EnergyGenerator.jangTensorSource_ae data hcompact generator,
        compactRestrictionLp_ae data (closure domain) hcompact
          (fun _ : M => 4 * tensorBound) continuous_const] with point habs hsource hmajorant
      rw [habs, hsource, hmajorant]
      by_cases hpoint : point ∈ closure domain
      · rw [indicator_of_mem hpoint, indicator_of_mem hpoint]
        let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
        have hdimension : Module.finrank ℝ (SpatialTangent point) = 3 := by
          change Module.finrank ℝ SpatialPoint = 3
          simp [SpatialPoint]
        have h := Jang.graphTrace_abs_le (data.secondFundamentalForm point) tensorBound hpositive.le
          (fun vector => by simpa only [data.tangentNorm_eq_bundle_norm, pow_two, mul_assoc] using (htensor point hpoint vector vector))
          (data.gradient (EnergyGenerator.toSmooth data hcompact generator) point)
        norm_num only [hdimension, Nat.cast_ofNat] at h
        exact h
      · simp only [indicator_of_notMem hpoint, abs_zero,le_refl]
  refine ⟨4 * tensorBound, by positivity, fun function => ?_⟩
  filter_upwards [(Lp.coeFn_le _ _).mpr (horder function),
    Lp.coeFn_abs (jangTensorSource data hcompact function),
    compactRestrictionLp_ae data (closure domain) hcompact
      (fun _ : M => 4 * tensorBound) continuous_const] with point hbound habs hmajorant
  rw [habs, hmajorant] at hbound
  by_cases hpoint : point ∈ closure domain
  · simpa only [indicator_of_mem hpoint] using hbound
  · rw [indicator_of_notMem hpoint] at hbound
    exact hbound.trans (by positivity)

theorem jangFluxFunctional_neg (function : IntrinsicH1 data domain hcompact) :
    jangFluxFunctional data hcompact (-function) = -jangFluxFunctional data hcompact function := by
  refine UniformSpace.Completion.induction_on function ?_ ?_
  · exact isClosed_eq
      ((jangFluxFunctional_lipschitz data hcompact).continuous.comp continuous_neg)
      (jangFluxFunctional_lipschitz data hcompact).continuous.neg
  · intro generator
    rw [← UniformSpace.Completion.coe_neg, jangFluxFunctional_coe,
      jangFluxFunctional_coe]
    exact EnergyGenerator.jangFluxExtendedFunctional_neg data hcompact generator

theorem flux_dirichlet_smoothComposition_nonnegative
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (hderivative : ∀ value, 0 ≤ deriv scalar value ∧ deriv scalar value ≤ 1)
    (function : IntrinsicH1 data domain hcompact) :
    0 ≤ jangFluxFunctional data hcompact function
        (smoothComposition data hcompact scalar hscalar hzero function) ∧
      0 ≤ dirichletForm data hcompact function
        (smoothComposition data hcompact scalar hscalar hzero function) := by
  have habsolute : ∀ value, |deriv scalar value| ≤ 1 := by
    intro value
    rw [abs_of_nonneg (hderivative value).1]
    exact (hderivative value).2
  have hcontinuous := smoothComposition_continuous data hcompact scalar hscalar hzero
    1 (by norm_num) habsolute
  constructor
  · refine UniformSpace.Completion.induction_on function ?_ ?_
    · exact isClosed_le continuous_const
        ((jangFluxFunctional_lipschitz data hcompact).continuous.clm_apply hcontinuous)
    · intro generator
      rw [smoothComposition_coe data hcompact scalar hscalar hzero 1 (by norm_num) habsolute,
        jangFluxFunctional_coe, EnergyGenerator.jangFluxExtendedFunctional_coe]
      exact EnergyGenerator.jangFluxPairing_smoothComposition_nonnegative data hcompact
        scalar hscalar hzero (fun value => (hderivative value).1) generator
  · rw [dirichletForm_smoothComposition_eq_integral data hcompact scalar hscalar hzero
      1 (by norm_num) habsolute]
    exact integral_nonneg (fun point => mul_nonneg (hderivative _).1 (sq_nonneg _))

theorem exists_viscous_positivePart (level : ℝ) (hlevel : 0 ≤ level)
    (function : IntrinsicH1 data domain hcompact) :
    ∃ truncation : IntrinsicH1 data domain hcompact,
      (valueMap data hcompact truncation : M → ℝ) =ᵐ[data.volume]
        (fun point => max (valueMap data hcompact function point - level) 0) ∧
      0 ≤ jangFluxFunctional data hcompact function truncation ∧
      0 ≤ dirichletForm data hcompact function truncation := by
  obtain ⟨truncation, htendsto, hvalue, _hgradient⟩ :=
    exists_positivePart data hcompact level hlevel function
  refine ⟨truncation, hvalue, ?_, ?_⟩
  · apply ge_of_tendsto' (((jangFluxFunctional data hcompact function).continuous.tendsto truncation).comp htendsto)
    intro index
    exact (flux_dirichlet_smoothComposition_nonnegative data hcompact
      (SmoothPositivePartApproximation.approximation level (1 / ((index : ℝ) + 1)))
      (SmoothPositivePartApproximation.approximation_contDiff level (1 / ((index : ℝ) + 1)))
      (SmoothPositivePartApproximation.approximation_zero hlevel (by positivity))
      (SmoothPositivePartApproximation.approximation_deriv_bounds level (1 / ((index : ℝ) + 1))) function).1
  · apply ge_of_tendsto' (((dirichletForm data hcompact function).continuous.tendsto truncation).comp htendsto)
    intro index
    exact (flux_dirichlet_smoothComposition_nonnegative data hcompact
      (SmoothPositivePartApproximation.approximation level (1 / ((index : ℝ) + 1)))
      (SmoothPositivePartApproximation.approximation_contDiff level (1 / ((index : ℝ) + 1)))
      (SmoothPositivePartApproximation.approximation_zero hlevel (by positivity))
      (SmoothPositivePartApproximation.approximation_deriv_bounds level (1 / ((index : ℝ) + 1))) function).2

theorem viscous_weak_value_le (viscosity parameter bound : ℝ)
    (hviscosity : 0 ≤ viscosity) (hparameter : 0 < parameter) (hbound : 0 ≤ bound)
    (function : IntrinsicH1 data domain hcompact) (source : Lp ℝ 2 data.volume)
    (hsource : ∀ᵐ point ∂data.volume, source point ≤ bound)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      jangFluxFunctional data hcompact function test +
        viscosity * dirichletForm data hcompact function test +
        parameter * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
          inner ℝ source (valueMap data hcompact test)) :
    ∀ᵐ point ∂data.volume, valueMap data hcompact function point ≤ bound / parameter := by
  let level := bound / parameter
  have hlevel : 0 ≤ level := div_nonneg hbound hparameter.le
  have hlevelEquation : parameter * level = bound := by
    dsimp only [level]
    field_simp [hparameter.ne']
  obtain ⟨truncation, hvalue, hflux, hdirichlet⟩ :=
    exists_viscous_positivePart data hcompact level hlevel function
  let values := valueMap data hcompact function
  let positive := valueMap data hcompact truncation
  have hcomparison : parameter * ‖positive‖ ^ 2 ≤
      parameter * inner ℝ values positive - inner ℝ source positive := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, L2.inner_def,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((L2.integrable_inner (𝕜 := ℝ) values positive).const_mul parameter)
        (L2.integrable_inner (𝕜 := ℝ) source positive)]
    apply integral_mono_ae
      ((L2.integrable_inner (𝕜 := ℝ) positive positive).const_mul parameter)
      (((L2.integrable_inner (𝕜 := ℝ) values positive).const_mul parameter).sub
        (L2.integrable_inner (𝕜 := ℝ) source positive))
    filter_upwards [hvalue, hsource] with point hpositive hsource
    change positive point = max (values point - level) 0 at hpositive
    simp only [Real.inner_apply,Pi.sub_apply]
    rw [hpositive]
    by_cases habove : level ≤ values point
    · rw [max_eq_left (sub_nonneg.mpr habove)]
      have hproduct := mul_nonneg (sub_nonneg.mpr hsource) (sub_nonneg.mpr habove)
      have hidentity : parameter * (values point - level) * (values point - level) +
          (bound - source point) * (values point - level) =
          parameter * (values point * (values point - level)) -
            source point * (values point - level) := by
        rw [← hlevelEquation]
        ring
      nlinarith [hidentity]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge habove))]
      simp only [mul_zero, sub_zero, le_refl]
  have hnonpositive : parameter * inner ℝ values positive - inner ℝ source positive ≤ 0 := by
    have h := hequation truncation
    change jangFluxFunctional data hcompact function truncation +
      viscosity * dirichletForm data hcompact function truncation +
      parameter * inner ℝ values positive = inner ℝ source positive at h
    linarith [mul_nonneg hviscosity hdirichlet]
  have hnorm : ‖positive‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    by_contra! hp
    exact (mul_pos hparameter (sq_pos_of_pos hp)).not_ge (hcomparison.trans hnonpositive)
  have hzero : positive = 0 := norm_eq_zero.mp hnorm
  have hzeroAE := Lp.eq_zero_iff_ae_eq_zero.mp hzero
  filter_upwards [hvalue, hzeroAE] with point hvalue hzero
  change positive point = 0 at hzero
  change positive point = max (values point - level) 0 at hvalue
  have hnonpositive := le_max_left (values point - level) 0
  rw [← hvalue, hzero] at hnonpositive
  exact sub_nonpos.mp hnonpositive

theorem viscous_weak_abs_value_le (viscosity parameter bound : ℝ)
    (hviscosity : 0 ≤ viscosity) (hparameter : 0 < parameter) (hbound : 0 ≤ bound)
    (function : IntrinsicH1 data domain hcompact) (source : Lp ℝ 2 data.volume)
    (hsource : ∀ᵐ point ∂data.volume, |source point| ≤ bound)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      jangFluxFunctional data hcompact function test +
        viscosity * dirichletForm data hcompact function test +
        parameter * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
          inner ℝ source (valueMap data hcompact test)) :
    ∀ᵐ point ∂data.volume, |valueMap data hcompact function point| ≤ bound / parameter := by
  have hupper := viscous_weak_value_le data hcompact viscosity parameter bound
    hviscosity hparameter hbound function source
    (hsource.mono (fun _ h => (le_abs_self _).trans h)) hequation
  have hnegativeSource : ∀ᵐ point ∂data.volume, (-source) point ≤ bound := by
    filter_upwards [hsource, Lp.coeFn_neg source] with point hsource hnegative
    rw [hnegative, Pi.neg_apply]
    exact (neg_le_abs _).trans hsource
  have hnegativeEquation (test : IntrinsicH1 data domain hcompact) :
      jangFluxFunctional data hcompact (-function) test +
        viscosity * dirichletForm data hcompact (-function) test +
        parameter * inner ℝ (valueMap data hcompact (-function)) (valueMap data hcompact test) =
          inner ℝ (-source) (valueMap data hcompact test) := by
    rw [jangFluxFunctional_neg, _root_.neg_apply, map_neg,
      _root_.neg_apply, map_neg, inner_neg_left, inner_neg_left]
    linarith [hequation test]
  have hlower := viscous_weak_value_le data hcompact viscosity parameter bound
    hviscosity hparameter hbound (-function) (-source) hnegativeSource hnegativeEquation
  rw [map_neg] at hlower
  filter_upwards [hupper, hlower, Lp.coeFn_neg (valueMap data hcompact function)]
    with point hupper hlower hnegative
  rw [hnegative, Pi.neg_apply] at hlower
  exact abs_le.mpr ⟨by linarith, hupper⟩

theorem exists_viscous_jang_weak_solution_uniform_value_bound (endChart : AsymptoticEnd M) :
    ∃ bound ≥ (0 : ℝ), ∀ viscosity parameter : ℝ, 0 < viscosity → 0 < parameter →
      ∃ function : IntrinsicH1 data domain hcompact,
        (∀ test : IntrinsicH1 data domain hcompact,
          jangFluxFunctional data hcompact function test +
            viscosity * dirichletForm data hcompact function test +
            parameter * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
              -inner ℝ (jangTensorSource data hcompact function) (valueMap data hcompact test)) ∧
        ∀ᵐ point ∂data.volume, |valueMap data hcompact function point| ≤ bound / parameter := by
  obtain ⟨bound, hbound, hsource⟩ := exists_jangTensorSource_pointwise_bound data hcompact
  refine ⟨bound, hbound, fun viscosity parameter hviscosity hparameter => ?_⟩
  obtain ⟨function, hequation⟩ := exists_viscous_jang_weak_solution data hcompact endChart
    viscosity parameter hviscosity hparameter
  refine ⟨function, hequation, ?_⟩
  apply viscous_weak_abs_value_le data hcompact viscosity parameter bound
    hviscosity.le hparameter hbound function (-jangTensorSource data hcompact function)
  · filter_upwards [hsource function, Lp.coeFn_neg (jangTensorSource data hcompact function)]
      with point hbound hnegative
    simpa only [hnegative, Pi.neg_apply, abs_neg] using hbound
  · intro test
    rw [inner_neg_left]
    exact hequation test

end IntrinsicH1

end

end JSPPenrose.ManifoldMixedGraph
