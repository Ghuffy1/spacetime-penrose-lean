module

public import JSPPenrose.IntrinsicProfileFlux
public import JSPPenrose.IntrinsicPositivePart

/-! Positive-part testing bounds the actual intrinsic profile solution independently of viscosity. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace NNReal
open CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicProfileBoundsMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicProfileBoundsBorelSpace : BorelSpace M := ⟨rfl⟩

namespace EnergyGenerator

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
  (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ) (hprescribed : Continuous prescribed)

theorem profileFluxPairing_smoothComposition_nonnegative
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (hderivative : ∀ value, 0 ≤ deriv scalar value)
    (function : EnergyGenerator data domain hcompact) :
    0 ≤ profileFluxPairing data hcompact scale hscale prescribed function
      (smoothComposition data hcompact scalar hscalar hzero function) := by
  apply integral_nonneg
  intro point
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  change 0 ≤ data.metric.inner point
    (data.profileFlux scale hscale prescribed (toSmooth data hcompact function) point)
    (data.gradient (toSmooth data hcompact
      (smoothComposition data hcompact scalar hscalar hzero function)) point)
  rw [smoothComposition_gradient, data.profileFlux_eq_fiber]
  have hweight := fluxWeight_pos (profileLapse scale) (profileLapse_pos scale)
    (CoupledWarp.profileHeight scale hscale
      (prescribed point, data.gradient (toSmooth data hcompact function) point))
    (data.gradient (toSmooth data hcompact function) point)
  change 0 ≤ inner ℝ
    (profileSpatialFlux scale hscale prescribed point
      (data.gradient (toSmooth data hcompact function) point))
    (deriv scalar ((toSmooth data hcompact function : M → ℝ) point) •
      data.gradient (toSmooth data hcompact function) point)
  simp only [profileSpatialFlux, scalarFlux, normalizedSlope, inner_smul_left,
    inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq]
  exact mul_nonneg (hderivative _) (mul_nonneg hweight.le (sq_nonneg _))

theorem profileFluxExtendedFunctional_neg (function : EnergyGenerator data domain hcompact) :
    profileFluxExtendedFunctional data hcompact scale hscale prescribed hprescribed (-function) =
      -profileFluxExtendedFunctional data hcompact scale hscale prescribed hprescribed function := by
  apply ContinuousLinearMap.ext
  intro test
  refine UniformSpace.Completion.induction_on test ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro generator
    rw [profileFluxExtendedFunctional_coe, ContinuousLinearMap.neg_apply,
      profileFluxExtendedFunctional_coe]
    unfold profileFluxPairing
    rw [← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun point => by
      letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      have hgradient : data.gradient (toSmooth data hcompact (-function)) point =
          -data.gradient (toSmooth data hcompact function) point := by
        change data.gradient (fun other => -(toSmooth data hcompact function : M → ℝ) other) point = _
        unfold SmoothInitialData.gradient
        rw [mvfderiv_fun_neg, map_neg]
      have hheight : data.profileHeight scale hscale prescribed (toSmooth data hcompact (-function)) point =
          data.profileHeight scale hscale prescribed (toSmooth data hcompact function) point := by
        simp only [SmoothInitialData.profileHeight, hgradient,
          data.tangentNorm_eq_bundle_norm, norm_neg]
      have hweight : data.profileWeight scale hscale prescribed (toSmooth data hcompact (-function)) point =
          data.profileWeight scale hscale prescribed (toSmooth data hcompact function) point := by
        simp only [SmoothInitialData.profileWeight, hheight, hgradient,
          data.tangentNorm_eq_bundle_norm, norm_neg]
      change inner ℝ
        (data.profileFlux scale hscale prescribed (toSmooth data hcompact (-function)) point)
        (data.gradient (toSmooth data hcompact generator) point) =
          -inner ℝ
            (data.profileFlux scale hscale prescribed (toSmooth data hcompact function) point)
            (data.gradient (toSmooth data hcompact generator) point)
      simp only [SmoothInitialData.profileFlux, hweight, hgradient,
        smul_neg, inner_neg_left]

end EnergyGenerator

namespace IntrinsicH1

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
  (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ) (hprescribed : Continuous prescribed)

theorem profileFluxFunctional_neg (function : IntrinsicH1 data domain hcompact) :
    profileFluxFunctional data hcompact scale hscale prescribed hprescribed (-function) =
      -profileFluxFunctional data hcompact scale hscale prescribed hprescribed function := by
  refine UniformSpace.Completion.induction_on function ?_ ?_
  · exact isClosed_eq
      ((profileFluxFunctional_lipschitz data hcompact scale hscale prescribed hprescribed).continuous.comp
        continuous_neg)
      (profileFluxFunctional_lipschitz data hcompact scale hscale prescribed hprescribed).continuous.neg
  · intro generator
    rw [← UniformSpace.Completion.coe_neg, profileFluxFunctional_coe, profileFluxFunctional_coe]
    exact EnergyGenerator.profileFluxExtendedFunctional_neg data hcompact scale hscale prescribed hprescribed generator

theorem profile_flux_dirichlet_smoothComposition_nonnegative
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (hderivative : ∀ value, 0 ≤ deriv scalar value ∧ deriv scalar value ≤ 1)
    (function : IntrinsicH1 data domain hcompact) :
    0 ≤ profileFluxFunctional data hcompact scale hscale prescribed hprescribed function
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
        ((profileFluxFunctional_lipschitz data hcompact scale hscale prescribed hprescribed).continuous.clm_apply
          hcontinuous)
    · intro generator
      rw [smoothComposition_coe data hcompact scalar hscalar hzero 1 (by norm_num) habsolute,
        profileFluxFunctional_coe, EnergyGenerator.profileFluxExtendedFunctional_coe]
      exact EnergyGenerator.profileFluxPairing_smoothComposition_nonnegative data hcompact scale hscale
        prescribed scalar hscalar hzero (fun value => (hderivative value).1) generator
  · rw [dirichletForm_smoothComposition_eq_integral data hcompact scalar hscalar hzero
      1 (by norm_num) habsolute]
    exact integral_nonneg (fun point => mul_nonneg (hderivative _).1 (sq_nonneg _))

theorem exists_profile_positivePart (level : ℝ) (hlevel : 0 ≤ level)
    (function : IntrinsicH1 data domain hcompact) :
    ∃ truncation : IntrinsicH1 data domain hcompact,
      (valueMap data hcompact truncation : M → ℝ) =ᵐ[data.volume]
        (fun point => max (valueMap data hcompact function point - level) 0) ∧
      0 ≤ profileFluxFunctional data hcompact scale hscale prescribed hprescribed function truncation ∧
      0 ≤ dirichletForm data hcompact function truncation := by
  obtain ⟨truncation, htendsto, hvalue, _hgradient⟩ := exists_positivePart data hcompact level hlevel function
  refine ⟨truncation, hvalue, ?_, ?_⟩
  · have hlimit := (profileFluxFunctional data hcompact scale hscale prescribed hprescribed function)
      |>.continuous.tendsto truncation |>.comp htendsto
    apply ge_of_tendsto' hlimit
    intro index
    exact (profile_flux_dirichlet_smoothComposition_nonnegative data hcompact scale hscale prescribed hprescribed
      (SmoothPositivePartApproximation.approximation level (1 / ((index : ℝ) + 1)))
      (SmoothPositivePartApproximation.approximation_contDiff level (1 / ((index : ℝ) + 1)))
      (SmoothPositivePartApproximation.approximation_zero hlevel (by positivity))
      (SmoothPositivePartApproximation.approximation_deriv_bounds level (1 / ((index : ℝ) + 1))) function).1
  · apply ge_of_tendsto' (((dirichletForm data hcompact function).continuous.tendsto truncation).comp htendsto)
    intro index
    exact (profile_flux_dirichlet_smoothComposition_nonnegative data hcompact scale hscale prescribed hprescribed
      (SmoothPositivePartApproximation.approximation level (1 / ((index : ℝ) + 1)))
      (SmoothPositivePartApproximation.approximation_contDiff level (1 / ((index : ℝ) + 1)))
      (SmoothPositivePartApproximation.approximation_zero hlevel (by positivity))
      (SmoothPositivePartApproximation.approximation_deriv_bounds level (1 / ((index : ℝ) + 1))) function).2

theorem profile_weak_value_le (viscosity capillarity bound : ℝ)
    (hviscosity : 0 ≤ viscosity) (hcapillarity : 0 < capillarity) (hbound : 0 ≤ bound)
    (function : IntrinsicH1 data domain hcompact) (source : Lp ℝ 2 data.volume)
    (hsource : ∀ᵐ point ∂data.volume, source point ≤ bound)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      profileFluxFunctional data hcompact scale hscale prescribed hprescribed function test +
        viscosity * dirichletForm data hcompact function test +
        capillarity * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
          inner ℝ source (valueMap data hcompact test)) :
    ∀ᵐ point ∂data.volume, valueMap data hcompact function point ≤ bound / capillarity := by
  let level := bound / capillarity
  have hlevel : 0 ≤ level := div_nonneg hbound hcapillarity.le
  have hlevelEquation : capillarity * level = bound := by
    dsimp only [level]
    field_simp [hcapillarity.ne']
  obtain ⟨truncation, hvalue, hflux, hdirichlet⟩ :=
    exists_profile_positivePart data hcompact scale hscale prescribed hprescribed level hlevel function
  let values := valueMap data hcompact function
  let positive := valueMap data hcompact truncation
  have hcomparison : capillarity * ‖positive‖ ^ 2 ≤
      capillarity * inner ℝ values positive - inner ℝ source positive := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, L2.inner_def,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((L2.integrable_inner (𝕜 := ℝ) values positive).const_mul capillarity)
        (L2.integrable_inner (𝕜 := ℝ) source positive)]
    apply integral_mono_ae
      ((L2.integrable_inner (𝕜 := ℝ) positive positive).const_mul capillarity)
      (((L2.integrable_inner (𝕜 := ℝ) values positive).const_mul capillarity).sub
        (L2.integrable_inner (𝕜 := ℝ) source positive))
    filter_upwards [hvalue, hsource] with point hpositive hsource
    change positive point = max (values point - level) 0 at hpositive
    simp only [Real.inner_apply, Pi.sub_apply]
    rw [hpositive]
    by_cases habove : level ≤ values point
    · rw [max_eq_left (sub_nonneg.mpr habove)]
      have hproduct := mul_nonneg (sub_nonneg.mpr hsource) (sub_nonneg.mpr habove)
      have hidentity : capillarity * (values point - level) * (values point - level) +
          (bound - source point) * (values point - level) =
          capillarity * (values point * (values point - level)) -
            source point * (values point - level) := by
        rw [← hlevelEquation]
        ring
      nlinarith [hidentity]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge habove))]
      simp only [mul_zero, sub_zero, le_refl]
  have hnonpositive : capillarity * inner ℝ values positive - inner ℝ source positive ≤ 0 := by
    have h := hequation truncation
    change profileFluxFunctional data hcompact scale hscale prescribed hprescribed function truncation +
      viscosity * dirichletForm data hcompact function truncation +
      capillarity * inner ℝ values positive = inner ℝ source positive at h
    linarith [mul_nonneg hviscosity hdirichlet]
  have hproductNonpositive : capillarity * ‖positive‖ ^ 2 ≤ 0 :=
    hcomparison.trans hnonpositive
  have hsquare : ‖positive‖ ^ 2 ≤ 0 :=
    le_of_mul_le_mul_left (by simpa only [mul_zero] using hproductNonpositive) hcapillarity
  have hnorm : ‖positive‖ = 0 := by
    nlinarith [sq_nonneg ‖positive‖, norm_nonneg positive]
  have hzero : positive = 0 := norm_eq_zero.mp hnorm
  have hzeroAE := Lp.eq_zero_iff_ae_eq_zero.mp hzero
  filter_upwards [hvalue, hzeroAE] with point hvalue hzero
  change positive point = 0 at hzero
  change positive point = max (values point - level) 0 at hvalue
  have hnonpositive := le_max_left (values point - level) 0
  rw [← hvalue, hzero] at hnonpositive
  exact sub_nonpos.mp hnonpositive

theorem profile_weak_abs_value_le (viscosity capillarity bound : ℝ)
    (hviscosity : 0 ≤ viscosity) (hcapillarity : 0 < capillarity) (hbound : 0 ≤ bound)
    (function : IntrinsicH1 data domain hcompact) (source : Lp ℝ 2 data.volume)
    (hsource : ∀ᵐ point ∂data.volume, |source point| ≤ bound)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      profileFluxFunctional data hcompact scale hscale prescribed hprescribed function test +
        viscosity * dirichletForm data hcompact function test +
        capillarity * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
          inner ℝ source (valueMap data hcompact test)) :
    ∀ᵐ point ∂data.volume, |valueMap data hcompact function point| ≤ bound / capillarity := by
  have hupper := profile_weak_value_le data hcompact scale hscale prescribed hprescribed
    viscosity capillarity bound hviscosity hcapillarity hbound function source
    (hsource.mono (fun _ h => (le_abs_self _).trans h)) hequation
  have hnegativeSource : ∀ᵐ point ∂data.volume, (-source) point ≤ bound := by
    filter_upwards [hsource, Lp.coeFn_neg source] with point hsource hnegative
    rw [hnegative, Pi.neg_apply]
    exact (neg_le_abs _).trans hsource
  have hnegativeEquation (test : IntrinsicH1 data domain hcompact) :
      profileFluxFunctional data hcompact scale hscale prescribed hprescribed (-function) test +
        viscosity * dirichletForm data hcompact (-function) test +
        capillarity * inner ℝ (valueMap data hcompact (-function)) (valueMap data hcompact test) =
          inner ℝ (-source) (valueMap data hcompact test) := by
    rw [profileFluxFunctional_neg, ContinuousLinearMap.neg_apply, map_neg,
      ContinuousLinearMap.neg_apply, map_neg, inner_neg_left, inner_neg_left]
    linarith [hequation test]
  have hlower := profile_weak_value_le data hcompact scale hscale prescribed hprescribed
    viscosity capillarity bound hviscosity hcapillarity hbound (-function) (-source)
    hnegativeSource hnegativeEquation
  rw [map_neg] at hlower
  filter_upwards [hupper, hlower, Lp.coeFn_neg (valueMap data hcompact function)]
    with point hupper hlower hnegative
  rw [hnegative, Pi.neg_apply] at hlower
  exact abs_le.mpr ⟨by linarith, hupper⟩

end IntrinsicH1

end

end JSPPenrose.ManifoldMixedGraph
