module

public import JSPPenrose.IntrinsicProfilePrincipal
public import JSPPenrose.ProfileBoundedSlopeCoercivity
public import JSPPenrose.MonotoneNormExcess
public import JSPPenrose.IntrinsicGradientExcess

/-! Bounded completed gradients give strong coercivity of the original profile functional. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
open CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance profileCoercivityMeasurableSpace : MeasurableSpace M := borel M
local instance profileCoercivityBorelSpace : BorelSpace M := ⟨rfl⟩

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
  (scale : ℝ) (hscale : 4 ≤ scale) (prescribed : M → ℝ) (hprescribed : Continuous prescribed)
  (valueBound slopeBound : ℝ) (hvalueBound : 0 ≤ valueBound) (hslopeBound : 0 ≤ slopeBound)
  (hvalue : ∀ point ∈ closure domain, |prescribed point| ≤ valueBound)

include hvalueBound hslopeBound hvalue

namespace EnergyGenerator

private theorem profileFlux_excess_coercivity
    (first second : EnergyGenerator data domain hcompact) :
    let ellipticity := profileCoercivity scale valueBound (slopeBound + 1)
    ellipticity * IntrinsicH1.dirichletForm data hcompact
        ((first : IntrinsicH1 data domain hcompact) - second)
        ((first : IntrinsicH1 data domain hcompact) - second) ≤
      (IntrinsicH1.profileFluxFunctional data hcompact scale (by linarith) prescribed hprescribed first -
        IntrinsicH1.profileFluxFunctional data hcompact scale (by linarith) prescribed hprescribed second)
          ((first : IntrinsicH1 data domain hcompact) - second) +
      (2 * ellipticity * (2 * slopeBound + 1) ^ 2) *
        (‖IntrinsicH1.gradientExcess data hcompact slopeBound first‖ ^ 2 +
          ‖IntrinsicH1.gradientExcess data hcompact slopeBound second‖ ^ 2) := by
  let ellipticity := profileCoercivity scale valueBound (slopeBound + 1)
  let penalty := 2 * ellipticity * (2 * slopeBound + 1) ^ 2
  let difference := first - second
  let fluxDensity := fun point => profileFluxDensity data hcompact scale (by linarith)
      prescribed first difference point -
    profileFluxDensity data hcompact scale (by linarith) prescribed second difference point
  let excess := fun generator point => max (gradientSize data hcompact generator point - slopeBound) 0
  have hellipticity : 0 < ellipticity :=
    profileCoercivity_pos scale valueBound (slopeBound + 1) hscale (by linarith)
  have hfluxIntegrable : Integrable fluxDensity data.volume :=
    (profileFluxDensity_integrable data hcompact scale (by linarith) prescribed hprescribed first difference).sub
      (profileFluxDensity_integrable data hcompact scale (by linarith) prescribed hprescribed second difference)
  have hexcessMem (generator : EnergyGenerator data domain hcompact) : MemLp (excess generator) 2 data.volume :=
    MemLp.ae_eq (IntrinsicH1.gradientExcess_coe_ae data hcompact slopeBound hslopeBound generator)
      (Lp.memLp (IntrinsicH1.gradientExcess data hcompact slopeBound generator))
  have hpointwise (point : M) : ellipticity * gradientSize data hcompact difference point ^ 2 ≤
      fluxDensity point + penalty * (excess first point ^ 2 + excess second point ^ 2) := by
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    have hgradient := data.gradient_sub (toSmooth data hcompact first) (toSmooth data hcompact second)
      (toSmooth data hcompact first).property.1 (toSmooth data hcompact second).property.1 point
    by_cases hpoint : point ∈ closure domain
    · have h := strongly_monotone_on_ball_with_excess
        (profileSpatialFlux scale (by linarith) prescribed point) slopeBound ellipticity
        hslopeBound hellipticity.le (profileSpatialFlux_monotone scale (by linarith) prescribed point)
        (fun left right hleft hright => by
          simpa only [profileSpatialFlux] using
            profile_bounded_slope_strongly_monotone scale valueBound (slopeBound + 1) hscale
              hvalueBound (by linarith) (prescribed point) (hvalue point hpoint) left right hleft hright)
        (data.gradient (toSmooth data hcompact first) point)
        (data.gradient (toSmooth data hcompact second) point)
      change ellipticity * data.tangentNorm point (data.gradient (toSmooth data hcompact difference) point) ^ 2 ≤ _
      dsimp only [fluxDensity, profileFluxDensity, excess, gradientSize, penalty]
      have innerDef (v w : SpatialTangent point) : data.metric.inner point v w = inner ℝ v w := rfl
      have gradSub : data.gradient (toSmooth data hcompact difference) point =
          data.gradient (toSmooth data hcompact first) point - data.gradient (toSmooth data hcompact second) point := hgradient
      simp only [innerDef]
      rw [data.tangentNorm_eq_bundle_norm, ← inner_sub_left, gradSub,
        data.profileFlux_eq_fiber, data.profileFlux_eq_fiber]
      simpa only [data.tangentNorm_eq_bundle_norm] using h
    · have hzero (generator : EnergyGenerator data domain hcompact) :
          data.gradient (toSmooth data hcompact generator) point = 0 := by
        have hgerm := generator_zero_near_artificial_boundary (toSmooth data hcompact generator)
          (fun hp => hpoint (subset_closure hp))
        rw [data.gradient_eq_of_eventuallyEq hgerm]
        unfold SmoothInitialData.gradient
        simp only [mvfderiv_zero, map_zero]
      simp only [gradientSize, fluxDensity, profileFluxDensity, SmoothInitialData.profileFlux,
        hzero, data.tangentNorm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero,
        smul_zero, map_zero, zero_apply, sub_self, excess]
      positivity
  have hintegral := integral_mono
    ((gradientSize_memLp data hcompact difference).integrable_sq.const_mul ellipticity)
    (hfluxIntegrable.add (((hexcessMem first).integrable_sq.add
      (hexcessMem second).integrable_sq).const_mul penalty)) hpointwise
  have hdifference : (difference : IntrinsicH1 data domain hcompact) =
      (first : IntrinsicH1 data domain hcompact) - second := UniformSpace.Completion.coe_sub first second
  have henergy : (∫ point, gradientSize data hcompact difference point ^ 2 ∂data.volume) =
      IntrinsicH1.dirichletForm data hcompact (difference : IntrinsicH1 data domain hcompact) difference := by
    rw [← gradientSizeLp_norm_sq, ← IntrinsicH1.gradientMagnitude_coe,
      IntrinsicH1.gradientMagnitude_norm_sq]
  have hflux : (∫ point, fluxDensity point ∂data.volume) =
      (IntrinsicH1.profileFluxFunctional data hcompact scale (by linarith) prescribed hprescribed first -
        IntrinsicH1.profileFluxFunctional data hcompact scale (by linarith) prescribed hprescribed second)
          (difference : IntrinsicH1 data domain hcompact) := by
    rw [ContinuousLinearMap.sub_apply, IntrinsicH1.profileFluxFunctional_coe,
      IntrinsicH1.profileFluxFunctional_coe, profileFluxExtendedFunctional_coe,
      profileFluxExtendedFunctional_coe]
    exact integral_sub
      (profileFluxDensity_integrable data hcompact scale (by linarith) prescribed hprescribed first difference)
      (profileFluxDensity_integrable data hcompact scale (by linarith) prescribed hprescribed second difference)
  have penaltyInt : Integrable (fun p => penalty * (excess first p ^ 2 + excess second p ^ 2)) data.volume := by
    simpa only [Pi.add_apply] using
      (((hexcessMem first).integrable_sq.add (hexcessMem second).integrable_sq).const_mul penalty)
  change (∫ p, ellipticity * gradientSize data hcompact difference p ^ 2 ∂data.volume) ≤
    ∫ p, fluxDensity p + penalty * (excess first p ^ 2 + excess second p ^ 2) ∂data.volume at hintegral
  rw [integral_const_mul, integral_add hfluxIntegrable penaltyInt,
    integral_const_mul, integral_add (hexcessMem first).integrable_sq (hexcessMem second).integrable_sq,
    henergy, hflux,
    ← IntrinsicH1.gradientExcess_coe_norm_sq data hcompact slopeBound hslopeBound first,
    ← IntrinsicH1.gradientExcess_coe_norm_sq data hcompact slopeBound hslopeBound second] at hintegral
  simpa only [hdifference] using hintegral

end EnergyGenerator

namespace IntrinsicH1

theorem profileFluxFunctional_coercive_with_excess
    (first second : IntrinsicH1 data domain hcompact) :
    let ellipticity := profileCoercivity scale valueBound (slopeBound + 1)
    ellipticity * dirichletForm data hcompact (first - second) (first - second) ≤
      (profileFluxFunctional data hcompact scale (by linarith) prescribed hprescribed first -
        profileFluxFunctional data hcompact scale (by linarith) prescribed hprescribed second) (first - second) +
      (2 * ellipticity * (2 * slopeBound + 1) ^ 2) *
        (‖gradientExcess data hcompact slopeBound first‖ ^ 2 +
          ‖gradientExcess data hcompact slopeBound second‖ ^ 2) := by
  revert second
  refine UniformSpace.Completion.induction_on first ?_ ?_
  · simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro second
    exact isClosed_le (by fun_prop) (by
      have hflux := (profileFluxFunctional_lipschitz data hcompact scale (by linarith) prescribed hprescribed).continuous
      have hexcess := gradientExcess_continuous data hcompact slopeBound
      fun_prop)
  · intro firstGenerator second
    refine UniformSpace.Completion.induction_on second ?_ ?_
    · exact isClosed_le (by fun_prop) (by
        have hflux := (profileFluxFunctional_lipschitz data hcompact scale (by linarith) prescribed hprescribed).continuous
        have hexcess := gradientExcess_continuous data hcompact slopeBound
        fun_prop)
    · intro secondGenerator
      exact EnergyGenerator.profileFlux_excess_coercivity data hcompact scale hscale prescribed hprescribed
        valueBound slopeBound hvalueBound hslopeBound hvalue firstGenerator secondGenerator

theorem profileFluxFunctional_coercive_on_bounded_gradients
    (first second : IntrinsicH1 data domain hcompact)
    (hfirst : ∀ᵐ point ∂data.volume, gradientMagnitude data hcompact first point ≤ slopeBound)
    (hsecond : ∀ᵐ point ∂data.volume, gradientMagnitude data hcompact second point ≤ slopeBound) :
    profileCoercivity scale valueBound (slopeBound + 1) *
        dirichletForm data hcompact (first - second) (first - second) ≤
      (profileFluxFunctional data hcompact scale (by linarith) prescribed hprescribed first -
        profileFluxFunctional data hcompact scale (by linarith) prescribed hprescribed second) (first - second) := by
  have h := profileFluxFunctional_coercive_with_excess data hcompact scale hscale prescribed hprescribed
    valueBound slopeBound hvalueBound hslopeBound hvalue first second
  simpa only [gradientExcess_eq_zero data hcompact slopeBound hslopeBound first hfirst,
    gradientExcess_eq_zero data hcompact slopeBound hslopeBound second hsecond,
    norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, mul_zero] using h

end IntrinsicH1

end

end JSPPenrose.ManifoldMixedGraph
