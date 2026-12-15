module

public import JSPPenrose.IntrinsicProfileParameterContinuity
public import JSPPenrose.LocalNormalizedScalarEquation

/-! Uniform prescribed-value control for the actual completed profile flux functional. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology NNReal RealInnerProductSpace
open CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance parameterFluxMeasurableSpace : MeasurableSpace M := borel M
local instance parameterFluxBorelSpace : BorelSpace M := ⟨rfl⟩

namespace EnergyGenerator

theorem profileFluxPairing_prescribed_sub_bound
    (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
    (scale : ℝ) (hscale : 0 < scale) (first second : M → ℝ)
    (hfirst : Continuous first) (hsecond : Continuous second)
    (error : ℝ) (herror : 0 ≤ error)
    (hclose : ∀ point ∈ closure domain, |first point - second point| ≤ error)
    (function test : EnergyGenerator data domain hcompact) :
    |profileFluxPairing data hcompact scale hscale first function test -
      profileFluxPairing data hcompact scale hscale second function test| ≤
      (scale * error * ‖compactRestrictionLp data (closure domain) hcompact (fun _ : M => (1 : ℝ))
        continuous_const‖) * ‖test‖ := by
  let majorant := compactRestrictionLp data (closure domain) hcompact (fun _ : M => (1 : ℝ)) continuous_const
  have hproduct : Integrable (fun point => majorant point * gradientSize data hcompact test point) data.volume := by
    have h := (Lp.memLp majorant).integrable_mul (gradientSize_memLp data hcompact test)
    simpa only [Pi.mul_def] using h
  have hpointwise : ∀ᵐ point ∂data.volume,
      |profileFluxDensity data hcompact scale hscale first function test point -
        profileFluxDensity data hcompact scale hscale second function test point| ≤
        (scale * error) * (majorant point * gradientSize data hcompact test point) := by
    filter_upwards [compactRestrictionLp_ae data (closure domain) hcompact
      (fun _ : M => (1 : ℝ)) continuous_const] with point hmajorant
    change |profileFluxDensity data hcompact scale hscale first function test point -
      profileFluxDensity data hcompact scale hscale second function test point| ≤ _
    rw [hmajorant]
    by_cases hp : point ∈ closure domain
    · rw [indicator_of_mem hp, one_mul]
      letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      have hflux := (profileSpatialFlux_value_lipschitz scale hscale
        (data.gradient (toSmooth data hcompact function) point)).norm_sub_le (first point) (second point)
      unfold profileFluxDensity
      change |inner ℝ (data.profileFlux scale hscale first (toSmooth data hcompact function) point)
          (data.gradient (toSmooth data hcompact test) point) -
        inner ℝ (data.profileFlux scale hscale second (toSmooth data hcompact function) point)
          (data.gradient (toSmooth data hcompact test) point)| ≤ _
      rw [← inner_sub_left, data.profileFlux_eq_fiber, data.profileFlux_eq_fiber]
      have hfluxBound : ‖profileSpatialFlux scale hscale first point
          (data.gradient (toSmooth data hcompact function) point) -
        profileSpatialFlux scale hscale second point (data.gradient (toSmooth data hcompact function) point)‖ ≤
          scale * error := by
        have hfirstDifference : ‖profileSpatialFlux scale hscale first point
            (data.gradient (toSmooth data hcompact function) point) -
          profileSpatialFlux scale hscale second point (data.gradient (toSmooth data hcompact function) point)‖ ≤
            scale * |first point - second point| := by
          simp only [Real.norm_eq_abs] at hflux
          convert! hflux using 1
        exact hfirstDifference.trans
          (mul_le_mul_of_nonneg_left (hclose point hp) hscale.le)
      exact (abs_real_inner_le_norm _ _).trans (by
        simpa only [gradientSize, data.tangentNorm_eq_bundle_norm] using
          mul_le_mul_of_nonneg_right hfluxBound (norm_nonneg (data.gradient (toSmooth data hcompact test) point)))
    · letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      have hout : point ∉ domain := fun hd => hp (subset_closure hd)
      have hzero : data.gradient (toSmooth data hcompact test) point = 0 := by
        rw [data.gradient_eq_of_eventuallyEq (generator_zero_near_artificial_boundary
          (toSmooth data hcompact test) hout)]
        unfold SmoothInitialData.gradient
        rw [mvfderiv_zero]
        exact (InnerProductSpace.toDual ℝ (SpatialTangent point)).symm.map_zero
      simp only [indicator_of_notMem hp, profileFluxDensity, hzero, map_zero, sub_self, abs_zero,
        zero_mul, mul_zero, le_refl]
  have hintegral : (∫ point, majorant point * gradientSize data hcompact test point ∂data.volume) ≤
      ‖majorant‖ * ‖test‖ := by
    have hequal : inner ℝ majorant (gradientSizeLp data hcompact test) =
        ∫ point, majorant point * gradientSize data hcompact test point ∂data.volume := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [gradientSizeLp_ae data hcompact test] with point hpoint
      simp only [Real.inner_apply, hpoint]
    rw [← hequal]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (gradientSizeLp_norm_le data hcompact test) (norm_nonneg majorant))
  rw [profileFluxPairing, profileFluxPairing, ← integral_sub
    (profileFluxDensity_integrable data hcompact scale hscale first hfirst function test)
    (profileFluxDensity_integrable data hcompact scale hscale second hsecond function test)]
  have hnorm := norm_integral_le_of_norm_le (f := fun p => profileFluxDensity data hcompact scale hscale first function test p -
    profileFluxDensity data hcompact scale hscale second function test p) (hproduct.const_mul (scale * error))
    (by simpa only [Real.norm_eq_abs] using hpointwise)
  rw [integral_const_mul] at hnorm
  have habsolute : |∫ point, profileFluxDensity data hcompact scale hscale first function test point -
      profileFluxDensity data hcompact scale hscale second function test point ∂data.volume| ≤
      (scale * error) * ∫ point, majorant point * gradientSize data hcompact test point ∂data.volume := by
    simpa only [Real.norm_eq_abs] using hnorm
  exact habsolute.trans
    ((mul_le_mul_of_nonneg_left hintegral (mul_nonneg hscale.le herror)).trans_eq (by ring))

end EnergyGenerator

namespace IntrinsicH1

theorem profileFluxFunctional_prescribed_sub_bound
    (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
    (scale : ℝ) (hscale : 0 < scale) (first second : M → ℝ)
    (hfirst : Continuous first) (hsecond : Continuous second)
    (error : ℝ) (herror : 0 ≤ error)
    (hclose : ∀ point ∈ closure domain, |first point - second point| ≤ error)
    (function : IntrinsicH1 data domain hcompact) :
    ‖profileFluxFunctional data hcompact scale hscale first hfirst function -
      profileFluxFunctional data hcompact scale hscale second hsecond function‖ ≤
      scale * error * ‖compactRestrictionLp data (closure domain) hcompact (fun _ : M => (1 : ℝ)) continuous_const‖ := by
  let constant := scale * error * ‖compactRestrictionLp data (closure domain) hcompact
    (fun _ : M => (1 : ℝ)) continuous_const‖
  change ‖profileFluxFunctional data hcompact scale hscale first hfirst function -
    profileFluxFunctional data hcompact scale hscale second hsecond function‖ ≤ constant
  refine UniformSpace.Completion.induction_on function ?_ ?_
  · have diff : Continuous (fun w : IntrinsicH1 data domain hcompact =>
        profileFluxFunctional data hcompact scale hscale first hfirst w -
        profileFluxFunctional data hcompact scale hscale second hsecond w) := by
      simpa only [Pi.sub_def] using (profileFluxFunctional_lipschitz data hcompact scale hscale first hfirst).continuous.sub
        (profileFluxFunctional_lipschitz data hcompact scale hscale second hsecond).continuous
    have hc := continuous_norm (E := (IntrinsicH1 data domain hcompact →L[ℝ] ℝ))
    apply isClosed_le _ continuous_const
    convert! hc.comp diff using 1
  · intro generator
    rw [profileFluxFunctional_coe, profileFluxFunctional_coe]
    apply ContinuousLinearMap.opNorm_le_bound _ (by dsimp only [constant]; positivity)
    intro test
    refine UniformSpace.Completion.induction_on test ?_ ?_
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · intro testGenerator
      simpa only [ContinuousLinearMap.sub_apply, EnergyGenerator.profileFluxExtendedFunctional_coe,
        Real.norm_eq_abs, UniformSpace.Completion.norm_coe] using
        EnergyGenerator.profileFluxPairing_prescribed_sub_bound data hcompact scale hscale first second
          hfirst hsecond error herror hclose generator testGenerator

theorem profileFluxFunctional_tendsto_of_value_approximation
    (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ) (hprescribed : Continuous prescribed)
    (approximation : ℕ → M → ℝ) (happroximation : ∀ index, Continuous (approximation index))
    (error : ℕ → ℝ) (herror : ∀ index, 0 ≤ error index) (herrorLimit : Tendsto error atTop (𝓝 0))
    (hclose : ∀ index point, point ∈ closure domain → |approximation index point - prescribed point| ≤ error index)
    (sequence : ℕ → IntrinsicH1 data domain hcompact) (limit : IntrinsicH1 data domain hcompact)
    (hlimit : Tendsto sequence atTop (𝓝 limit)) :
    Tendsto (fun index => profileFluxFunctional data hcompact scale hscale
      (approximation index) (happroximation index) (sequence index)) atTop
        (𝓝 (profileFluxFunctional data hcompact scale hscale prescribed hprescribed limit)) := by
  let volumeBound := ‖compactRestrictionLp data (closure domain) hcompact (fun _ : M => (1 : ℝ)) continuous_const‖
  have hfixed := ((profileFluxFunctional_lipschitz data hcompact scale hscale prescribed hprescribed).continuous.tendsto limit).comp hlimit
  have herrorZero : Tendsto (fun index => profileFluxFunctional data hcompact scale hscale
      (approximation index) (happroximation index) (sequence index) -
        profileFluxFunctional data hcompact scale hscale prescribed hprescribed (sequence index)) atTop (𝓝 0) := by
    let d : ℕ → (IntrinsicH1 data domain hcompact →L[ℝ] ℝ) := fun index =>
      profileFluxFunctional data hcompact scale hscale (approximation index) (happroximation index) (sequence index) -
        profileFluxFunctional data hcompact scale hscale prescribed hprescribed (sequence index)
    change Tendsto d atTop (𝓝 0)
    apply squeeze_zero_norm (f := d) (a := fun index => scale * error index * volumeBound)
    · intro index
      exact profileFluxFunctional_prescribed_sub_bound data hcompact
        scale hscale _ _ (happroximation index) hprescribed (error index) (herror index)
        (hclose index) (sequence index)
    · simpa only [volumeBound, mul_zero, zero_mul] using (herrorLimit.const_mul scale).mul_const volumeBound
  simpa only [Function.comp_apply, Pi.add_apply, sub_add_cancel, zero_add] using herrorZero.add hfixed

end IntrinsicH1

end

end JSPPenrose.ManifoldMixedGraph
