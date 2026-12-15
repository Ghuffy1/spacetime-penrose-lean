module

public import JSPPenrose.IntrinsicProfileFiniteSource
public import JSPPenrose.ProfileParameterLipschitz

/-! The completed intrinsic source changes continuously with the prescribed first derivative. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology NNReal RealInnerProductSpace
open CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance parameterMeasurableSpace : MeasurableSpace M := borel M
local instance parameterBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_profileSourceWithin_parameter_bound
    (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
    (region : Set M) (hregion : UniqueMDiffOn (𝓡∂ 3) region) (hinside : closure domain ⊆ region)
    (scale : ℝ) (hscale : 0 < scale) (gradientBound : ℝ) (hgradientBound : 0 ≤ gradientBound) :
    ∃ constant ≥ (0 : ℝ), ∀ first second : M → ℝ,
      ∀ hfirst : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 first region,
      ∀ hsecond : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 second region,
      (∀ point ∈ closure domain, data.tangentNorm point (data.gradientWithin region first point) ≤ gradientBound) →
      (∀ point ∈ closure domain, data.tangentNorm point (data.gradientWithin region second point) ≤ gradientBound) →
      ∀ error : ℝ, 0 ≤ error →
      (∀ point ∈ closure domain, |first point - second point| +
        data.tangentNorm point (data.gradientWithin region first point - data.gradientWithin region second point) ≤ error) →
      ∀ function : IntrinsicH1 data domain hcompact,
        ‖profileSourceWithin data hcompact region hregion hinside scale hscale first hfirst function -
          profileSourceWithin data hcompact region hregion hinside scale hscale second hsecond function‖ ≤
            constant * error := by
  obtain ⟨tensorBound, htensorBound, htensor⟩ := data.exists_compact_tensor_pair_bound (closure domain) hcompact
  obtain ⟨coefficient, hcoefficient⟩ := exists_profileTensorSource_prescribed_lipschitz
    scale hscale tensorBound gradientBound htensorBound.le hgradientBound
  let majorant := compactRestrictionLp data (closure domain) hcompact (fun _ : M => (1 : ℝ)) continuous_const
  let constant := (coefficient : ℝ) * ‖majorant‖
  refine ⟨constant, mul_nonneg coefficient.coe_nonneg (norm_nonneg _), ?_⟩
  intro first second hfirst hsecond hfirstBound hsecondBound error herror hclose function
  have hbound (generator : EnergyGenerator data domain hcompact) :
      ‖profileSourceWithin data hcompact region hregion hinside scale hscale first hfirst generator -
        profileSourceWithin data hcompact region hregion hinside scale hscale second hsecond generator‖ ≤
          constant * error := by
    have hnorm : ‖EnergyGenerator.profileSourceWithin data hcompact region hregion hinside scale hscale
        first hfirst generator - EnergyGenerator.profileSourceWithin data hcompact region hregion hinside
          scale hscale second hsecond generator‖ ≤ ((coefficient : ℝ) * error) * ‖majorant‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [EnergyGenerator.profileSourceWithin_ae data hcompact region hregion hinside
        scale hscale first hfirst generator,
        EnergyGenerator.profileSourceWithin_ae data hcompact region hregion hinside
          scale hscale second hsecond generator,
        Lp.coeFn_sub (EnergyGenerator.profileSourceWithin data hcompact region hregion hinside
          scale hscale first hfirst generator) (EnergyGenerator.profileSourceWithin data hcompact
          region hregion hinside scale hscale second hsecond generator),
        compactRestrictionLp_ae data (closure domain) hcompact (fun _ : M => (1 : ℝ)) continuous_const]
        with point hfirstValue hsecondValue hsub hmajorant
      rw [hsub, Pi.sub_apply, hfirstValue, hsecondValue, hmajorant]
      by_cases hp : point ∈ closure domain
      · rw [indicator_of_mem hp, indicator_of_mem hp, indicator_of_mem hp,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
        letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
        have hestimate := hcoefficient (SpatialTangent point) (data.secondFundamentalForm point)
          (fun left right => by simpa only [data.tangentNorm_eq_bundle_norm] using htensor point hp left right)
          (first point) (second point) (data.gradientWithin region first point)
          (data.gradientWithin region second point) (data.gradient (EnergyGenerator.toSmooth data hcompact generator) point)
          (by simpa only [data.tangentNorm_eq_bundle_norm] using hfirstBound point hp)
          (by simpa only [data.tangentNorm_eq_bundle_norm] using hsecondBound point hp)
        have hclosePoint : |first point - second point| +
            ‖data.gradientWithin region first point - data.gradientWithin region second point‖ ≤ error := by
          simpa only [data.tangentNorm_eq_bundle_norm] using hclose point hp
        simpa only [SmoothInitialData.profileFiniteSourceField] using
          hestimate.trans (mul_le_mul_of_nonneg_left hclosePoint coefficient.coe_nonneg)
      · simp only [indicator_of_notMem hp, sub_self, norm_zero, mul_zero, le_refl]
    simpa only [profileSourceWithin_coe, constant, mul_assoc, mul_left_comm, mul_comm] using hnorm
  refine UniformSpace.Completion.induction_on function ?_ hbound
  exact isClosed_le
    ((profileSourceWithin_continuous data hcompact region hregion hinside scale hscale first hfirst).sub
      (profileSourceWithin_continuous data hcompact region hregion hinside scale hscale second hsecond)).norm
    continuous_const

theorem profileSourceWithin_tendsto_of_first_derivative_approximation
    (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
    (region : Set M) (hregion : UniqueMDiffOn (𝓡∂ 3) region) (hinside : closure domain ⊆ region)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ)
    (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed region)
    (approximation : ℕ → M → ℝ)
    (happroximation : ∀ index, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (approximation index) region)
    (gradientBound : ℝ) (hgradientBound : 0 ≤ gradientBound)
    (hbound : ∀ point ∈ closure domain, data.tangentNorm point (data.gradientWithin region prescribed point) ≤ gradientBound)
    (happroximationBound : ∀ index point, point ∈ closure domain →
      data.tangentNorm point (data.gradientWithin region (approximation index) point) ≤ gradientBound)
    (error : ℕ → ℝ) (herror : ∀ index, 0 ≤ error index) (herrorLimit : Tendsto error atTop (𝓝 0))
    (hclose : ∀ index point, point ∈ closure domain → |approximation index point - prescribed point| +
      data.tangentNorm point (data.gradientWithin region (approximation index) point -
        data.gradientWithin region prescribed point) ≤ error index)
    (sequence : ℕ → IntrinsicH1 data domain hcompact) (limit : IntrinsicH1 data domain hcompact)
    (hlimit : Tendsto sequence atTop (𝓝 limit)) :
    Tendsto (fun index => profileSourceWithin data hcompact region hregion hinside scale hscale
      (approximation index) (happroximation index) (sequence index)) atTop
        (𝓝 (profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed limit)) := by
  obtain ⟨constant, hconstant, hestimate⟩ := exists_profileSourceWithin_parameter_bound
    data hcompact region hregion hinside scale hscale gradientBound hgradientBound
  have hfixed : Tendsto (fun index => profileSourceWithin data hcompact region hregion hinside
      scale hscale prescribed hprescribed (sequence index)) atTop
        (𝓝 (profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed limit)) :=
    ((profileSourceWithin_continuous data hcompact region hregion hinside scale hscale prescribed hprescribed).tendsto limit).comp hlimit
  have herrorZero : Tendsto (fun index => profileSourceWithin data hcompact region hregion hinside
      scale hscale (approximation index) (happroximation index) (sequence index) -
        profileSourceWithin data hcompact region hregion hinside scale hscale prescribed hprescribed (sequence index))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun index => hestimate _ _ (happroximation index) hprescribed
        (happroximationBound index) hbound (error index) (herror index) (hclose index) (sequence index))
    simpa only [mul_zero] using herrorLimit.const_mul constant
  simpa only [sub_add_cancel, zero_add] using herrorZero.add hfixed

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
