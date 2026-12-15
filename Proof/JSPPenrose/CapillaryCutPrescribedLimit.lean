module

public import JSPPenrose.CompactPrincipalResidualLimit
public import JSPPenrose.IntrinsicProfileZeroViscosity
public import JSPPenrose.IntrinsicProfileParameterFlux

/-! Strong subsequential limits with a C1 prescribed function on the compact region. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open CoupledWarp
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance cutFamilyLimitMeasurableSpace : MeasurableSpace M := borel M
local instance cutFamilyLimitBorelSpace : BorelSpace M := ⟨rfl⟩

private theorem ae_abs_bound_of_L2_limit {measure : Measure M}
    {sequence : ℕ → Lp ℝ 2 measure} {limit : Lp ℝ 2 measure}
    (hlimit : Tendsto sequence atTop (𝓝 limit)) (bound : ℝ)
    (hbound : ∀ index, ∀ᵐ point ∂measure, |sequence index point| ≤ bound) :
    ∀ᵐ point ∂measure, |limit point| ≤ bound := by
  obtain ⟨indices, _hindices, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hlimit).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.mpr hbound] with point hpoint hpointBound
  exact le_of_tendsto hpoint.abs (Eventually.of_forall fun index => hpointBound (indices index))

theorem exists_strong_cut_profile_prescribed_limit
    (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
    (valueCompact : IsCompactOperator (valueMap data hcompact)) (scale : ℝ) (hscale : 4 ≤ scale)
    (region : Set M) (hregion : UniqueMDiffOn (𝓡∂ 3) region) (hinside : closure domain ⊆ region)
    (prescribed : M → ℝ) (hprescribedContinuous : Continuous prescribed)
    (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed region)
    (approximation : ℕ → M → ℝ)
    (happroximation : ∀ index, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (approximation index))
    (prescribedBound : ℝ) (hprescribedBound : 0 ≤ prescribedBound)
    (hprescribedGradient : ∀ point ∈ closure domain,
      data.tangentNorm point (data.gradientWithin region prescribed point) ≤ prescribedBound)
    (happroximationGradient : ∀ index point, point ∈ closure domain →
      data.tangentNorm point (data.gradientWithin region (approximation index) point) ≤ prescribedBound)
    (error : ℕ → ℝ) (herror : ∀ index, 0 ≤ error index) (herrorLimit : Tendsto error atTop (𝓝 0))
    (hclose : ∀ index point, point ∈ closure domain → |approximation index point - prescribed point| +
      data.tangentNorm point (data.gradientWithin region (approximation index) point - data.gradientWithin region prescribed point) ≤ error index)
    (capillarity : ℝ) (hcapillarity : 0 < capillarity)
    (heightBound slopeBound : ℝ) (hheightBound : 0 ≤ heightBound) (hslopeBound : 0 ≤ slopeBound)
    (sequence : ℕ → IntrinsicH1 data domain hcompact)
    (hheight : ∀ index, ∀ᵐ point ∂data.volume, |valueMap data hcompact (sequence index) point| ≤ heightBound)
    (hslope : ∀ index, ∀ᵐ point ∂data.volume, gradientMagnitude data hcompact (sequence index) point ≤ slopeBound)
    (hequation : ∀ index, ∀ test : IntrinsicH1 data domain hcompact,
      profileFluxFunctional data hcompact scale (by linarith) (approximation index)
          (happroximation index).continuous (sequence index) test +
        capillarity * inner ℝ (valueMap data hcompact (sequence index)) (valueMap data hcompact test) =
          inner ℝ (profileSource data hcompact scale (by linarith) (approximation index)
            (happroximation index) (sequence index)) (valueMap data hcompact test)) :
    ∃ indices : ℕ → ℕ, StrictMono indices ∧ ∃ limit : IntrinsicH1 data domain hcompact,
      Tendsto (sequence ∘ indices) atTop (𝓝 limit) ∧
      (∀ᵐ point ∂data.volume, |valueMap data hcompact limit point| ≤ heightBound) ∧
      (∀ᵐ point ∂data.volume, gradientMagnitude data hcompact limit point ≤ slopeBound) ∧
      ∀ test : IntrinsicH1 data domain hcompact,
        profileFluxFunctional data hcompact scale (by linarith) prescribed hprescribedContinuous limit test +
          capillarity * inner ℝ (valueMap data hcompact limit) (valueMap data hcompact test) =
            inner ℝ (profileSourceWithin data hcompact region hregion hinside scale (by linarith) prescribed hprescribed limit)
              (valueMap data hcompact test) := by
  obtain ⟨rawValueBound, hrawValueBound⟩ := hcompact.exists_bound_of_continuousOn hprescribedContinuous.continuousOn
  let valueBound := max rawValueBound 0
  have hvalueBound : 0 ≤ valueBound := le_max_right _ _
  have hvalue (point : M) (hpoint : point ∈ closure domain) : |prescribed point| ≤ valueBound := by
    simpa only [Real.norm_eq_abs] using (hrawValueBound point hpoint).trans (le_max_left _ _)
  obtain ⟨volumeConstant, hvolumeConstant, hnorm⟩ := exists_norm_bound_of_pointwise_bounds data hcompact
  let solutionBound := volumeConstant * (heightBound + slopeBound)
  have hsolutionBound : 0 ≤ solutionBound := by dsimp only [solutionBound]; positivity
  have hsequenceBound (index : ℕ) : ‖sequence index‖ ≤ solutionBound :=
    hnorm heightBound slopeBound hheightBound hslopeBound (sequence index) (hheight index) (hslope index)
  let principal := viscousProfilePrincipal data hcompact scale (by linarith) prescribed hprescribedContinuous 0 capillarity
  let source := profileSourceWithin data hcompact region hregion hinside scale (by linarith) prescribed hprescribed
  let value := valueMap data hcompact
  let fluxError (index : ℕ) := profileFluxFunctional data hcompact scale (by linarith) prescribed
      hprescribedContinuous (sequence index) - profileFluxFunctional data hcompact scale (by linarith)
        (approximation index) (happroximation index).continuous (sequence index)
  let sourceError (index : ℕ) := profileSource data hcompact scale (by linarith) (approximation index)
      (happroximation index) (sequence index) - source (sequence index)
  let residual (index : ℕ) :=
    (InnerProductSpace.toDual ℝ (IntrinsicH1 data domain hcompact)).symm (fluxError index) +
      value.adjoint (sourceError index)
  obtain ⟨sourceConstant, _hsourceConstant, hsourceEstimate⟩ :=
    exists_profileSourceWithin_parameter_bound data hcompact region hregion hinside
      scale (by linarith) prescribedBound hprescribedBound
  have hsourceError (index : ℕ) : ‖sourceError index‖ ≤ sourceConstant * error index := by
    have happroximationOne : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (approximation index) region :=
      (happroximation index).contMDiffOn.of_le (by simp)
    have h := hsourceEstimate (approximation index) prescribed happroximationOne hprescribed
      (happroximationGradient index) hprescribedGradient (error index) (herror index) (hclose index) (sequence index)
    rw [profileSourceWithin_eq_profileSource data hcompact region hregion hinside scale (by linarith)
      (approximation index) happroximationOne (happroximation index) (sequence index)] at h
    exact h
  let majorant := compactRestrictionLp data (closure domain) hcompact (fun _ : M => (1 : ℝ)) continuous_const
  have hvalueClose (index : ℕ) (point : M) (hp : point ∈ closure domain) :
      |prescribed point - approximation index point| ≤ error index := by
    rw [abs_sub_comm]
    exact le_trans (le_add_of_nonneg_right (data.tangentNorm_nonneg _ _)) (hclose index point hp)
  have hfluxError (index : ℕ) : ‖fluxError index‖ ≤ (scale * error index) * ‖majorant‖ :=
    profileFluxFunctional_prescribed_sub_bound data hcompact scale (by linarith) prescribed (approximation index)
      hprescribedContinuous (happroximation index).continuous (error index) (herror index) (hvalueClose index) (sequence index)
  have hresidualBound (index : ℕ) : ‖residual index‖ ≤
      (scale * ‖majorant‖ + ‖value.adjoint‖ * sourceConstant) * error index := by
    calc
      _ ≤ ‖(InnerProductSpace.toDual ℝ (IntrinsicH1 data domain hcompact)).symm (fluxError index)‖ +
          ‖value.adjoint (sourceError index)‖ := norm_add_le _ _
      _ = ‖fluxError index‖ + ‖value.adjoint (sourceError index)‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ (scale * error index) * ‖majorant‖ + ‖value.adjoint‖ * (sourceConstant * error index) :=
        add_le_add (hfluxError index) ((value.adjoint.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hsourceError index) (norm_nonneg _)))
      _ = _ := by ring
  have hresidual : Tendsto residual atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hresidualBound)
      (by simpa only [mul_zero] using herrorLimit.const_mul (scale * ‖majorant‖ + ‖value.adjoint‖ * sourceConstant))
  have hoperatorEquation (index : ℕ) : principal (sequence index) = value.adjoint (source (sequence index)) + residual index := by
    apply ext_inner_right ℝ
    intro test
    simp only [principal, source, residual, fluxError, sourceError, value, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left, InnerProductSpace.toDual_symm_apply,
      inner_sub_left, ContinuousLinearMap.sub_apply, viscousProfilePrincipal_pairing, zero_mul, add_zero]
    linarith only [hequation index test]
  have hprincipal : Continuous principal := by
    let K : ℝ := Real.exp 1 + (|(0 : ℝ)| + |capillarity - 0|)
    let Kpos : NNReal := ⟨K, by dsimp [K]; positivity⟩
    apply LipschitzWith.continuous (K := Kpos)
    apply LipschitzWith.of_dist_le_mul
    intro first second
    rw [dist_eq_norm, dist_eq_norm]
    change ‖principal first - principal second‖ ≤ K * ‖first - second‖
    convert! viscousProfilePrincipal_lipschitz data hcompact scale (by linarith)
      prescribed hprescribedContinuous 0 capillarity first second using 1 <;> simp [K, principal]
  obtain ⟨sourceBound, hsourceBound, hsourceNorm⟩ := exists_profileSourceWithin_bound data hcompact region hregion hinside scale (by linarith)
    prescribed hprescribed
  let coercivity := min (profileCoercivity scale valueBound (slopeBound + 1)) capillarity
  have hcoercivity : 0 < coercivity :=
    lt_min (profileCoercivity_pos _ _ _ hscale (by linarith)) hcapillarity
  have hmonotone (first second : ℕ) : coercivity * ‖sequence first - sequence second‖ ^ 2 ≤
      inner ℝ (principal (sequence first) - principal (sequence second)) (sequence first - sequence second) :=
    zeroProfilePrincipal_coercive_on_bounded_gradients data hcompact scale hscale prescribed hprescribedContinuous
      valueBound slopeBound capillarity hvalueBound hslopeBound hcapillarity hvalue
      (sequence first) (sequence second) (hslope first) (hslope second)
  obtain ⟨indices, hindices, limit, hlimit, _hlimitNorm, hlimitEquation⟩ :=
    exists_strong_limit_of_compact_value_and_small_residual principal hprincipal value
      valueCompact source
      (profileSourceWithin_continuous data hcompact region hregion hinside scale (by linarith) prescribed hprescribed)
      coercivity solutionBound sourceBound hcoercivity hsolutionBound hsourceBound sequence residual
      hresidual hsequenceBound (fun index => hsourceNorm (sequence index)) hmonotone hoperatorEquation
  have hlimitHeight : ∀ᵐ point ∂data.volume, |valueMap data hcompact limit point| ≤ heightBound :=
    ae_abs_bound_of_L2_limit ((valueMap data hcompact).continuous.continuousAt.tendsto.comp hlimit)
      heightBound (fun index => hheight (indices index))
  have hlimitSlope : ∀ᵐ point ∂data.volume, gradientMagnitude data hcompact limit point ≤ slopeBound := by
    have hbounded : ∀ index, ∀ᵐ point ∂data.volume,
        |gradientMagnitude data hcompact ((sequence ∘ indices) index) point| ≤ slopeBound := by
      intro index
      filter_upwards [hslope (indices index), gradientMagnitude_nonneg data hcompact (sequence (indices index))]
        with point hbound hnonnegative
      simpa only [Function.comp_apply, abs_of_nonneg hnonnegative] using hbound
    have h := ae_abs_bound_of_L2_limit
      ((gradientMagnitude_continuous data hcompact).continuousAt.tendsto.comp hlimit) slopeBound hbounded
    exact h.mono fun point hp => (le_abs_self _).trans hp
  refine ⟨indices, hindices, limit, hlimit, hlimitHeight, hlimitSlope, ?_⟩
  intro test
  have hpair := congrArg (fun function : IntrinsicH1 data domain hcompact => inner ℝ function test) hlimitEquation
  rw [ContinuousLinearMap.adjoint_inner_left, viscousProfilePrincipal_pairing] at hpair
  simpa only [zero_mul, add_zero] using hpair

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
