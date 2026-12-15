module

public import JSPPenrose.IntrinsicProfileZeroPrincipal
public import JSPPenrose.IntrinsicH1UniformBounds
public import JSPPenrose.IntrinsicProfileSource
public import JSPPenrose.HilbertVanishingViscosity
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Bounded intrinsic profile solutions have a strong zero-viscosity weak limit. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
open CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance profileZeroViscosityMeasurableSpace : MeasurableSpace M := borel M
local instance profileZeroViscosityBorelSpace : BorelSpace M := ⟨rfl⟩

private theorem ae_abs_le_of_tendsto_L2 {measure : Measure M}
    {sequence : ℕ → Lp ℝ 2 measure} {limit : Lp ℝ 2 measure}
    (hlimit : Tendsto sequence atTop (𝓝 limit)) (bound : ℝ)
    (hbound : ∀ index, ∀ᵐ point ∂measure, |sequence index point| ≤ bound) :
    ∀ᵐ point ∂measure, |limit point| ≤ bound := by
  obtain ⟨indices, _hindices, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hlimit).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.mpr hbound] with point hpoint hpointBound
  exact le_of_tendsto hpoint.abs (Eventually.of_forall fun index => hpointBound (indices index))

theorem exists_strong_profile_zero_viscosity_limit
    (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
    (compactValue : IsCompactOperator (valueMap data hcompact)) (scale : ℝ) (hscale : 4 ≤ scale)
    (prescribed : M → ℝ) (hprescribed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ prescribed)
    (capillarity : ℝ) (hcapillarity : 0 < capillarity)
    (heightBound slopeBound : ℝ) (hheightBound : 0 ≤ heightBound) (hslopeBound : 0 ≤ slopeBound)
    (viscosity : ℕ → ℝ) (hviscosity : Tendsto viscosity atTop (𝓝 0))
    (sequence : ℕ → IntrinsicH1 data domain hcompact)
    (hheight : ∀ index, ∀ᵐ point ∂data.volume, |valueMap data hcompact (sequence index) point| ≤ heightBound)
    (hslope : ∀ index, ∀ᵐ point ∂data.volume, gradientMagnitude data hcompact (sequence index) point ≤ slopeBound)
    (hequation : ∀ index, ∀ test : IntrinsicH1 data domain hcompact,
      profileFluxFunctional data hcompact scale (by linarith) prescribed hprescribed.continuous (sequence index) test +
        viscosity index * dirichletForm data hcompact (sequence index) test +
        capillarity * inner ℝ (valueMap data hcompact (sequence index)) (valueMap data hcompact test) =
          inner ℝ (profileSource data hcompact scale (by linarith) prescribed hprescribed (sequence index))
            (valueMap data hcompact test)) :
    ∃ indices : ℕ → ℕ, StrictMono indices ∧ ∃ limit : IntrinsicH1 data domain hcompact,
      Tendsto (sequence ∘ indices) atTop (𝓝 limit) ∧
      (∀ᵐ point ∂data.volume, |valueMap data hcompact limit point| ≤ heightBound) ∧
      (∀ᵐ point ∂data.volume, gradientMagnitude data hcompact limit point ≤ slopeBound) ∧
      ∀ test : IntrinsicH1 data domain hcompact,
        profileFluxFunctional data hcompact scale (by linarith) prescribed hprescribed.continuous limit test +
          capillarity * inner ℝ (valueMap data hcompact limit) (valueMap data hcompact test) =
            inner ℝ (profileSource data hcompact scale (by linarith) prescribed hprescribed limit)
              (valueMap data hcompact test) := by
  obtain ⟨rawValueBound, hrawValueBound⟩ := hcompact.exists_bound_of_continuousOn hprescribed.continuous.continuousOn
  let valueBound := max rawValueBound 0
  have hvalueBound : 0 ≤ valueBound := le_max_right _ _
  have hvalue (point : M) (hpoint : point ∈ closure domain) : |prescribed point| ≤ valueBound := by
    simpa only [Real.norm_eq_abs] using (hrawValueBound point hpoint).trans (le_max_left _ _)
  obtain ⟨volumeConstant, hvolumeConstant, hnorm⟩ := exists_norm_bound_of_pointwise_bounds data hcompact
  let solutionBound := volumeConstant * (heightBound + slopeBound)
  have hsolutionBound : 0 ≤ solutionBound := by dsimp only [solutionBound]; positivity
  have hsequenceBound (index : ℕ) : ‖sequence index‖ ≤ solutionBound :=
    hnorm heightBound slopeBound hheightBound hslopeBound (sequence index) (hheight index) (hslope index)
  let principal := viscousProfilePrincipal data hcompact scale (by linarith) prescribed hprescribed.continuous 0 capillarity
  let correction := profileViscosityCorrection data hcompact
  let source := profileSource data hcompact scale (by linarith) prescribed hprescribed
  have hprincipal : Continuous principal := by
    let K : ℝ := Real.exp 1 + (|(0 : ℝ)| + |capillarity - 0|)
    let Kpos : NNReal := ⟨K, by dsimp [K]; positivity⟩
    apply LipschitzWith.continuous (K := Kpos)
    apply LipschitzWith.of_dist_le_mul
    intro first second
    rw [dist_eq_norm, dist_eq_norm]
    change ‖principal first - principal second‖ ≤ K * ‖first - second‖
    convert! viscousProfilePrincipal_lipschitz data hcompact scale (by linarith)
      prescribed hprescribed.continuous 0 capillarity first second using 1 <;> simp [K, principal]
  obtain ⟨sourceBound, hsourceBound, hsourceNorm⟩ :=
    exists_profileSource_bound data hcompact scale (by linarith) prescribed hprescribed
  have hcorrectionNorm (index : ℕ) : ‖correction (sequence index)‖ ≤ ‖correction‖ * solutionBound :=
    (correction.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hsequenceBound index) (norm_nonneg _))
  let coercivity := min (profileCoercivity scale valueBound (slopeBound + 1)) capillarity
  have hcoercivity : 0 < coercivity :=
    lt_min (profileCoercivity_pos _ _ _ hscale (by linarith)) hcapillarity
  have hmonotone (first second : ℕ) : coercivity * ‖sequence first - sequence second‖ ^ 2 ≤
      inner ℝ (principal (sequence first) - principal (sequence second)) (sequence first - sequence second) :=
    zeroProfilePrincipal_coercive_on_bounded_gradients data hcompact scale hscale prescribed hprescribed.continuous
      valueBound slopeBound capillarity hvalueBound hslopeBound hcapillarity hvalue
      (sequence first) (sequence second) (hslope first) (hslope second)
  have hoperatorEquation (index : ℕ) : principal (sequence index) + viscosity index • correction (sequence index) =
      (valueMap data hcompact).adjoint (source (sequence index)) := by
    rw [← viscousProfilePrincipal_eq_zero_add_correction data hcompact scale hscale prescribed hprescribed.continuous]
    apply ext_inner_right ℝ
    intro test
    rw [ContinuousLinearMap.adjoint_inner_left, viscousProfilePrincipal_pairing]
    exact hequation index test
  obtain ⟨indices, hindices, limit, hlimit, _hlimitNorm, hlimitEquation⟩ :=
    exists_strong_vanishing_viscosity_limit principal correction hprincipal (valueMap data hcompact)
      compactValue source
      (profileSource_continuous data hcompact scale (by linarith) prescribed hprescribed)
      coercivity solutionBound sourceBound (‖correction‖ * solutionBound) hcoercivity hsolutionBound
      hsourceBound (mul_nonneg correction.opNorm_nonneg hsolutionBound) viscosity hviscosity sequence
      hsequenceBound (fun index => hsourceNorm (sequence index)) hcorrectionNorm hmonotone hoperatorEquation
  have hlimitHeight : ∀ᵐ point ∂data.volume, |valueMap data hcompact limit point| ≤ heightBound :=
    ae_abs_le_of_tendsto_L2 ((valueMap data hcompact).continuous.continuousAt.tendsto.comp hlimit)
      heightBound (fun index => hheight (indices index))
  have hlimitSlope : ∀ᵐ point ∂data.volume, gradientMagnitude data hcompact limit point ≤ slopeBound := by
    have hbounded : ∀ index, ∀ᵐ point ∂data.volume,
        |gradientMagnitude data hcompact ((sequence ∘ indices) index) point| ≤ slopeBound := by
      intro index
      filter_upwards [hslope (indices index), gradientMagnitude_nonneg data hcompact (sequence (indices index))]
        with point hbound hnonnegative
      simpa only [Function.comp_apply, abs_of_nonneg hnonnegative] using hbound
    have h := ae_abs_le_of_tendsto_L2
      ((gradientMagnitude_continuous data hcompact).continuousAt.tendsto.comp hlimit) slopeBound hbounded
    exact h.mono fun point hp => (le_abs_self _).trans hp
  refine ⟨indices, hindices, limit, hlimit, hlimitHeight, hlimitSlope, ?_⟩
  intro test
  have hpair := congrArg (fun value : IntrinsicH1 data domain hcompact => inner ℝ value test) hlimitEquation
  rw [ContinuousLinearMap.adjoint_inner_left, viscousProfilePrincipal_pairing] at hpair
  simpa only [zero_mul, add_zero] using hpair

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
