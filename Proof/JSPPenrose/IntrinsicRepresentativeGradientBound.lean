module

public import JSPPenrose.IntrinsicRepresentativeGradient
public import JSPPenrose.IntrinsicGlobalLevelSet

/-! A bounded classical gradient controls the original completed H1 gradient on the whole manifold. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology ENNReal

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance representativeGradientBoundMeasurableSpace : MeasurableSpace M := borel M
local instance representativeGradientBoundBorelSpace : BorelSpace M := ⟨rfl⟩

theorem valueMap_zero_off_open_domain
    (data : SmoothInitialData M) {domain : Set M} (hopen : IsOpen domain)
    (hcompact : IsCompact (closure domain)) (function : IntrinsicH1 data domain hcompact) :
    ∀ᵐ point ∂data.volume, point ∉ domain → valueMap data hcompact function point = 0 := by
  let restriction : Lp ℝ 2 data.volume →L[ℝ] Lp ℝ 2 (data.volume.restrict domainᶜ) :=
    Lp.LpToLpOfMeasureLeSMul (show (1 : ℝ≥0∞) ≠ ⊤ by norm_num)
      (show data.volume.restrict domainᶜ ≤ (1 : ℝ≥0∞) • data.volume by
        simpa only [one_smul] using Measure.restrict_le_self)
  have hrestriction (value : Lp ℝ 2 data.volume) :
      (restriction value : M → ℝ) =ᵐ[data.volume.restrict domainᶜ] value :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ value
  have hzero : restriction (valueMap data hcompact function) = 0 := by
    refine UniformSpace.Completion.induction_on function
      (isClosed_eq (restriction.continuous.comp (valueMap data hcompact).continuous)
        continuous_const) ?_
    intro generator
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have hvalue : (valueMap data hcompact generator : M → ℝ)
        =ᵐ[data.volume] (EnergyGenerator.toSmooth data hcompact generator : M → ℝ) := by
      rw [valueMap_coe]
      exact EnergyGenerator.valueLp_ae data hcompact generator
    filter_upwards [hrestriction (valueMap data hcompact generator), ae_restrict_of_ae hvalue,
      ae_restrict_mem hopen.measurableSet.compl] with point hrestrict hgenerator hpoint
    change restriction (valueMap data hcompact generator) point = 0
    rw [hrestrict, hgenerator]
    exact (generator_zero_near_artificial_boundary
      (EnergyGenerator.toSmooth data hcompact generator) hpoint).self_of_nhds
  have hvanish : (valueMap data hcompact function : M → ℝ)
      =ᵐ[data.volume.restrict domainᶜ] (0 : M → ℝ) :=
    (hrestriction (valueMap data hcompact function)).symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp hzero)
  exact (ae_restrict_iff' hopen.measurableSet.compl).mp hvanish

theorem gradientMagnitude_le_of_C1_representative
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    {domain : Set M} (hopen : IsOpen domain)
    (hcompact : IsCompact (closure domain)) (function : IntrinsicH1 data domain hcompact)
    (representative : M → ℝ)
    (hC1 : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 representative domain)
    (hvalue : representative =ᵐ[data.volume.restrict domain] valueMap data hcompact function)
    (hinterior : ∀ point ∈ domain, (𝓡∂ 3).IsInteriorPoint point)
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hgradient : ∀ point ∈ domain, data.tangentNorm point (data.gradient representative point) ≤ bound) :
    ∀ᵐ point ∂data.volume, gradientMagnitude data hcompact function point ≤ bound := by
  have hidentity := gradientMagnitude_eq_of_C1_representative data endChart hopen hcompact
    function representative hC1 hvalue hinterior
  have hlocal := (ae_restrict_iff' hopen.measurableSet).mp hidentity
  have hzero := valueMap_zero_off_open_domain data hopen hcompact function
  have hlevel := gradientMagnitude_zero_on_level data hcompact endChart function 0
  filter_upwards [hlocal, hzero, hlevel] with point hlocalPoint hzeroPoint hlevelPoint
  by_cases hpoint : point ∈ domain
  · rw [hlocalPoint hpoint]
    exact hgradient point hpoint
  · rw [hlevelPoint (hzeroPoint hpoint)]
    exact hbound

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
