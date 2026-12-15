module

public import JSPPenrose.IntrinsicProfileC1PrescribedRegularity

/-! The existing continuous profile representative has the actual local C1 regularity. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
open EllipticPdes.Sobolev

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance prescribedContinuousMeasurableSpace : MeasurableSpace M := borel M
local instance prescribedContinuousBorelSpace : BorelSpace M := ⟨rfl⟩

theorem continuous_C1_prescribed_profile_representative_regular
    (data : SmoothInitialData M) {domain : Set M} (hopen : IsOpen domain)
    (hcompact : IsCompact (closure domain))
    (prescribedRegion : Set M) (hprescribedRegion : UniqueMDiffOn (𝓡∂ 3) prescribedRegion)
    (hdomainRegion : closure domain ⊆ prescribedRegion)
    (hdomainInterior : domain ⊆ interior prescribedRegion)
    (hinterior : ∀ point ∈ domain, (𝓡∂ 3).IsInteriorPoint point)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ)
    (hprescribed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed)
    (capillarity slopeBound : ℝ) (hslopeBound : 0 ≤ slopeBound)
    (function : IntrinsicH1 data domain hcompact)
    (valueBound : ℝ) (hvalueBound : 0 ≤ valueBound)
    (hvalue : ∀ᵐ point ∂data.volume, |valueMap data hcompact function point| ≤ valueBound)
    (hslope : ∀ᵐ point ∂data.volume, gradientMagnitude data hcompact function point ≤ slopeBound)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      profileFluxFunctional data hcompact scale hscale prescribed hprescribed.continuous function test +
        capillarity * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
          inner ℝ (profileSourceWithin data hcompact prescribedRegion hprescribedRegion hdomainRegion
            scale hscale prescribed hprescribed.contMDiffOn function) (valueMap data hcompact test))
    (representative : M → ℝ) (hcontinuous : ContinuousOn representative domain)
    (hrepresentative : representative =ᵐ[data.volume.restrict domain] valueMap data hcompact function) :
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 representative domain ∧
      ∀ center ∈ domain, ∃ neighborhood : Set M,
        IsOpen neighborhood ∧ center ∈ neighborhood ∧ neighborhood ⊆ domain ∧
        ∃ chart : SmoothCoordinateChart M, ∃ radius > (0 : ℝ), ∃ scalar : SpatialPoint → ℝ,
          center ∈ chart.chart.source ∧
          ball (chart.chart center) radius ⊆ chart.chart.target ∧
          neighborhood = chart.representativeNeighborhood (ball (chart.chart center) radius) ∧
          EqOn representative (scalar ∘ chart.chart) neighborhood ∧
          ContDiffOn ℝ 1 scalar (ball (chart.chart center) radius) ∧
          ∀ direction, ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
            ∀ x ∈ ball (chart.chart center) radius, ∀ y ∈ ball (chart.chart center) radius,
              |partialD direction scalar y - partialD direction scalar x| ≤
                constant * dist y x ^ exponent := by
  letI : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  have hlocal (center : M) (hcenter : center ∈ domain) :
      ∃ neighborhood : Set M, IsOpen neighborhood ∧ center ∈ neighborhood ∧ neighborhood ⊆ domain ∧
        ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 representative neighborhood ∧
        ∃ chart : SmoothCoordinateChart M, ∃ radius > (0 : ℝ), ∃ scalar : SpatialPoint → ℝ,
          center ∈ chart.chart.source ∧
          ball (chart.chart center) radius ⊆ chart.chart.target ∧
          neighborhood = chart.representativeNeighborhood (ball (chart.chart center) radius) ∧
          EqOn representative (scalar ∘ chart.chart) neighborhood ∧
          ContDiffOn ℝ 1 scalar (ball (chart.chart center) radius) ∧
          ∀ direction, ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
            ∀ x ∈ ball (chart.chart center) radius, ∀ y ∈ ball (chart.chart center) radius,
              |partialD direction scalar y - partialD direction scalar x| ≤
                constant * dist y x ^ exponent := by
    obtain ⟨neighborhood, hneighborhood, hmember, hsubset, localRepresentative, hC1,
      hlocalContinuous, hlocalValue, chart, radius, hradius, scalar, hsource, htarget,
      hneighborhoodEq, hscalarEq, hscalarC1, hholder⟩ :=
      exists_interior_C1_prescribed_profile_representative data hopen hcompact
        prescribedRegion hprescribedRegion hdomainRegion hdomainInterior center hcenter (hinterior center hcenter)
        scale hscale prescribed hprescribed capillarity slopeBound hslopeBound function
        valueBound hvalueBound hvalue hslope hequation
    have hagree : EqOn representative localRepresentative neighborhood :=
      Measure.eqOn_open_of_ae_eq
        (Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hsubset hrepresentative) hlocalValue.symm)
        hneighborhood (hcontinuous.mono hsubset) hlocalContinuous
    exact ⟨neighborhood, hneighborhood, hmember, hsubset, hC1.congr hagree,
      chart, radius, hradius, scalar, hsource, htarget, hneighborhoodEq,
      hagree.trans hscalarEq, hscalarC1, hholder⟩
  constructor
  · intro point hpoint
    obtain ⟨neighborhood, hneighborhood, hmember, _hsubset, hC1, _⟩ := hlocal point hpoint
    exact ((hC1 point hmember).contMDiffAt (hneighborhood.mem_nhds hmember)).contMDiffWithinAt
  · intro center hcenter
    obtain ⟨neighborhood, hneighborhood, hmember, hsubset, _hC1, hchart⟩ := hlocal center hcenter
    exact ⟨neighborhood, hneighborhood, hmember, hsubset, hchart⟩

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
