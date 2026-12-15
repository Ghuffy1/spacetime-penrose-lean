module

public import JSPPenrose.IntrinsicC1HolderProfileC2

/-! The original weak solution has a local C2 representative when its prescribed coordinate gradient is Holder continuous. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace ENNReal NNReal
open EllipticPdes.Sobolev CoupledWarp NonlinearEvans

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance prescribedProfileC2RegularityMeasurableSpace : MeasurableSpace M := borel M
local instance prescribedProfileC2RegularityBorelSpace : BorelSpace M := ⟨rfl⟩

theorem continuous_C1_holder_profile_representative_C2
    (data : SmoothInitialData M) {domain : Set M} (hopen : IsOpen domain)
    (hcompact : IsCompact (closure domain))
    (prescribedRegion : Set M) (hprescribedRegion : UniqueMDiffOn (𝓡∂ 3) prescribedRegion)
    (hdomainRegion : closure domain ⊆ prescribedRegion)
    (hdomainInterior : domain ⊆ interior prescribedRegion)
    (hinterior : ∀ point ∈ domain, (𝓡∂ 3).IsInteriorPoint point)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ)
    (hprescribed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed)
    (hholder : ∀ point ∈ domain, ∃ radius > (0 : ℝ), ∃ constant exponent : ℝ≥0,
      0 < exponent ∧ HolderOnWith constant exponent
        (gradient (prescribed ∘ (interiorSmoothCoordinateChart point).chart.symm))
          (closedBall ((interiorSmoothCoordinateChart point).chart point) radius))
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
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 representative domain := by
  letI : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  intro point hp
  obtain ⟨radius, hradius, constant, exponent, hexponent, hgradientHolder⟩ := hholder point hp
  obtain ⟨neighborhood, hneighborhood, hmember, hsubset, localRepresentative,
      hC2, hlocalContinuous, hlocalValue⟩ :=
    exists_interior_C1_holder_prescribed_profile_representative data hopen hcompact
      prescribedRegion hprescribedRegion hdomainRegion hdomainInterior point hp (hinterior point hp)
      scale hscale prescribed hprescribed radius hradius constant exponent hexponent hgradientHolder
      capillarity slopeBound hslopeBound function valueBound hvalueBound hvalue hslope hequation
  have hagree : EqOn representative localRepresentative neighborhood :=
    Measure.eqOn_open_of_ae_eq
      (Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hsubset hrepresentative) hlocalValue.symm)
      hneighborhood (hcontinuous.mono hsubset) hlocalContinuous
  have hregular : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 representative point :=
    ((hC2.congr hagree) point hmember).contMDiffAt (hneighborhood.mem_nhds hmember)
  exact hregular.contMDiffWithinAt

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
