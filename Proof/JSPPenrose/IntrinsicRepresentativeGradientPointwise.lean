module

public import JSPPenrose.IntrinsicRepresentativeGradientBound
public import JSPPenrose.IntrinsicWithinGradient

/-! A continuous classical gradient inherits the completed almost-everywhere bound. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance pointwiseGradientMeasurableSpace : MeasurableSpace M := borel M
local instance pointwiseGradientBorelSpace : BorelSpace M := ⟨rfl⟩

theorem gradient_bound_of_C1_representative
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    {domain : Set M} (hopen : IsOpen domain) (hcompact : IsCompact (closure domain))
    (function : IntrinsicH1 data domain hcompact) (representative : M → ℝ)
    (hC1 : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 representative domain)
    (hvalue : representative =ᵐ[data.volume.restrict domain] valueMap data hcompact function)
    (hinterior : ∀ point ∈ domain, (𝓡∂ 3).IsInteriorPoint point)
    (bound : ℝ) (hbound : ∀ᵐ point ∂data.volume, gradientMagnitude data hcompact function point ≤ bound) :
    ∀ point ∈ domain, data.tangentNorm point (data.gradient representative point) ≤ bound := by
  letI : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hidentity := gradientMagnitude_eq_of_C1_representative data endChart hopen hcompact
    function representative hC1 hvalue hinterior
  have hgradient := data.gradientWithin_contMDiffOn_zero (hopen.uniqueMDiffOn (I := 𝓡∂ 3)) hC1
  have hcontinuous : ContinuousOn
      (fun point => data.tangentNorm point (data.gradient representative point)) domain := by
    intro point hpoint
    have hnorm := ((hgradient point hpoint).inner_bundle (hgradient point hpoint)).continuousWithinAt.sqrt
    have hequal : (fun other => data.tangentNorm other (data.gradient representative other)) =ᶠ[𝓝[domain] point]
        (fun other => Real.sqrt (data.metric.inner other (data.gradientWithin domain representative other)
          (data.gradientWithin domain representative other))) := by
      filter_upwards [self_mem_nhdsWithin] with other hother
      rw [data.gradientWithin_eq_gradient_of_mem_interior domain representative
        (hopen.interior_eq.symm ▸ hother)]
      rfl
    exact hnorm.congr_of_eventuallyEq_of_mem hequal hpoint
  have hpointwise : (fun point => min (data.tangentNorm point (data.gradient representative point)) bound)
      =ᵐ[data.volume.restrict domain] (fun point => data.tangentNorm point (data.gradient representative point)) := by
    filter_upwards [hidentity, ae_restrict_of_ae hbound] with point hidentityAt hboundAt
    rw [min_eq_left (by simpa only [← hidentityAt] using hboundAt)]
  have hequal := Measure.eqOn_open_of_ae_eq hpointwise hopen
    (continuous_min.comp_continuousOn (hcontinuous.prodMk continuousOn_const)) hcontinuous
  intro point hp
  exact min_eq_left_iff.mp (hequal hp)

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
