module

public import JSPPenrose.SmoothPrescriptionInteriorC2

/-! Interior second differentiability of the continuous representative of the
geometric capillary equation for a smooth prescription. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section
open Filter Manifold MeasureTheory Set
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance smoothCapillaryRepMeasurableSpace : MeasurableSpace M := borel M
local instance smoothCapillaryRepBorelSpace : BorelSpace M := ⟨rfl⟩

theorem smooth_prescription_capillary_representative_C2
    (data : SmoothInitialData M) {domain : Set M} (hopen : IsOpen domain)
    (hc : IsCompact (closure domain)) (D : Set M) (unique : UniqueMDiffOn (𝓡∂ 3) D)
    (inside : closure domain ⊆ D) (openInside : domain ⊆ interior D)
    (intr : ∀ p ∈ domain, (𝓡∂ 3).IsInteriorPoint p)
    (scale : ℝ) (hs : 0 < scale) (Z : M → ℝ) (hZ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ Z)
    (viscosity capillarity : ℝ) (hν : 0 < viscosity) (hτ : 0 < capillarity)
    (u : IntrinsicH1 data domain hc)
    (weak : ∀ v : IntrinsicH1 data domain hc,
      profileFluxFunctional data hc scale hs Z hZ.continuous u v +
        viscosity * dirichletForm data hc u v +
        capillarity * inner ℝ (valueMap data hc u) (valueMap data hc v) =
        inner ℝ (profileSourceWithin data hc D unique inside scale hs Z
          ((hZ.of_le (by simp)).contMDiffOn) u) (valueMap data hc v))
    (F : M → ℝ) (hF : ContinuousOn F domain)
    (hrep : F =ᵐ[data.volume.restrict domain] valueMap data hc u) :
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 F domain := by
  letI : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  intro p hp
  obtain ⟨U, hU, hpU, hsub, G, hsmooth, hcontinuous, hG⟩ :=
    smooth_prescription_weak_capillary_interior_C2 data hopen hc D unique inside openInside
      p hp (intr p hp) scale hs Z hZ viscosity capillarity hν hτ u weak
  have hsame : F =ᵐ[data.volume.restrict U] G :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hsub hrep) hG.symm
  have agreement : EqOn F G U :=
    Measure.eqOn_open_of_ae_eq hsame hU (hF.mono hsub) hcontinuous
  exact (((hsmooth p hpU).contMDiffAt (hU.mem_nhds hpU)).congr_of_eventuallyEq
    (Filter.mem_of_superset (hU.mem_nhds hpU) agreement)).contMDiffWithinAt

end
end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
