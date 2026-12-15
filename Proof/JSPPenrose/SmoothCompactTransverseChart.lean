module

public import JSPPenrose.CompactTransverseChart
public import JSPPenrose.GlobalInitialData
public import JSPPenrose.EmbeddedSurface

/-!
The compact transverse chart inherits smoothness in both directions
from the genuine local inverse charts that cover its source.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set Topology
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [CompactSpace S] [Nonempty S]
  [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem exists_smooth_compact_transverse_chart (family : ℝ × S → M)
    (localChart : S → OpenPartialHomeomorph (ℝ × S) M)
    (hinjectiveZero : Function.Injective (fun point => family (0, point)))
    (hlocalPoint : ∀ point, ((0 : ℝ), point) ∈ (localChart point).source)
    (hlocalFormula : ∀ point, EqOn family (localChart point) (localChart point).source)
    (hforward : ∀ point, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞
      (localChart point) (localChart point).source)
    (hbackward : ∀ point, ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (localChart point).symm (localChart point).target) :
    ∃ radius > (0 : ℝ), ∃ chart : OpenPartialHomeomorph (ℝ × S) M,
      chart.source = Ioo (-radius) radius ×ˢ (univ : Set S) ∧
      (chart : ℝ × S → M) = family ∧
      chart.source ⊆ ⋃ point, (localChart point).source ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ chart chart.source ∧
      ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ chart.symm chart.target := by
  obtain ⟨radius, hradius, chart, hsource, hformula, hcovered⟩ :=
    exists_compact_transverse_chart family localChart hinjectiveZero hlocalPoint hlocalFormula
  refine ⟨radius, hradius, chart, hsource, hformula, hcovered, ?_, ?_⟩
  · intro original horiginal
    obtain ⟨point, hlocal⟩ := mem_iUnion.mp (hcovered horiginal)
    have hsmooth := (hforward point original hlocal).contMDiffAt
      ((localChart point).open_source.mem_nhds hlocal)
    apply (hsmooth.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(localChart point).open_source.mem_nhds hlocal] with other hother
    change chart other = localChart point other
    rw [hformula]
    exact hlocalFormula point hother
  · intro image himage
    let original := chart.symm image
    have horiginal : original ∈ chart.source := chart.map_target himage
    obtain ⟨point, hlocal⟩ := mem_iUnion.mp (hcovered horiginal)
    have hmap : localChart point original = image := by
      rw [← hlocalFormula point hlocal, ← hformula]
      exact chart.right_inv himage
    have hlocalImage : image ∈ (localChart point).target := by
      rw [← hmap]
      exact (localChart point).map_source hlocal
    have hsmooth := (hbackward point image hlocalImage).contMDiffAt
      ((localChart point).open_target.mem_nhds hlocalImage)
    apply (hsmooth.congr_of_eventuallyEq ?_).contMDiffWithinAt
    have hnearLocal : ∀ᶠ other in 𝓝 image, chart.symm other ∈ (localChart point).source :=
      (chart.continuousAt_symm himage).preimage_mem_nhds
        ((localChart point).open_source.mem_nhds hlocal)
    filter_upwards [chart.open_target.mem_nhds himage, hnearLocal] with other hother hotherLocal
    have hotherMap : localChart point (chart.symm other) = other := by
      rw [← hlocalFormula point hotherLocal, ← hformula]
      exact chart.right_inv hother
    exact ((localChart point).left_inv hotherLocal).symm.trans
      (congrArg (localChart point).symm hotherMap)

end

end JSPPenrose
