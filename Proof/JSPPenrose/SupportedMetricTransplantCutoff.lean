module

public import JSPPenrose.SupportedMetricTransplant
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
An actual smooth cutoff localizes the metric transplantation around a
compact set contained in the map's smooth immersion domain.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {M N : Type*}
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

theorem exists_supported_pullback_data (original : SmoothInitialData M) (incoming : SmoothInitialData N)
    (map : M → N) (domain compact : Set M)
    (hopen : IsOpen domain) (hcompact : IsCompact compact) (hsubset : compact ⊆ domain)
    (hmap : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ map domain)
    (hinjective : ∀ point ∈ domain, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point)) :
    ∃ cutoff : M → ℝ, ∃ neighborhood : Set M, ∃ result : SmoothInitialData M,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff ∧ HasCompactSupport cutoff ∧
      IsOpen neighborhood ∧ compact ⊆ neighborhood ∧ neighborhood ⊆ domain ∧
      (∀ point, cutoff point ∈ Icc (0 : ℝ) 1) ∧
      (∀ point ∈ neighborhood,
        result.metric.inner point = SmoothMetricPullback.form incoming.metric map point ∧
        result.secondFundamentalForm point = SmoothMetricPullback.tensor incoming.secondFundamentalForm map point) ∧
      ∀ point ∉ domain, result.metric.inner point = original.metric.inner point ∧
        result.secondFundamentalForm point = original.secondFundamentalForm point := by
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨container, hcontainer, hcompactInside, hcontainerInside⟩ :=
    exists_compact_between hcompact hopen hsubset
  obtain ⟨cutoff, hone, hzero, hrange⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡∂ 3) hcompact.isClosed hcompactInside (n := (⊤ : ℕ∞))
  have hsupportContainer : tsupport (cutoff : M → ℝ) ⊆ container := by
    apply hcontainer.isClosed.closure_subset_iff.mpr
    intro point hpoint
    by_contra houtside
    exact hpoint (hzero point houtside)
  have hsupport : tsupport (cutoff : M → ℝ) ⊆ domain := hsupportContainer.trans hcontainerInside
  have hcutoffCompact : HasCompactSupport (cutoff : M → ℝ) :=
    hcontainer.of_isClosed_subset isClosed_closure hsupportContainer
  obtain ⟨oneNeighborhood, honeOpen, honeContains, honeOn⟩ := eventually_nhdsSet_iff_exists.mp hone
  let neighborhood := oneNeighborhood ∩ domain
  let result := original.supportedPullbackData incoming map domain hopen hmap hinjective
    cutoff cutoff.contMDiff hsupport hrange
  refine ⟨cutoff, neighborhood, result, cutoff.contMDiff, hcutoffCompact,
    honeOpen.inter hopen, subset_inter honeContains hsubset, inter_subset_right, hrange, ?_, ?_⟩
  · intro point hpoint
    exact original.supportedPullbackData_eq_incoming_at incoming map domain hopen hmap hinjective
      cutoff cutoff.contMDiff hsupport hrange point (honeOn point hpoint.1)
  · intro point hpoint
    exact original.supportedPullbackData_eq_original_at incoming map domain hopen hmap hinjective
      cutoff cutoff.contMDiff hsupport hrange point
      (image_eq_zero_of_notMem_tsupport (fun h => hpoint (hsupport h)))

end

end JSPPenrose.SmoothInitialData
