module

public import JSPPenrose.CompactMetricComparison
public import JSPPenrose.SupportedMetricTransplant

/-!
A smooth supported pullback transplant with compact support preserves
completeness of the original ambient initial data.
-/

@[expose] public section

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {M N : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N]

theorem isComplete_supportedPullbackData
    (original : SmoothInitialData M) (incoming : SmoothInitialData N)
    (map : M → N) (domain : Set M) (hopen : IsOpen domain)
    (hmap : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ map domain)
    (hinjective : ∀ point ∈ domain, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point))
    (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hsupport : tsupport cutoff ⊆ domain) (hrange : ∀ point, cutoff point ∈ Icc (0 : ℝ) 1)
    (hcompact : HasCompactSupport cutoff) (hcomplete : original.IsComplete) :
    (original.supportedPullbackData incoming map domain hopen hmap hinjective
      cutoff hcutoff hsupport hrange).IsComplete := by
  apply original.isComplete_of_eq_off_compact
    (original.supportedPullbackData incoming map domain hopen hmap hinjective
      cutoff hcutoff hsupport hrange) hcompact _ hcomplete
  intro point hpoint
  have hzero : cutoff point = 0 := image_eq_zero_of_notMem_tsupport hpoint
  exact (original.supportedPullbackData_eq_original_at incoming map domain hopen hmap hinjective
    cutoff hcutoff hsupport hrange point hzero).1.symm

end

end JSPPenrose.SmoothInitialData
