module

public import JSPPenrose.GlobalInitialData
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
A scalar function smooth on an open neighborhood of a compact set has a
compactly supported globally smooth extension agreeing on a smaller
open neighborhood of that entire compact set.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set Topology
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_compact_smooth_scalar_localization (compact domain : Set M)
    (hcompact : IsCompact compact) (hdomain : IsOpen domain) (hinside : compact ⊆ domain)
    (function : M → ℝ) (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function domain) :
    ∃ extension : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ extension ∧
      HasCompactSupport extension ∧ ∃ neighborhood : Set M,
      IsOpen neighborhood ∧ compact ⊆ neighborhood ∧ neighborhood ⊆ domain ∧
      EqOn extension function neighborhood := by
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨container, hcontainer, hcompactInside, hcontainerInside⟩ :=
    exists_compact_between hcompact hdomain hinside
  obtain ⟨cutoff, hone, hzero, _hbound⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡∂ 3) hcompact.isClosed hcompactInside (n := (⊤ : ℕ∞))
  let extension : M → ℝ := fun point => cutoff point * function point
  have hsupport : tsupport extension ⊆ container := by
    apply hcontainer.isClosed.closure_subset_iff.mpr
    intro point hpoint
    by_contra houtside
    exact hpoint (by simp only [extension, hzero point houtside, zero_mul])
  have hextension : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ extension := by
    apply contMDiff_of_tsupport
    intro point hpoint
    exact cutoff.property.contMDiffAt.mul ((hfunction point (hcontainerInside (hsupport hpoint))).contMDiffAt
      (hdomain.mem_nhds (hcontainerInside (hsupport hpoint))))
  have hcompactSupport : HasCompactSupport extension :=
    hcontainer.of_isClosed_subset isClosed_closure hsupport
  obtain ⟨oneNeighborhood, hopen, hcontains, honeOn⟩ := eventually_nhdsSet_iff_exists.mp hone
  refine ⟨extension, hextension, hcompactSupport, oneNeighborhood ∩ domain,
    hopen.inter hdomain, subset_inter hcontains hinside, inter_subset_right, ?_⟩
  intro point hpoint
  change cutoff point * function point = function point
  rw [honeOn point hpoint.1, one_mul]

end

end JSPPenrose
