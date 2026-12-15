module

public import JSPPenrose.AnalyticPatchCoordinates
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
Every compact part of the actual manifold has a finite smooth partition
subordinate to interior balls and sheared boundary half-balls. The
localized factors have compact support. This is the geometric cover
needed by the finite-chart Sobolev graph construction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Metric Set
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

theorem ScalarAnalyticPatchLabel.isCompact_closure_domain
    {data : SmoothInitialData M} (patch : ScalarAnalyticPatchLabel data) :
    IsCompact (closure patch.coordinates.domain) := by
  have hcompactTarget : IsCompact patch.coordinates.target := by
    rcases patch with interiorPatch | boundaryPatch
    · exact isCompact_closedBall _ _
    · exact (isCompact_closedBall _ _).inter_right (𝓡∂ 3).isClosed_range
  have hcompactImage : IsCompact (patch.coordinates.parametrization '' patch.coordinates.target) :=
    hcompactTarget.image_of_continuousOn patch.coordinates.parametrization_smooth.continuousOn
  have hsubset : patch.coordinates.domain ⊆ patch.coordinates.parametrization '' patch.coordinates.target := by
    intro point hpoint
    exact ⟨patch.coordinates.coordinate point, patch.coordinates.coordinate_mapsTo hpoint,
      patch.coordinates.parametrization_coordinate point hpoint⟩
  exact hcompactImage.of_isClosed_subset isClosed_closure
    (closure_minimal hsubset hcompactImage.isClosed)

theorem exists_finite_compact_analytic_partition
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (compact : Set M) (hcompact : IsCompact compact) :
    ∃ (indices : Finset M) (patch : indices → ScalarAnalyticPatchLabel data),
      ∃ partition : SmoothPartitionOfUnity indices (𝓡∂ 3) M compact,
        (∀ i, tsupport (partition i) ⊆ (patch i).coordinates.domain) ∧
        (∀ i, HasCompactSupport (partition i)) ∧
        (∀ point ∈ compact, ∑ i, partition i point = 1) ∧
        ∀ point, ∀ i, 0 ≤ partition i point := by
  letI : SigmaCompactSpace M := endChart.sigmaCompactSpace
  classical
  choose patch hcenter using ScalarAnalyticPatchLabel.exists_centered data
  have hcover : compact ⊆ ⋃ point : M, (patch point).coordinates.domain := by
    intro point _
    refine mem_iUnion.mpr ⟨point, ?_⟩
    simpa only [hcenter point] using (patch point).coordinates.center_mem_domain
  obtain ⟨indices, hindices⟩ := hcompact.elim_finite_subcover
    (fun point => (patch point).coordinates.domain)
    (fun point => (patch point).coordinates.domain_open) hcover
  let selected (i : indices) := patch i.val
  have hselected : compact ⊆ ⋃ i : indices, (selected i).coordinates.domain := by
    intro point hpoint
    obtain ⟨center, hcenter, hcovered⟩ := mem_iUnion₂.mp (hindices hpoint)
    exact mem_iUnion.mpr ⟨⟨center, hcenter⟩, hcovered⟩
  obtain ⟨partition, hsubordinate⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓡∂ 3) hcompact.isClosed (fun i : indices => (selected i).coordinates.domain)
    (fun i => (selected i).coordinates.domain_open) hselected
  refine ⟨indices, selected, partition, hsubordinate, ?_, ?_, ?_⟩
  · intro i
    exact (selected i).isCompact_closure_domain.of_isClosed_subset
      (isClosed_tsupport _) ((hsubordinate i).trans subset_closure)
  · intro point hpoint
    simpa only [finsum_eq_sum_of_fintype] using partition.sum_eq_one hpoint
  · intro point i
    exact partition.nonneg i point

end

end JSPPenrose
