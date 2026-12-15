module

public import JSPPenrose.InteriorEllipticChart
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Compactness.LocallyCompact

/-!
A compact subset of the manifold interior has a finite smooth partition
whose supports are compact subsets of genuine Euclidean chart sources.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold BigOperators

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_compact_interior_chart_partition (compact : Set M) (hcompact : IsCompact compact)
    (hinterior : compact ⊆ (𝓡∂ 3).interior M) :
    ∃ (indices : Finset compact) (charts : indices → SmoothCoordinateChart M),
      ∃ partition : SmoothPartitionOfUnity indices (𝓡∂ 3) M compact,
        (∀ i, HasCompactSupport (partition i)) ∧
        (∀ i, tsupport (partition i) ⊆ (charts i).chart.source) ∧
        (∀ i, (charts i).chart.source ⊆ (𝓡∂ 3).interior M) ∧
        ∀ point ∈ compact, ∑ i, partition i point = 1 := by
  classical
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  have hcharts : ∀ point : compact,
      (point : M) ∈ (interiorSmoothCoordinateChart (point : M)).chart.source :=
    fun point => mem_interiorSmoothCoordinateChart_source (hinterior point.property)
  choose container hcontainer hcontainerPoint hcontainerSubset using
    fun point : compact => exists_compact_subset
      (interiorSmoothCoordinateChart (point : M)).chart.open_source (hcharts point)
  have hcover : compact ⊆ ⋃ point : compact, interior (container point) := by
    intro point hpoint
    exact mem_iUnion.mpr ⟨⟨point, hpoint⟩, hcontainerPoint ⟨point, hpoint⟩⟩
  obtain ⟨indices, hindices⟩ := hcompact.elim_finite_subcover
    (fun point : compact => interior (container point)) (fun _ => isOpen_interior) hcover
  let charts : indices → SmoothCoordinateChart M := fun i => interiorSmoothCoordinateChart (i.val.val : M)
  have hselected : compact ⊆ ⋃ i : indices, interior (container i.val) := by
    intro point hpoint
    obtain ⟨center, hcenter, hmember⟩ := mem_iUnion₂.mp (hindices hpoint)
    exact mem_iUnion.mpr ⟨⟨center, hcenter⟩, hmember⟩
  obtain ⟨partition, hsubordinate⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓡∂ 3) hcompact.isClosed (fun i : indices => interior (container i.val))
    (fun _ => isOpen_interior) hselected
  refine ⟨indices, charts, partition, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hcontainer i.val).of_isClosed_subset (isClosed_tsupport _) 
      ((hsubordinate i).trans interior_subset)
  · intro i
    exact (hsubordinate i).trans (interior_subset.trans (hcontainerSubset i.val))
  · intro i
    exact interiorEuclideanChart_source_subset_interior (i.val.val : M)
  · intro point hpoint
    simpa only [finsum_eq_sum_of_fintype] using partition.sum_eq_one hpoint

end

end JSPPenrose
