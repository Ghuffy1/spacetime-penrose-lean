module

public import JSPPenrose.CompactAnalyticPartition
public import JSPPenrose.BoundaryDefiningFunction
public import JSPPenrose.LocalNormalizedScalarEquation
public import JSPPenrose.EndEnclosure
public import Mathlib.Topology.Compactness.LocallyCompact

/-!
Compact-region localization with a partition equal to one on a whole
neighborhood. The derivative sum therefore vanishes at every point of
the region, including its frontier. The physical boundary lies in the
relative interior of any end enclosure of the physical boundary.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_finite_analytic_partition_near_compact
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (compact : Set M) (hcompact : IsCompact compact) :
    ∃ (neighborhood : Set M), IsOpen neighborhood ∧ compact ⊆ neighborhood ∧
      ∃ (indices : Finset M) (patch : indices → ScalarAnalyticPatchLabel data),
        ∃ partition : SmoothPartitionOfUnity indices (𝓡∂ 3) M (closure neighborhood),
          (∀ i, tsupport (partition i) ⊆ (patch i).coordinates.domain) ∧
          (∀ i, HasCompactSupport (partition i)) ∧
          (∀ point ∈ neighborhood, ∑ i, partition i point = 1) ∧
          (∀ point ∈ neighborhood,
            ∑ i, mvfderiv (I := 𝓡∂ 3) (partition i) point = 0) ∧
          ∀ point, ∀ i, 0 ≤ partition i point := by
  letI : LocallyCompactSpace (EuclideanHalfSpace 3) := by
    change LocallyCompactSpace {point : EuclideanSpace ℝ (Fin 3) // 0 ≤ point 0}
    exact (isClosed_le continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 3) M
  obtain ⟨larger, hlarger, hinside⟩ := exists_compact_superset hcompact
  let neighborhood := interior larger
  have hclosure : IsCompact (closure neighborhood) :=
    hlarger.of_isClosed_subset isClosed_closure
      (hlarger.isClosed.closure_subset_iff.mpr interior_subset)
  obtain ⟨indices, patch, partition, hsubordinate, hsupport, hsum, hnonnegative⟩ :=
    exists_finite_compact_analytic_partition endChart data (closure neighborhood) hclosure
  refine ⟨neighborhood, isOpen_interior, hinside, indices, patch, partition,
    hsubordinate, hsupport, ?_, ?_, hnonnegative⟩
  · intro point hpoint
    exact hsum point (subset_closure hpoint)
  · intro point hpoint
    have hgerm : (fun other => ∑ i, partition i other) =ᶠ[𝓝 point]
        (fun _ => (1 : ℝ)) := by
      filter_upwards [isOpen_interior.mem_nhds hpoint] with other hother
      exact hsum other (subset_closure hother)
    have hderivative := mvfderiv_eq_of_eventuallyEq hgerm
    rw [mvfderiv_finset_sum Finset.univ (fun i => (partition i : M → ℝ)) point
      (fun i _ => (partition i).contMDiff), mvfderiv_const] at hderivative
    exact hderivative

namespace EndEnclosure

variable {surface : ClosedSurface M} {endChart : AsymptoticEnd M}

theorem physicalBoundary_disjoint_surface
    (enclosure : EndEnclosure surface ((𝓡∂ 3).boundary M) endChart) :
    Disjoint ((𝓡∂ 3).boundary M) surface.carrier := by
  apply Set.disjoint_left.mpr
  intro point hboundary hsurface
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint point).mp
    (enclosure.isInterior ⟨point, hsurface⟩) hboundary

theorem physicalBoundary_subset_interior
    (enclosure : EndEnclosure surface ((𝓡∂ 3).boundary M) endChart) :
    (𝓡∂ 3).boundary M ⊆ interior enclosure.region := by
  intro point hpoint
  apply (mem_interior_iff_notMem_frontier (enclosure.boundary_subset hpoint)).mpr
  intro hfrontier
  have hsurface : point ∈ surface.carrier := enclosure.frontier_eq ▸ hfrontier
  exact Set.disjoint_left.mp enclosure.physicalBoundary_disjoint_surface hpoint hsurface

theorem exists_finite_analytic_partition_near_region
    (enclosure : EndEnclosure surface ((𝓡∂ 3).boundary M) endChart)
    (data : SmoothInitialData M) :
    ∃ (neighborhood : Set M), IsOpen neighborhood ∧ enclosure.region ⊆ neighborhood ∧
      ∃ (indices : Finset M) (patch : indices → ScalarAnalyticPatchLabel data),
        ∃ partition : SmoothPartitionOfUnity indices (𝓡∂ 3) M (closure neighborhood),
          (∀ i, tsupport (partition i) ⊆ (patch i).coordinates.domain) ∧
          (∀ i, HasCompactSupport (partition i)) ∧
          (∀ point ∈ neighborhood, ∑ i, partition i point = 1) ∧
          (∀ point ∈ neighborhood,
            ∑ i, mvfderiv (I := 𝓡∂ 3) (partition i) point = 0) ∧
          ∀ point, ∀ i, 0 ≤ partition i point :=
  JSPPenrose.exists_finite_analytic_partition_near_compact
    endChart data enclosure.region enclosure.isCompact

end EndEnclosure

end

end JSPPenrose
