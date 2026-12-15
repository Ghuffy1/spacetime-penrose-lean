module

public import JSPPenrose.AdaptedSurfaceNormal
public import JSPPenrose.EnclosureLocalization
public import JSPPenrose.BoundaryChart
public import JSPPenrose.InteriorEllipticChart
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Compactness.LocallyCompact

/-!
A finite smooth partition near a compact end enclosure, subordinate to
physical boundary charts, inward outer-surface charts, and interior charts.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {surface : ClosedSurface M} {endChart : AsymptoticEnd M}

local instance : LocallyCompactSpace (EuclideanHalfSpace 3) := by
  change LocallyCompactSpace {point : EuclideanSpace ℝ (Fin 3) // 0 ≤ point 0}
  exact (isClosed_le continuous_const
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).locallyCompactSpace

inductive EnclosureGreenChart
    (enclosure : EndEnclosure surface ((𝓡∂ 3).boundary M) endChart)
    (data : SmoothInitialData M) where
  | physical (center : BoundaryPoint M)
  | outer (chart : SmoothCoordinateChart M)
      (source_interior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
      (region_side : ∀ point ∈ chart.chart.source,
        point ∈ enclosure.region ↔ 0 ≤ chart.chart point 0)
      (outward_normal : ∀ point : surface.carrier, (point : M) ∈ chart.chart.source →
        (enclosure.outwardNormal data).value point =
          -data.unitGradient chart.normalCoordinate (point : M))
  | interior (center : M) (isInterior : (𝓡∂ 3).IsInteriorPoint center)

namespace EnclosureGreenChart

variable {enclosure : EndEnclosure surface ((𝓡∂ 3).boundary M) endChart}
  {data : SmoothInitialData M}

def source (chart : EnclosureGreenChart enclosure data) : Set M :=
  match chart with
  | .physical center =>
      (chartAt (EuclideanHalfSpace 3) center.val).source ∩ _root_.interior enclosure.region
  | .outer chart _ _ _ => chart.chart.source
  | .interior center _ =>
      (interiorSmoothCoordinateChart center).chart.source ∩ _root_.interior enclosure.region

theorem isOpen_source (chart : EnclosureGreenChart enclosure data) : IsOpen chart.source := by
  cases chart with
  | physical center =>
      exact (chartAt (EuclideanHalfSpace 3) center.val).open_source.inter isOpen_interior
  | outer chart _ _ _ => exact chart.chart.open_source
  | interior center _ => exact (interiorSmoothCoordinateChart center).chart.open_source.inter isOpen_interior

end EnclosureGreenChart

structure EnclosureGreenPatch
    (enclosure : EndEnclosure surface ((𝓡∂ 3).boundary M) endChart)
    (data : SmoothInitialData M) where
  chart : EnclosureGreenChart enclosure data
  domain : Set M
  domain_open : IsOpen domain
  compact_closure : IsCompact (closure domain)
  closure_subset_source : closure domain ⊆ chart.source

namespace EnclosureGreenPatch

variable {enclosure : EndEnclosure surface ((𝓡∂ 3).boundary M) endChart}
  {data : SmoothInitialData M}

theorem domain_subset_source (patch : EnclosureGreenPatch enclosure data) :
    patch.domain ⊆ patch.chart.source :=
  subset_closure.trans patch.closure_subset_source

theorem exists_containing_of_mem_source (chart : EnclosureGreenChart enclosure data)
    {point : M} (hpoint : point ∈ chart.source) :
    ∃ patch : EnclosureGreenPatch enclosure data, point ∈ patch.domain := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 3) M
  obtain ⟨compact, hcompact, hpointInside, hcompactSource⟩ :=
    exists_compact_subset chart.isOpen_source hpoint
  have hclosure : closure (interior compact) ⊆ compact :=
    hcompact.isClosed.closure_subset_iff.mpr interior_subset
  exact ⟨{
    chart := chart
    domain := interior compact
    domain_open := isOpen_interior
    compact_closure := hcompact.of_isClosed_subset isClosed_closure hclosure
    closure_subset_source := hclosure.trans hcompactSource
  }, hpointInside⟩

end EnclosureGreenPatch

namespace EndEnclosure

theorem exists_greenPatch_containing
    (enclosure : EndEnclosure surface ((𝓡∂ 3).boundary M) endChart)
    (data : SmoothInitialData M) {point : M} (hpoint : point ∈ enclosure.region) :
    ∃ patch : EnclosureGreenPatch enclosure data, point ∈ patch.domain := by
  classical
  by_cases hphysical : point ∈ (𝓡∂ 3).boundary M
  · apply EnclosureGreenPatch.exists_containing_of_mem_source
      (EnclosureGreenChart.physical (⟨point, hphysical⟩ : BoundaryPoint M))
    exact ⟨mem_chart_source (EuclideanHalfSpace 3) point,
      enclosure.physicalBoundary_subset_interior hphysical⟩
  · have hinterior : (𝓡∂ 3).IsInteriorPoint point :=
      ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint point).mpr hphysical
    by_cases houter : point ∈ surface.carrier
    · have hfrontier : frontier enclosure.region = range surface.embedded.map := by
        simpa only [surface.range_embedded] using enclosure.frontier_eq
      obtain ⟨chart, hsource, _hzero, hsourceInterior, hside, _hinside, _hboundary, hnormal⟩ :=
        surface.embedded.exists_inward_smoothCoordinateChart_with_normal data enclosure.region
          enclosure.regular hfrontier enclosure.isInterior (⟨point, houter⟩ : surface.carrier)
      have hnormal' : ∀ other : surface.carrier, (other : M) ∈ chart.chart.source →
          (enclosure.outwardNormal data).value other =
            -data.unitGradient chart.normalCoordinate (other : M) := hnormal
      exact EnclosureGreenPatch.exists_containing_of_mem_source
        (EnclosureGreenChart.outer chart hsourceInterior hside hnormal') hsource
    · have hpointInside : point ∈ interior enclosure.region :=
        (mem_interior_iff_notMem_frontier hpoint).mpr
          (fun hfrontier => houter (enclosure.frontier_subset hfrontier))
      apply EnclosureGreenPatch.exists_containing_of_mem_source
        (EnclosureGreenChart.interior point hinterior)
      exact ⟨mem_interiorSmoothCoordinateChart_source hinterior, hpointInside⟩

theorem exists_finite_green_partition_near_region
    (enclosure : EndEnclosure surface ((𝓡∂ 3).boundary M) endChart)
    (data : SmoothInitialData M) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ enclosure.region ⊆ neighborhood ∧
      ∃ (indices : Finset enclosure.region) (patch : indices → EnclosureGreenPatch enclosure data),
        ∃ partition : SmoothPartitionOfUnity indices (𝓡∂ 3) M (closure neighborhood),
          (∀ i, tsupport (partition i) ⊆ (patch i).domain) ∧
          (∀ i, HasCompactSupport (partition i)) ∧
          (∀ point ∈ neighborhood, ∑ i, partition i point = 1) ∧
          (∀ point ∈ neighborhood,
            ∑ i, mvfderiv (I := 𝓡∂ 3) (partition i) point = 0) ∧
          ∀ point, ∀ i, 0 ≤ partition i point := by
  classical
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 3) M
  letI : SigmaCompactSpace M := endChart.sigmaCompactSpace
  choose patch hpatch using fun point : enclosure.region =>
    enclosure.exists_greenPatch_containing data point.property
  have hcover : enclosure.region ⊆ ⋃ point : enclosure.region, (patch point).domain := by
    intro point hpoint
    exact mem_iUnion.mpr ⟨⟨point, hpoint⟩, hpatch ⟨point, hpoint⟩⟩
  obtain ⟨indices, hindices⟩ := enclosure.isCompact.elim_finite_subcover
    (fun point : enclosure.region => (patch point).domain)
    (fun point => (patch point).domain_open) hcover
  let selected (i : indices) : EnclosureGreenPatch enclosure data := patch i.val
  have hselected : enclosure.region ⊆ ⋃ i : indices, (selected i).domain := by
    intro point hpoint
    obtain ⟨center, hcenter, hcovered⟩ := mem_iUnion₂.mp (hindices hpoint)
    exact mem_iUnion.mpr ⟨⟨center, hcenter⟩, hcovered⟩
  have hselectedOpen : IsOpen (⋃ i : indices, (selected i).domain) :=
    isOpen_iUnion (fun i => (selected i).domain_open)
  obtain ⟨larger, hlarger, hregionInside, hlargerCovered⟩ :=
    exists_compact_between enclosure.isCompact hselectedOpen hselected
  let neighborhood := interior larger
  have hclosure : closure neighborhood ⊆ larger :=
    hlarger.isClosed.closure_subset_iff.mpr interior_subset
  have hclosureCovered : closure neighborhood ⊆ ⋃ i : indices, (selected i).domain :=
    hclosure.trans hlargerCovered
  obtain ⟨partition, hsubordinate⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓡∂ 3) isClosed_closure (fun i : indices => (selected i).domain)
    (fun i => (selected i).domain_open) hclosureCovered
  have hsum (point : M) (hpoint : point ∈ neighborhood) : ∑ i, partition i point = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using partition.sum_eq_one (subset_closure hpoint)
  refine ⟨neighborhood, isOpen_interior, hregionInside, indices, selected, partition,
    hsubordinate, ?_, hsum, ?_, ?_⟩
  · intro i
    exact (selected i).compact_closure.of_isClosed_subset (isClosed_tsupport _)
      ((hsubordinate i).trans subset_closure)
  · intro point hpoint
    have hgerm : (fun other => ∑ i, partition i other) =ᶠ[𝓝 point]
        (fun _ => (1 : ℝ)) := by
      filter_upwards [isOpen_interior.mem_nhds hpoint] with other hother
      exact hsum other hother
    have hderivative := mvfderiv_eq_of_eventuallyEq hgerm
    rw [mvfderiv_finset_sum Finset.univ (fun i => (partition i : M → ℝ)) point
      (fun i _ => (partition i).contMDiff), mvfderiv_const] at hderivative
    exact hderivative
  · intro point i
    exact partition.nonneg i point

end EndEnclosure

end

end JSPPenrose
