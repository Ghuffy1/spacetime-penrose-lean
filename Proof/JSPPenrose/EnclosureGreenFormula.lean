module

public import JSPPenrose.EnclosureGreenPartition
public import JSPPenrose.IntrinsicPhysicalBoundaryGreen
public import JSPPenrose.OuterIntrinsicGreen
public import JSPPenrose.SurfacePartitionIntegral

/-!
The scalar divergence theorem on an actual compact end enclosure. A
finite adapted partition separates its physical, enclosing and interior
charts, and the derivative terms cancel on a neighborhood of the region.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {surface : ClosedSurface M} {endChart : AsymptoticEnd M}

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

namespace EndEnclosure

omit [T2Space M] in
theorem support_disjoint_surface_of_subset_interior
    (enclosure : EndEnclosure surface ((𝓡∂ 3).boundary M) endChart)
    {test : M → ℝ} (hsupport : tsupport test ⊆ _root_.interior enclosure.region) :
    Disjoint (tsupport test) surface.carrier := by
  apply Set.disjoint_left.mpr
  intro point hpoint hsurface
  have hfrontier : point ∈ frontier enclosure.region := by
    rwa [enclosure.frontier_eq]
  exact hfrontier.2 (hsupport hpoint)

end EndEnclosure

omit [T2Space M] in
theorem support_disjoint_boundary_of_interior_chart
    (chart : SmoothCoordinateChart M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    {test : M → ℝ} (hsupport : tsupport test ⊆ chart.chart.source) :
    Disjoint (tsupport test) ((𝓡∂ 3).boundary M) := by
  apply Set.disjoint_left.mpr
  intro point hpoint hboundary
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint point).mp
    (hinterior point (hsupport hpoint)) hboundary

namespace EnclosureGreenChart

theorem integral_scalarGreenIntegrand
    (enclosure : EndEnclosure surface ((𝓡∂ 3).boundary M) endChart)
    (data : SmoothInitialData M) (chart : EnclosureGreenChart enclosure data)
    (function test : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (htest : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ test)
    (hsupport : HasCompactSupport test) (hsource : tsupport test ⊆ chart.source) :
    (∫ point in enclosure.region, data.scalarGreenIntegrand function test point ∂data.volume) =
      (∫ point in surface.carrier, test point * mvfderiv (I := 𝓡∂ 3) function point
        (data.surfaceNormalExtension surface (enclosure.outwardNormal data) point)
          ∂data.surfaceAreaMeasure) +
      (∫ point in (𝓡∂ 3).boundary M,
        test point * data.originalBoundaryOutwardFluxDensity function point ∂data.surfaceAreaMeasure) := by
  cases chart with
  | physical center =>
      have hsourceChart : tsupport test ⊆ (extChartAt (𝓡∂ 3) center.val).source := by
        intro point hpoint
        simpa only [extChartAt_source] using (hsource hpoint).1
      have hregion : tsupport test ⊆ _root_.interior enclosure.region :=
        fun _ hpoint => (hsource hpoint).2
      obtain ⟨_, _, hidentity⟩ := BoundaryPoint.integral_scalarGreenIntegrand_boundary_on_compact
        center data endChart function test hfunction htest hsupport hsourceChart enclosure.isCompact
        (hregion.trans interior_subset)
      rw [data.integral_weighted_flux_eq_zero_of_disjoint_support test _
        (enclosure.support_disjoint_surface_of_subset_interior hregion), zero_add]
      exact hidentity
  | outer coordinateChart hinterior hside hnormal =>
      obtain ⟨_, _, hidentity⟩ :=
        coordinateChart.integral_scalarGreenIntegrand_on_enclosure_eq_surface_flux
          enclosure data hinterior hside hnormal function test hfunction htest hsupport hsource
      rw [data.integral_weighted_flux_eq_zero_of_disjoint_support test _
        (support_disjoint_boundary_of_interior_chart coordinateChart hinterior hsource), add_zero]
      exact hidentity
  | interior center hinterior =>
      have hsourceChart : tsupport test ⊆ (interiorSmoothCoordinateChart center).chart.source :=
        fun _ hpoint => (hsource hpoint).1
      have hregion : tsupport test ⊆ _root_.interior enclosure.region :=
        fun _ hpoint => (hsource hpoint).2
      have hchartInterior : ∀ point ∈ (interiorSmoothCoordinateChart center).chart.source,
          (𝓡∂ 3).IsInteriorPoint point :=
        fun point hpoint => interiorEuclideanChart_source_subset_interior center hpoint
      obtain ⟨_, hidentity⟩ :=
        (interiorSmoothCoordinateChart center).integral_scalarGreenIntegrand_on_compact_eq_zero
          data hchartInterior function test hfunction htest hsupport hsourceChart
          enclosure.isCompact (hregion.trans interior_subset)
      rw [data.integral_weighted_flux_eq_zero_of_disjoint_support test _
        (enclosure.support_disjoint_surface_of_subset_interior hregion),
        data.integral_weighted_flux_eq_zero_of_disjoint_support test _
          (support_disjoint_boundary_of_interior_chart
            (interiorSmoothCoordinateChart center) hchartInterior hsourceChart), zero_add]
      exact hidentity

end EnclosureGreenChart

namespace EndEnclosure

theorem integral_laplacian_eq_boundaryFlux
    (enclosure : EndEnclosure surface ((𝓡∂ 3).boundary M) endChart)
    (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    (∫ point in enclosure.region, data.laplacian function point ∂data.volume) =
      (∫ point in surface.carrier, mvfderiv (I := 𝓡∂ 3) function point
        (data.surfaceNormalExtension surface (enclosure.outwardNormal data) point)
          ∂data.surfaceAreaMeasure) +
      (∫ point in (𝓡∂ 3).boundary M,
        data.originalBoundaryOutwardFluxDensity function point ∂data.surfaceAreaMeasure) := by
  obtain ⟨neighborhood, hopen, hregion, indices, patch, partition,
    hsubordinate, hsupport, hsum, _, _⟩ := enclosure.exists_finite_green_partition_near_region data
  let outerFlux : M → ℝ := fun point => mvfderiv (I := 𝓡∂ 3) function point
    (data.surfaceNormalExtension surface (enclosure.outwardNormal data) point)
  have houterIntegrable : IntegrableOn outerFlux surface.carrier data.surfaceAreaMeasure :=
    data.closedSurface_normalDerivative_integrable surface (enclosure.outwardNormal data) function hfunction
  have hphysicalIntegrable := data.originalBoundaryOutwardFluxDensity_integrable function hfunction
  have houterCovered : surface.carrier ⊆ closure neighborhood :=
    fun point hpoint => subset_closure (hregion (enclosure.surface_subset hpoint))
  have hphysicalCovered : (𝓡∂ 3).boundary M ⊆ closure neighborhood :=
    fun point hpoint => subset_closure (hregion (enclosure.boundary_subset hpoint))
  have hlocal (i : indices) :
      (∫ point in enclosure.region,
        data.scalarGreenIntegrand function (partition i) point ∂data.volume) =
      (∫ point in surface.carrier, partition i point * outerFlux point ∂data.surfaceAreaMeasure) +
      (∫ point in (𝓡∂ 3).boundary M, partition i point *
        data.originalBoundaryOutwardFluxDensity function point ∂data.surfaceAreaMeasure) :=
    EnclosureGreenChart.integral_scalarGreenIntegrand enclosure data (patch i).chart
      function (partition i) hfunction
      (partition i).contMDiff (hsupport i)
      ((hsubordinate i).trans (patch i).domain_subset_source)
  calc
    _ = ∑ i, ∫ point in enclosure.region,
        data.scalarGreenIntegrand function (partition i) point ∂data.volume :=
      (data.sum_integral_scalarGreenIntegrand (fun i => (partition i : M → ℝ))
        (fun i => (partition i).contMDiff) function hfunction enclosure.isCompact hopen hregion hsum).symm
    _ = (∑ i, ∫ point in surface.carrier, partition i point * outerFlux point ∂data.surfaceAreaMeasure) +
        (∑ i, ∫ point in (𝓡∂ 3).boundary M, partition i point *
          data.originalBoundaryOutwardFluxDensity function point ∂data.surfaceAreaMeasure) := by
      simp_rw [hlocal]
      rw [Finset.sum_add_distrib]
    _ = _ := by
      rw [sum_partition_integral partition surface.isClosed.measurableSet houterCovered houterIntegrable,
        sum_partition_integral partition data.compact_boundary.isClosed.measurableSet
          hphysicalCovered hphysicalIntegrable]

end EndEnclosure

end

end JSPPenrose
