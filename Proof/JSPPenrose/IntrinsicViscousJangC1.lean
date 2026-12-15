module

public import JSPPenrose.CoordinateViscousJangC1
public import JSPPenrose.CoordinateViscousSourceBound
public import JSPPenrose.IntrinsicViscousJangNeighborhood
public import JSPPenrose.CoordinateRepresentativeNeighborhood

/-!
The intrinsic weak solution itself has a C1 representative near every
interior point. The same completed graph supplies its coordinate
equation, bounded forcing, and the final intrinsic AE identity.
-/

@[expose] public section

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity NonlinearEvans

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance viscousC1MeasurableSpace : MeasurableSpace M := borel M
local instance viscousC1BorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_interior_viscous_jang_C1_representative
    {domain : Set M} (data : SmoothInitialData M) (hopen : IsOpen domain)
    (hcompact : IsCompact (closure domain))
    (center : M) (hcenter : center ∈ domain) (hinterior : (𝓡∂ 3).IsInteriorPoint center)
    (viscosity parameter : ℝ) (hviscosity : 0 < viscosity)
    (function : IntrinsicH1 data domain hcompact)
    (valueBound : ℝ) (hvalueBound : 0 ≤ valueBound)
    (hvalue : ∀ᵐ point ∂data.volume, |valueMap data hcompact function point| ≤ valueBound)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      jangFluxFunctional data hcompact function test + viscosity * dirichletForm data hcompact function test +
        parameter * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
          -inner ℝ (jangTensorSource data hcompact function) (valueMap data hcompact test)) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ center ∈ neighborhood ∧ neighborhood ⊆ domain ∧
      ∃ representative : M → ℝ,
        ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 representative neighborhood ∧
        ContinuousOn representative neighborhood ∧
        representative =ᵐ[data.volume.restrict neighborhood] valueMap data hcompact function := by
  let chart := interiorSmoothCoordinateChart center
  obtain ⟨radius, hradius, htarget, hinside, graph, hgraph, hgraphValue, forcing, hforcing, hlocal⟩ :=
    exists_interior_viscous_jang_neighborhood data hopen hcompact center hcenter hinterior
      viscosity parameter function hequation
  have hchartInterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point :=
    fun point hpoint => interiorEuclideanChart_source_subset_interior center hpoint
  obtain ⟨sourceBound, hsourceBound, hsource⟩ :=
    chart.exists_coordinate_viscous_source_bound data hchartInterior hcompact
      (chart.chart center) radius htarget function parameter valueBound hvalueBound hvalue forcing hforcing
  have hgradient : (coordinateGradientMap (ball (chart.chart center) radius) graph : SpatialPoint → SpatialPoint)
      =ᵐ[volume.restrict (ball (chart.chart center) radius)]
        vectorOfClasses (fun index => graph index.succ) :=
    Filter.EventuallyEq.trans (coordinateGradientMap_ae _ _)
      (vectorOfClasses_ae (fun index => graph index.succ)).symm
  have hequationCoordinates (test : SpatialPoint → ℝ)
      (htest : IsTestFn (ball (chart.chart center) radius) test) :
      (∫ point in ball (chart.chart center) radius, inner ℝ
        (chart.jangCoordinateFlux data viscosity point
          (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) =
        ∫ point in ball (chart.chart center) radius, forcing point * test point := by
    refine (integral_congr_ae ?_).trans (hlocal test htest)
    filter_upwards [hgradient] with point hpoint
    rw [hpoint]
  obtain ⟨localRadius, hlocalRadius, hsubset, localRepresentative, hC1, hlocalValue, _, _⟩ :=
    chart.exists_local_C1_jang_representative data (chart.chart center) radius (radius / 2)
      (half_pos hradius) (by linarith) htarget viscosity hviscosity graph hgraph forcing
      sourceBound hsourceBound hsource hequationCoordinates (chart.chart center)
      (mem_ball_self (half_pos hradius))
  have hcoordinateValue : localRepresentative =ᵐ[volume.restrict (ball (chart.chart center) localRadius)]
      (valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm :=
    Filter.EventuallyEq.trans hlocalValue (ae_restrict_of_ae_restrict_of_subset hsubset hgraphValue)
  obtain ⟨neighborhood, hneighborhood, hmember, hdomain, hsmooth, hcontinuous, hequal⟩ :=
    chart.exists_intrinsic_neighborhood_of_coordinate_representative data hchartInterior isOpen_ball
      (fun point hpoint => hinside point (ball_subset_closedBall (hsubset hpoint)))
      (mem_interiorSmoothCoordinateChart_source hinterior) (mem_ball_self hlocalRadius)
      1 (by simp) (valueMap data hcompact function) localRepresentative hC1 hcoordinateValue
  exact ⟨neighborhood, hneighborhood, hmember, hdomain, localRepresentative ∘ chart.chart,
    hsmooth, hcontinuous, hequal⟩

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
