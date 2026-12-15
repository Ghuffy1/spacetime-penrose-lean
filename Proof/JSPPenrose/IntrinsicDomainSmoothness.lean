module

public import JSPPenrose.IntrinsicInteriorSmoothness
public import JSPPenrose.IntrinsicBoundaryNeighborhood
public import JSPPenrose.CoordinateRepresentativeNeighborhood
public import JSPPenrose.ContinuousRepresentativeGluing
public import JSPPenrose.LocalNormalizedScalarEquation

/-!
The actual interior and physical-boundary representatives of one intrinsic
variational solution agree on overlaps. They give a smooth representative
on its open domain with the homogeneous inward Neumann condition.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal

namespace JSPPenrose.ManifoldMixedGraph

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance domainSmoothnessMeasurableSpace : MeasurableSpace M := borel M
local instance domainSmoothnessBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_smooth_representative_on_open_domain
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (hopen : IsOpen domain) (endChart : AsymptoticEnd M)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerPositive : ∀ point, 0 < regularizer point)
    (function : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      IntrinsicH1.dirichletForm data hcompact function test =
        inner ℝ (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
          hdrift.continuous hregularizer.continuous hforcing.continuous hlift function)
          (IntrinsicH1.valueMap data hcompact test)) :
    ∃ representative : M → ℝ,
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ representative domain ∧
      representative =ᵐ[data.volume.restrict domain] (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∧
      ∀ point : BoundaryPoint M, point.val ∈ domain →
        mvfderiv (I := 𝓡∂ 3) representative point.val (data.boundaryUnitNormal.value point) = 0 := by
  classical
  letI : SecondCountableTopology M := endChart.secondCountableTopology
  letI : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  let value : M → ℝ := IntrinsicH1.valueMap data hcompact function
  have hlocal (point : M) (hpoint : point ∈ domain) :
      ∃ neighborhood : Set M, IsOpen neighborhood ∧ point ∈ neighborhood ∧ neighborhood ⊆ domain ∧
        ∃ representative : M → ℝ, ContinuousOn representative neighborhood ∧
          representative =ᵐ[data.volume.restrict neighborhood] value ∧
          ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ representative neighborhood := by
    by_cases hinterior : (𝓡∂ 3).IsInteriorPoint point
    · let chart := interiorSmoothCoordinateChart point
      let base := chart.chart point
      obtain ⟨radius, hradius, htarget, hinside, localGraph, _hgraph, _hgraphValue,
          representative, hsmooth, hvalue, _hpartials⟩ :=
        IntrinsicLocalPDE.exists_interior_smooth_representative_of_variational_equation
          data hopen hcompact point hpoint hinterior drift regularizer forcing lift
          hdrift hregularizer hforcing hlift (fun point _ => (hregularizerPositive point).ne')
          function hequation
      have hsmall : radius / 256 ≤ radius := by linarith
      have hpointSource : point ∈ chart.chart.source :=
        mem_interiorSmoothCoordinateChart_source hinterior
      obtain ⟨neighborhood, hneighborhood, hmember, hsubset, hlocalSmooth, hcontinuous, hequal⟩ :=
        chart.exists_intrinsic_neighborhood_of_coordinate_representative data
          (fun point hpoint => interiorEuclideanChart_source_subset_interior _ hpoint)
          isOpen_ball (fun coordinate hcoordinate =>
            hinside coordinate (closedBall_subset_closedBall hsmall (ball_subset_closedBall hcoordinate)))
          hpointSource (mem_ball_self (by positivity : 0 < radius / 256))
          ∞ le_rfl value representative hsmooth hvalue
      exact ⟨neighborhood, hneighborhood, hmember, hsubset,
        representative ∘ chart.chart, hcontinuous, hequal, hlocalSmooth⟩
    · let boundaryPoint : BoundaryPoint M :=
        ⟨point, (𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint point |>.mpr hinterior⟩
      obtain ⟨neighborhood, hneighborhood, hmember, hsubset, representative,
          hlocalSmooth, hcontinuous, hequal, _hnormal, _hliftNormal⟩ :=
        IntrinsicBoundaryPDE.exists_smooth_intrinsic_neumann_neighborhood_at_boundary_point
          data hcompact hopen boundaryPoint hpoint endChart drift regularizer forcing lift
          hdrift hregularizer hforcing hlift hregularizerPositive function hequation
      exact ⟨neighborhood, hneighborhood, hmember, hsubset,
        representative, hcontinuous, hequal, hlocalSmooth⟩
  obtain ⟨representative, hcontinuous, hequal, hunique⟩ :=
    ContinuousRepresentativeGluing.exists_continuous_representative_of_open_local_representatives
      domain value (fun point hpoint => by
        obtain ⟨neighborhood, hneighborhood, hmember, hsubset, localRepresentative,
          hlocalContinuous, hlocalEqual, _hsmooth⟩ := hlocal point hpoint
        exact ⟨neighborhood, hneighborhood, hmember, hsubset,
          localRepresentative, hlocalContinuous, hlocalEqual⟩)
  have hsmooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ representative domain := by
    intro point hpoint
    obtain ⟨neighborhood, hneighborhood, hmember, hsubset, localRepresentative,
      hlocalContinuous, hlocalEqual, hlocalSmooth⟩ := hlocal point hpoint
    have hmatch := hunique neighborhood hneighborhood hsubset localRepresentative hlocalContinuous hlocalEqual
    have hlocalAt := hlocalSmooth.contMDiffAt (hneighborhood.mem_nhds hmember)
    exact (hlocalAt.congr_of_eventuallyEq
      (Filter.mem_of_superset (hneighborhood.mem_nhds hmember) hmatch)).contMDiffWithinAt
  refine ⟨representative, hsmooth, hequal, ?_⟩
  intro point hpoint
  obtain ⟨neighborhood, hneighborhood, hmember, hsubset, localRepresentative,
      _hlocalSmooth, hlocalContinuous, hlocalEqual, hnormal, _hliftNormal⟩ :=
    IntrinsicBoundaryPDE.exists_smooth_intrinsic_neumann_neighborhood_at_boundary_point
      data hcompact hopen point hpoint endChart drift regularizer forcing lift
      hdrift hregularizer hforcing hlift hregularizerPositive function hequation
  have hmatch := hunique neighborhood hneighborhood hsubset localRepresentative hlocalContinuous hlocalEqual
  have heventually : representative =ᶠ[𝓝 point.val] localRepresentative :=
    Filter.mem_of_superset (hneighborhood.mem_nhds hmember) hmatch
  rw [mvfderiv_eq_of_eventuallyEq heventually]
  exact hnormal

end JSPPenrose.ManifoldMixedGraph
