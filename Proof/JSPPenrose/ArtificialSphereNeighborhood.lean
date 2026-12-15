module

public import JSPPenrose.ArtificialSphereClassicalSolution
public import JSPPenrose.CoordinateRepresentativeNeighborhood
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
The sphere chart represents the actual truncation by a half-space. Its
domain-side identity also identifies the closure and frontier. Local C2
representatives therefore pull back to manifold neighborhoods covering
the closed artificial boundary, with their intrinsic value and equation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance sphereNeighborhoodMeasurableSpace : MeasurableSpace M := borel M
local instance sphereNeighborhoodBorelSpace : BorelSpace M := ⟨rfl⟩

theorem sphere_chart_closure_iff
    (chart : SmoothCoordinateChart M) (domain : Set M)
    (hside : ∀ point ∈ chart.chart.source, point ∈ domain ↔ 0 < chart.chart point 0)
    {point : M} (hpoint : point ∈ chart.chart.source) :
    point ∈ closure domain ↔ 0 ≤ chart.chart point 0 := by
  have himage : chart.chart.IsImage domain (upperHalfSpace (0 : SpatialIndex)) :=
    fun _ hmember => (hside _ hmember).symm
  have hclosure := himage.closure hpoint
  have hclosed : chart.chart point ∈ closure (upperHalfSpace (0 : SpatialIndex)) ↔
      0 ≤ chart.chart point 0 := by
    simp only [upperHalfSpace, closure_open_halfSpace, mem_setOf_eq]
  exact hclosure.symm.trans hclosed

theorem sphere_chart_frontier_iff
    (chart : SmoothCoordinateChart M) (domain : Set M) (hopen : IsOpen domain)
    (hside : ∀ point ∈ chart.chart.source, point ∈ domain ↔ 0 < chart.chart point 0)
    {point : M} (hpoint : point ∈ chart.chart.source) :
    point ∈ frontier domain ↔ chart.chart point 0 = 0 := by
  rw [frontier, hopen.interior_eq, mem_diff]
  rw [sphere_chart_closure_iff chart domain hside hpoint, hside point hpoint]
  constructor
  · rintro ⟨hnonnegative, hpositive⟩
    exact le_antisymm (le_of_not_gt hpositive) hnonnegative
  · intro hzero
    exact ⟨hzero.ge, by rw [hzero]; exact lt_irrefl _⟩

theorem pullback_relative_C2_of_sphere_chart
    (chart : SmoothCoordinateChart M)
    (domain : Set M)
    (hside : ∀ point ∈ chart.chart.source, point ∈ domain ↔ 0 < chart.chart point 0)
    (radius : ℝ) (representative : SpatialPoint → ℝ)
    (hC2 : ContDiffOn ℝ 2 representative (closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0)) :
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (representative ∘ chart.chart)
      (chart.representativeNeighborhood (ball (0 : SpatialPoint) radius) ∩ closure domain) := by
  let neighborhood := chart.representativeNeighborhood (ball (0 : SpatialPoint) radius)
  have hmaps : MapsTo chart.chart (neighborhood ∩ closure domain)
      (closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0) := by
    intro point hpoint
    exact ⟨ball_subset_closedBall hpoint.1.2,
      (sphere_chart_closure_iff chart domain hside hpoint.1.1).mp hpoint.2⟩
  intro point hpoint
  exact (hC2 _ (hmaps hpoint)).comp_contMDiffWithinAt
    (((chart.chart_smooth point hpoint.1.1).of_le (by norm_num)).mono
      (fun _ hp => hp.1.1)) hmaps

theorem sphere_representative_intrinsic_neighborhood
    (data : SmoothInitialData M) (chart : SmoothCoordinateChart M)
    (domain : Set M) (hopen : IsOpen domain)
    (hside : ∀ point ∈ chart.chart.source, point ∈ domain ↔ 0 < chart.chart point 0)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (center : M) (hcenter : center ∈ chart.chart.source) (hcenterZero : chart.chart center = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius ≤ outerRadius)
    (value : M → ℝ) (representative : SpatialPoint → ℝ)
    (hC2 : ContDiffOn ℝ 2 representative (closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0))
    (hvalue : representative =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius)]
      value ∘ chart.chart.symm)
    (hzero : ∀ point ∈ closedBall (0 : SpatialPoint) radius, point 0 = 0 → representative point = 0) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ center ∈ neighborhood ∧
      neighborhood ⊆ chart.chart.source ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (representative ∘ chart.chart) (neighborhood ∩ closure domain) ∧
      ContinuousOn (representative ∘ chart.chart) (neighborhood ∩ closure domain) ∧
      (representative ∘ chart.chart =ᵐ[data.volume.restrict (neighborhood ∩ domain)] value) ∧
      (∀ point ∈ neighborhood ∩ frontier domain, representative (chart.chart point) = 0) ∧
      ∀ point ∈ neighborhood ∩ domain,
        chart.chart point ∈ openUpperHalfBall 0 (0 : SpatialPoint) radius := by
  let neighborhood := chart.representativeNeighborhood (ball (0 : SpatialPoint) radius)
  have hopenNeighborhood : IsOpen neighborhood := chart.isOpen_representativeNeighborhood isOpen_ball
  have hcenterNeighborhood : center ∈ neighborhood := by
    refine ⟨hcenter, ?_⟩
    change chart.chart center ∈ ball (0 : SpatialPoint) radius
    rw [hcenterZero]
    exact mem_ball_self hradius
  have hrelative := pullback_relative_C2_of_sphere_chart chart domain hside radius representative hC2
  have hregionEq : chart.representativeNeighborhood
      (openUpperHalfBall 0 (0 : SpatialPoint) radius) = neighborhood ∩ domain := by
    ext point
    constructor
    · rintro ⟨hsource, hball, hpositive⟩
      exact ⟨⟨hsource, hball⟩, (hside point hsource).mpr hpositive⟩
    · rintro ⟨⟨hsource, hball⟩, hdomain⟩
      exact ⟨hsource, hball, (hside point hsource).mp hdomain⟩
  have hae : representative ∘ chart.chart
      =ᵐ[data.volume.restrict (neighborhood ∩ domain)] value := by
    rw [← hregionEq]
    exact chart.representative_ae_on_intrinsic_neighborhood data hinterior
      (isOpen_openUpperHalfBall 0 0 radius) value representative
      (ae_restrict_of_ae_restrict_of_subset
        (inter_subset_inter_left _ (ball_subset_ball hradii)) hvalue)
  refine ⟨neighborhood, hopenNeighborhood, hcenterNeighborhood,
    inter_subset_left, hrelative, hrelative.continuousOn, hae, ?_, ?_⟩
  · intro point hpoint
    exact hzero (chart.chart point) (ball_subset_closedBall hpoint.1.2)
      ((sphere_chart_frontier_iff chart domain hopen hside hpoint.1.1).mp hpoint.2)
  · intro point hpoint
    exact ⟨hpoint.1.2, (hside point hpoint.1.1).mp hpoint.2⟩

theorem exists_sphere_classical_intrinsic_neighborhood
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (radius : ℝ) (hlarge : endChart.radius < radius)
    (center : SpatialPoint) (hcenter : ‖center‖ = radius)
    (hcompact : IsCompact (closure (interior ((endChart.outerTail radius)ᶜ))))
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerNonzero : ∀ point, regularizer point ≠ 0) :
    let totalForcing := fun point => forcing point + data.laplacian lift point
    let htotalForcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ totalForcing :=
      hforcing.add (fun point => data.laplacian_smoothAt (hlift.contMDiffAt (x := point)))
    let domain := interior ((endChart.outerTail radius)ᶜ)
    ∃ neighborhood : Set M, IsOpen neighborhood ∧
      endChart.chart.symm center ∈ neighborhood ∧
      ∀ function : IntrinsicH1 data domain hcompact,
        (∀ test : IntrinsicH1 data domain hcompact,
          IntrinsicH1.dirichletForm data hcompact function test =
            inner ℝ (IntrinsicH1.regularizedSource data hcompact drift regularizer totalForcing lift
              hdrift.continuous hregularizer.continuous htotalForcing.continuous hlift function)
              (IntrinsicH1.valueMap data hcompact test)) →
        ∃ representative : M → ℝ,
          ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 representative (neighborhood ∩ closure domain) ∧
          ContinuousOn representative (neighborhood ∩ closure domain) ∧
          (representative =ᵐ[data.volume.restrict (neighborhood ∩ domain)]
            (IntrinsicH1.valueMap data hcompact function : M → ℝ)) ∧
          (∀ point ∈ neighborhood ∩ frontier domain, representative point = 0) ∧
          (∀ point ∈ neighborhood ∩ domain,
            -data.laplacian (fun other => representative other + lift other) point =
              data.regularizedLaplacianSource (fun other => representative other + lift other)
                drift regularizer forcing point) ∧
          ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (fun other => representative other + lift other)
            (neighborhood ∩ closure domain) ∧
          ∀ point ∈ neighborhood ∩ frontier domain,
            representative point + lift point = lift point := by
  dsimp only
  let totalForcing := fun point => forcing point + data.laplacian lift point
  have htotalForcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ totalForcing :=
    hforcing.add (fun point => data.laplacian_smoothAt (hlift.contMDiffAt (x := point)))
  let domain := interior ((endChart.outerTail radius)ᶜ)
  obtain ⟨chart, outerRadius, houterRadius, hcenterSource, hcenterZero, htarget,
      hchartSource, hside, localGraph, hgraph, hgraphValue, operator, hoperator,
      hprincipal, htransport, hzeroth, hsolutionData⟩ :=
    exists_sphere_lifted_classical_data data endChart radius hlarge center hcenter hcompact
      drift regularizer forcing lift hdrift hregularizer hforcing hlift hregularizerNonzero
  let neighborhood := chart.representativeNeighborhood (ball (0 : SpatialPoint) (outerRadius / 80))
  have hopen : IsOpen neighborhood := chart.isOpen_representativeNeighborhood isOpen_ball
  have hcenterNeighborhood : endChart.chart.symm center ∈ neighborhood := by
    refine ⟨hcenterSource, ?_⟩
    change chart.chart (endChart.chart.symm center) ∈ ball (0 : SpatialPoint) (outerRadius / 80)
    rw [hcenterZero]
    exact mem_ball_self (by linarith)
  have hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point :=
    fun _ hp => endChart.source_subset_interior (hchartSource hp)
  have hregionEq : chart.representativeNeighborhood
      (openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 80)) = neighborhood ∩ domain := by
    ext point
    constructor
    · rintro ⟨hs, hb, hn⟩
      exact ⟨⟨hs, hb⟩, (hside point hs).mpr hn⟩
    · rintro ⟨⟨hs, hb⟩, hd⟩
      exact ⟨hs, hb, (hside point hs).mp hd⟩
  refine ⟨neighborhood, hopen, hcenterNeighborhood, ?_⟩
  intro function hequation
  obtain ⟨extension, extendedSource, hsolution, hextensionValue, hsourceFormula,
      coordinateRepresentative, hcontinuous, hvalue, hrepresentative,
      hC2, hzero, hlocalEquation, htrace, hgluedEquation⟩ := hsolutionData function hequation
  let representative := coordinateRepresentative ∘ chart.chart
  have hrelative : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 representative (neighborhood ∩ closure domain) :=
    pullback_relative_C2_of_sphere_chart chart domain hside (outerRadius / 80) coordinateRepresentative hC2
  have hvalueIntrinsic : representative =ᵐ[data.volume.restrict (neighborhood ∩ domain)]
      (IntrinsicH1.valueMap data hcompact function : M → ℝ) := by
    rw [← hregionEq]
    exact chart.representative_ae_on_intrinsic_neighborhood data hinterior
      (isOpen_openUpperHalfBall 0 0 (outerRadius / 80)) _ coordinateRepresentative
      (ae_restrict_of_ae_restrict_of_subset
        (inter_subset_inter_left _ (ball_subset_ball (by linarith))) hvalue)
  have hface : ∀ point ∈ neighborhood ∩ frontier domain, representative point = 0 := by
    intro point hpoint
    exact hzero (chart.chart point) (ball_subset_closedBall hpoint.1.2)
      ((sphere_chart_frontier_iff chart domain isOpen_interior hside hpoint.1.1).mp hpoint.2)
  refine ⟨representative, hrelative, hrelative.continuousOn, hvalueIntrinsic, hface,
    ?_, hrelative.add ((hlift.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).contMDiffOn), ?_⟩
  · intro point hpoint
    have hcoordinate : chart.chart point ∈ openUpperHalfBall 0 (0 : SpatialPoint) (outerRadius / 80) :=
      ⟨hpoint.1.2, (hside point hpoint.1.1).mp hpoint.2⟩
    have hpde := (hlocalEquation (chart.chart point) hcoordinate).2.2
    rwa [chart.chart.left_inv hpoint.1.1] at hpde
  · intro point hpoint
    rw [hface point hpoint, zero_add]

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
