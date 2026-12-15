module

public import SelectedConormalEquation

/-! The selected classical representative satisfies the signed weak equation in its ordinary coordinate derivatives. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ConormalBoundaryPatch

noncomputable section
open Bundle Filter Manifold MeasureTheory Metric Set
open NeumannReflection ManifoldMixedGraph EllipticPdes.Sobolev EllipticPdes.Embedding
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance selectedClassicalMeasurableSpace : MeasurableSpace M := borel M
local instance selectedClassicalBorelSpace : BorelSpace M := ⟨rfl⟩

/-- On every sufficiently small upper half ball, use the ordinary derivatives of the specified C¹ representative in the original equation. -/
theorem original_selected_C1_equation_on_all_small_balls (patch : ConormalBoundaryPatch M)
    {data : SmoothInitialData M} {endChart : AsymptoticEnd M}
    {domain : Set M} {hcompact : IsCompact (closure domain)}
    {tensor : IntrinsicTensorField M} {weight source : M → ℝ}
    {field : SpatialVectorField M} {load : M → ℝ}
    (choice : ProfileSecondChoice data endChart domain hcompact tensor weight source field load)
    (hopen : IsOpen domain) (hcenter : patch.center.val ∈ domain)
    (hsource : ContinuousOn source domain)
    (hfield : ∀ point ∈ domain, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (field other)) point)
    (Z : M → ℝ) (hsmooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 Z domain)
    (hZ : (IntrinsicH1.valueMap data hcompact choice.solution : M → ℝ)
      =ᵐ[data.volume.restrict domain] Z) :
    ∃ r₀ > (0 : ℝ), r₀ < patch.radius ∧ ∀ radius, 0 < radius → radius ≤ r₀ →
    (∀ point ∈ closedBall patch.base radius ∩ range (𝓡∂ 3), patch.coordinates.parametrization point ∈ domain) ∧
    MemLp (patch.weightedSource data source) 2
      (volume.restrict (openUpperHalfBall 0 patch.base radius)) ∧
    ∀ test : SpatialPoint → ℝ, IsTest (ball patch.base radius) test →
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        ∫ point in openUpperHalfBall 0 patch.base radius,
          patch.weightedPrincipal data tensor weight point row column *
            partialD row (Z ∘ patch.coordinates.parametrization) point * partialD column test point) +
      (∫ point in openUpperHalfBall 0 patch.base radius,
        inner ℝ (patch.weightedDrift data field point) (gradient test point)) =
      -(∫ point in openUpperHalfBall 0 patch.base radius,
        patch.weightedSource data source point * test point) -
      (∫ coordinate : Fin 2 → ℝ,
        test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
          patch.weightedBoundaryLoad data load
            (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate)) := by
  obtain ⟨r₀, hr₀, h₀patch, hgraphs⟩ :=
    patch.original_selected_graphs_on_all_small_balls choice hopen hcenter hsource hfield Z hZ
  refine ⟨r₀, hr₀, h₀patch, ?_⟩
  intro radius hr hsmall
  obtain ⟨hinside, graph, hW, hval, hsrc, heq⟩ := hgraphs radius hr hsmall
  refine ⟨hinside, hsrc, ?_⟩
  let P := openUpperHalfBall (0 : SpatialIndex) patch.base radius
  have hregular : ContDiffOn ℝ 1 (Z ∘ patch.coordinates.parametrization) P := by
    intro y hy
    have hin : y ∈ patch.interiorCoordinateChart.chart.target :=
      patch.mem_interiorCoordinateChart_target (hsmall.trans h₀patch.le)
        ⟨ball_subset_closedBall hy.1, hy.2⟩
    have hdom : patch.coordinates.parametrization y ∈ domain := by
      apply hinside
      refine ⟨ball_subset_closedBall hy.1, ?_⟩
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact (show (0 : ℝ) < y 0 from hy.2).le
    have hz := (hsmooth _ hdom).contMDiffAt (hopen.mem_nhds hdom)
    have hparam := (patch.interiorCoordinateChart.inverse_smooth y hin).contMDiffAt
      (patch.interiorCoordinateChart.chart.open_target.mem_nhds hin)
    exact ((hz.comp y (hparam.of_le (by simp))).contDiffAt).contDiffWithinAt
  have hpart := coordinate_partials_eq_of_mem_W12
    (isOpen_openUpperHalfBall 0 patch.base radius) graph hW _ hregular hval
  intro test htest
  refine Eq.trans ?_ (heq test htest)
  apply congrArg (fun a : ℝ => a + _)
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro col _
  apply integral_congr_ae
  filter_upwards [hpart row] with y hy
  rw [hy]

end
end JSPPenrose.ConormalBoundaryPatch
