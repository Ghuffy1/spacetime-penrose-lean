module

public import JSPPenrose.ChosenConormalLocalization
public import JSPPenrose.ChosenGeneratorEquation

/-! Localization directly from an original selected mixed solution with signed surface load. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ConormalBoundaryPatch

noncomputable section
open Bundle Filter Manifold MeasureTheory Metric Set
open NeumannReflection ManifoldMixedGraph EllipticPdes.Sobolev EllipticPdes.Embedding
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance selectedGraphMeasurableSpace : MeasurableSpace M := borel M
local instance selectedGraphBorelSpace : BorelSpace M := ⟨rfl⟩

/-- Every sufficiently small physical half ball carries the original signed equation
for the second profile chosen by the mixed variational solve. -/
theorem original_selected_graphs_on_all_small_balls (patch : ConormalBoundaryPatch M)
    {data : SmoothInitialData M} {endChart : AsymptoticEnd M}
    {domain : Set M} {hcompact : IsCompact (closure domain)}
    {tensor : IntrinsicTensorField M} {weight source : M → ℝ}
    {field : SpatialVectorField M} {load : M → ℝ}
    (choice : ProfileSecondChoice data endChart domain hcompact tensor weight source field load)
    (hopen : IsOpen domain) (hcenter : patch.center.val ∈ domain)
    (hsource : ContinuousOn source domain)
    (hfield : ∀ point ∈ domain, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (field other)) point)
    (Z : M → ℝ) (hZ : (IntrinsicH1.valueMap data hcompact choice.solution : M → ℝ)
      =ᵐ[data.volume.restrict domain] Z) :
    ∃ r₀ > (0 : ℝ), r₀ < patch.radius ∧ ∀ radius, 0 < radius → radius ≤ r₀ →
    (∀ point ∈ closedBall patch.base radius ∩ range (𝓡∂ 3), patch.coordinates.parametrization point ∈ domain) ∧
    ∃ graph : H1amb (openUpperHalfBall 0 patch.base radius),
      graph ∈ W12 (openUpperHalfBall 0 patch.base radius) ∧
      (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall 0 patch.base radius)]
        Z ∘ patch.coordinates.parametrization ∧
    MemLp (patch.weightedSource data source) 2
      (volume.restrict (openUpperHalfBall 0 patch.base radius)) ∧
    ∀ test : SpatialPoint → ℝ, IsTest (ball patch.base radius) test →
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        ∫ point in openUpperHalfBall 0 patch.base radius,
          patch.weightedPrincipal data tensor weight point row column *
            graph row.succ point * partialD column test point) +
      (∫ point in openUpperHalfBall 0 patch.base radius,
        inner ℝ (patch.weightedDrift data field point) (gradient test point)) =
      -(∫ point in openUpperHalfBall 0 patch.base radius,
        patch.weightedSource data source point * test point) -
      (∫ coordinate : Fin 2 → ℝ,
        test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
          patch.weightedBoundaryLoad data load
            (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate)) := by
  simpa only [choice.coefficient_tensor, choice.coefficient_weight] using
    patch.all_smaller_graphs_with_original_surface_equation data endChart hopen hcompact hcenter
      choice.coefficient source hsource field hfield load choice.solution Z hZ (choice.original_equation hopen)

end
end JSPPenrose.ConormalBoundaryPatch
