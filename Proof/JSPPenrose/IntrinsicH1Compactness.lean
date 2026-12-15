module

public import JSPPenrose.FiniteAnalyticGraphEnergy
public import JSPPenrose.IntrinsicScalarEnergy

/-!
The actual intrinsic H1 completion has a compact global L2 value map.
A bounded map into the completed finite analytic graph extends from
smooth generators. Its compact reconstructed value agrees with the
intrinsic value on the dense generating space, hence on the completion.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
  {domain : Set M} {index : Type*} [Fintype index]

local instance intrinsicCompactnessMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicCompactnessBorelSpace : BorelSpace M := ⟨rfl⟩

private def energyGeneratorGraphLinear
    (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (graph : smoothGenerators domain →ₗ[ℝ] FiniteChartGraph.Ambient index) :
    EnergyGenerator data domain hcompact →ₗ[ℝ] FiniteChartGraph.graphClosure graph where
  toFun function := ⟨graph (EnergyGenerator.toSmooth data hcompact function),
    graph.range.le_topologicalClosure ⟨EnergyGenerator.toSmooth data hcompact function, rfl⟩⟩
  map_add' first second := by
    apply Subtype.ext
    exact graph.map_add _ _
  map_smul' scalar function := by
    apply Subtype.ext
    exact graph.map_smul scalar _

private def energyGeneratorGraph
    (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (graph : smoothGenerators domain →ₗ[ℝ] FiniteChartGraph.Ambient index)
    (bound : ℝ) (hbound : 0 ≤ bound)
    (henergy : ∀ function : smoothGenerators domain,
      ‖graph function‖ ^ 2 ≤ bound * data.scalarH1Energy (function : M → ℝ)) :
    EnergyGenerator data domain hcompact →L[ℝ] FiniteChartGraph.graphClosure graph :=
  (energyGeneratorGraphLinear data hcompact graph).mkContinuous (Real.sqrt bound) (by
    intro function
    apply (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    change ‖graph (EnergyGenerator.toSmooth data hcompact function)‖ ^ 2 ≤
      (Real.sqrt bound * ‖function‖) ^ 2
    rw [mul_pow, Real.sq_sqrt hbound, EnergyGenerator.norm_sq]
    exact henergy (EnergyGenerator.toSmooth data hcompact function))

theorem IntrinsicH1.isCompactOperator_valueMap_of_finite_graph
    (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (graph : smoothGenerators domain →ₗ[ℝ] FiniteChartGraph.Ambient index)
    (bound : ℝ) (hbound : 0 ≤ bound)
    (henergy : ∀ function : smoothGenerators domain,
      ‖graph function‖ ^ 2 ≤ bound * data.scalarH1Energy (function : M → ℝ))
    (reconstruct : FiniteChartGraph.graphClosure graph →L[ℝ] Lp ℝ 2 data.volume)
    (hcompactReconstruct : IsCompactOperator reconstruct)
    (hrepresentative : ∀ function : smoothGenerators domain,
      (reconstruct ⟨graph function, graph.range.le_topologicalClosure ⟨function, rfl⟩⟩ : M → ℝ)
        =ᵐ[data.volume] (function : M → ℝ)) :
    IsCompactOperator (IntrinsicH1.valueMap data hcompact) := by
  let toGraph := energyGeneratorGraph data hcompact graph bound hbound henergy
  let extendedGraph : IntrinsicH1 data domain hcompact →L[ℝ]
      FiniteChartGraph.graphClosure graph := toGraph.fromCompletion
  let value : IntrinsicH1 data domain hcompact →L[ℝ] Lp ℝ 2 data.volume :=
    reconstruct.comp extendedGraph
  have hcompactValue : IsCompactOperator value :=
    hcompactReconstruct.comp_clm extendedGraph
  have hequal : value = IntrinsicH1.valueMap data hcompact := by
    apply ContinuousLinearMap.ext
    intro element
    refine UniformSpace.Completion.induction_on element ?_ ?_
    · exact isClosed_eq value.continuous (IntrinsicH1.valueMap data hcompact).continuous
    · intro generator
      have hcoefficient : extendedGraph generator = toGraph generator :=
        ContinuousLinearMap.fromCompletion_apply_coe toGraph generator
      change reconstruct (extendedGraph generator) = IntrinsicH1.valueMap data hcompact generator
      rw [hcoefficient, IntrinsicH1.valueMap_coe]
      apply Lp.ext
      exact (hrepresentative (EnergyGenerator.toSmooth data hcompact generator)).trans
        (EnergyGenerator.valueLp_ae data hcompact generator).symm
  rwa [hequal] at hcompactValue

theorem IntrinsicH1.isCompactOperator_valueMap
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hcompact : IsCompact (closure domain)) :
    IsCompactOperator (IntrinsicH1.valueMap data hcompact) := by
  obtain ⟨indices, patch, partition, neighborhood, hopen, hsubset, hsupport, hcompactSupport,
    coordinate, hcoordinate, _hequal, measureBound, hmeasureBound, hdomination,
    forward, _reverse, hforward, _hreverse, henergy, hcompactValue, hrepresentative⟩ :=
      exists_actual_finite_energy_graph_and_compact_value endChart data (closure domain) hcompact
  let graph : smoothGenerators domain →ₗ[ℝ] FiniteChartGraph.Ambient indices :=
    analyticGeneratorGraph partition patch (fun i => (hsupport i).trans (hsubset i)) hcompactSupport
  let reconstruct : FiniteChartGraph.graphClosure graph →L[ℝ] Lp ℝ 2 data.volume :=
    analyticCompletedValue partition patch neighborhood (fun i => (hopen i).measurableSet)
      hsubset hsupport hcompactSupport coordinate hcoordinate measureBound hmeasureBound hdomination
  apply IntrinsicH1.isCompactOperator_valueMap_of_finite_graph data hcompact graph
    forward hforward (fun function => (henergy domain subset_closure hcompact function).1)
    reconstruct (hcompactValue domain)
  intro function
  exact hrepresentative domain subset_closure function

end

end JSPPenrose.ManifoldMixedGraph
