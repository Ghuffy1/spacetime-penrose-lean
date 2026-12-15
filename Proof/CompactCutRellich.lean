import JSPPenrose.IntrinsicH1Compactness

/-! Rellich compactness of the actual Dirichlet energy completion on any
precompact domain of a sigma-compact initial-data manifold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.ManifoldMixedGraph
open Set MeasureTheory Filter Manifold Metric
open scoped Topology ContDiff Manifold ENNReal BigOperators
open EllipticPdes.Sobolev
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
local instance compactRellichMeas : MeasurableSpace M := borel M
local instance compactRellichBorel : BorelSpace M := ⟨rfl⟩

private theorem chart_value_domination (data : SmoothInitialData M) (p : ScalarAnalyticPatchLabel data) :
    ∃ U : Set M, IsOpen U ∧ p.coordinates.center∈U ∧ ∃ y : M → SpatialPoint, Measurable y ∧
      EqOn y p.coordinates.coordinate U ∧ ∃ C : ℝ≥0∞, C≠⊤ ∧
      Measure.map y (data.volume.restrict U)≤C • (volume : Measure SpatialPoint) := by
  cases p with
  | inl ch =>
    obtain ⟨U,ho,mem,_,_,C,_,hC,y,_,hy,_,eq,_,dom,_⟩ := data.exists_local_chart_measure_dominations ch.center
    exact ⟨U,ho,mem,y,hy,fun q hq => eq q hq,C,hC,dom.trans (by gcongr; exact Measure.restrict_le_self)⟩
  | inr ch =>
    obtain ⟨U,ho,mem,_,_,C,_,hC,y,_,hy,_,eq,_,dom,_⟩ := ch.exists_local_measure_dominations
    exact ⟨U,ho,mem,y,hy,fun q hq => eq q hq,C,hC,dom.trans (by gcongr; exact Measure.restrict_le_self)⟩

set_option maxHeartbeats 700000 in
theorem compact_cut_value_map [SigmaCompactSpace M] (data : SmoothInitialData M) (Ω : Set M)
    (hc : IsCompact (closure Ω)) : IsCompactOperator (IntrinsicH1.valueMap data hc) := by
  classical
  choose chart centered E openE inE domainE energy using exists_centered_analytic_graph_energy_neighborhood data
  choose V openV inV coord measurableCoord eqCoord C finiteC dominate using fun q : M => chart_value_domination data (chart q)
  let N := fun q => E q ∩ V q
  have openN (q : M) : IsOpen (N q) := (openE q).inter (openV q)
  have memN (q : M) : q∈N q := ⟨inE q,by simpa only [centered q] using inV q⟩
  obtain ⟨index,cover⟩ := hc.elim_finite_subcover N openN (fun q _ => mem_iUnion.mpr ⟨q,memN q⟩)
  let I := {q : M // q∈index}
  let ch := fun i : I => chart i.val
  let U := fun i : I => N i.val
  have finiteCover : closure Ω⊆⋃ i : I, U i := by
    intro q hq
    obtain ⟨a,ha,hq'⟩ := mem_iUnion₂.mp (cover hq)
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,hq'⟩
  obtain ⟨ψ,sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 3) hc.isClosed U (fun i => openN i.val) finiteCover
  have inChart (i : I) : U i⊆(ch i).coordinates.domain := inter_subset_left.trans (domainE i.val)
  have supp (i : I) : HasCompactSupport (ψ i) := (ch i).isCompact_closure_domain.of_isClosed_subset
    (isClosed_tsupport _) (((sub i).trans (inChart i)).trans subset_closure)
  have meas (i : I) : MeasurableSet (U i) := (openN i.val).measurableSet
  have dom (i : I) : Measure.map (coord i.val) (data.volume.restrict (U i))≤C i.val • (volume : Measure SpatialPoint) :=
    (Measure.map_mono (Measure.restrict_mono_set data.volume (inter_subset_right : U i⊆V i.val)) (measurableCoord i.val)).trans (dominate i.val)
  choose L _ hL _ bound using fun i : I => energy i.val (ψ i) (ψ i).contMDiff (supp i) ((sub i).trans inter_subset_left)
  let graph : smoothGenerators Ω →ₗ[ℝ] FiniteChartGraph.Ambient I := analyticGeneratorGraph ψ ch (fun i => (sub i).trans (inChart i)) supp
  let reconstruct : FiniteChartGraph.graphClosure graph →L[ℝ] Lp ℝ 2 data.volume :=
    analyticCompletedValue ψ ch U meas inChart sub supp (fun i => coord i.val) (fun i => measurableCoord i.val)
      (fun i => C i.val) (fun i => finiteC i.val) dom
  have graphBound (f : smoothGenerators Ω) : ‖graph f‖^2 ≤ (∑ i : I, L i)*data.scalarH1Energy f := by
    dsimp only [graph]
    rw [analyticGeneratorGraph_norm_sq_eq_sum,Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => (bound i Ω hc f).1)
  exact IntrinsicH1.isCompactOperator_valueMap_of_finite_graph data hc graph (∑ i : I, L i)
    (Finset.sum_nonneg (fun i _ => hL i)) graphBound reconstruct
    (analyticCompletedValue_isCompact ψ ch U meas inChart sub supp (fun i => coord i.val) (fun i => measurableCoord i.val)
      (fun i => C i.val) (fun i => finiteC i.val) dom)
    (analyticAmbientValue_on_generator ψ ch U meas inChart sub supp (fun i => coord i.val)
      (fun i => measurableCoord i.val) (fun i q hq => eqCoord i.val hq.2) (fun i => C i.val)
      (fun i => finiteC i.val) dom subset_closure)

end JSPPenrose.ManifoldMixedGraph
#print axioms JSPPenrose.ManifoldMixedGraph.compact_cut_value_map
