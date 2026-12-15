import TwoEndFrozenSolve
import TwoEndClosedHeight
import ClosedCutGeometry
import FrozenLoadData
import FrozenPrincipalBounds

/-! Construction of the actual frozen scalar variational problem from closed
C² first-field and C¹ prescribed-field data on the prepared double. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false


namespace JSPPenrose.FixedProfileJet
open Bundle Set Filter Metric Manifold MeasureTheory OuterAtlas ManifoldMixedGraph IntrinsicFixedProfileSecondMap
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
local instance closedFrozenMeas : MeasurableSpace M := borel M
local instance closedFrozenBorel : BorelSpace M := ⟨rfl⟩

private theorem estimates_from_cut_data (data : SmoothInitialData M) (D : Set M) (hD : IsCompact D)
    (unique : UniqueMDiffOn (𝓡∂ 3) D) (regular : closure (interior D)=D)
    (hM : ∀ q : M, q∈(𝓡∂ 3).interior M) (p : OriginalProfileInput M)
    (hZ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 p.prescribed D) (hF : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 p.function D)
    (hs : ContinuousOn p.sourceWeight D) (h₀ : ContinuousOn p.penaltyZero D) (h₁ : ContinuousOn p.penaltyOne D)
    (hp : Continuous p.penalty) : Nonempty (OriginalProfileEstimates data p (interior D)) := by
  obtain ⟨A,hA,hW⟩ := exists_closed_input_weightedCoefficient data D hD unique p.prescribed p.function p.scale p.hscale hZ hF
  let load := closedInputMixedLoad data D hD unique regular p.prescribed p.function p.scale p.hscale
    p.homotopy p.delta p.capillarity p.epsilon p.penaltySize p.sourceWeight p.penaltyZero p.penaltyOne p.penalty
    hZ hF hs h₀ h₁ hp
  have emptyBoundary : (𝓡∂ 3).boundary M=∅ := Set.eq_empty_iff_forall_notMem.mpr
    (fun q h => ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint q).mp h (hM q))
  refine ⟨{
    coefficient := A
    tensor_eq := hA
    weight_eq := hW
    source_mem := load.bulk_memLp
    drift_regular := ?_
    drift_mem := load.drift_memLp
    boundary_mem := ?_ }⟩
  · intro q hq
    exact (vectorLoad_contMDiffAt_one data p.prescribed p.function p.scale p.hscale p.homotopy
      ((hZ q (interior_subset hq)).contMDiffAt (mem_interior_iff_mem_nhds.mp hq))
      ((hF q (interior_subset hq)).contMDiffAt (mem_interior_iff_mem_nhds.mp hq))).of_le (by norm_num)
  · rw [emptyBoundary,Measure.restrict_empty]
    exact memLp_measure_zero

/-- The second equation at any frozen closed profile on the prepared double.
The coefficients, ellipticity, integrability and weak solution are all constructed.
The metric and tensor used in the equation may vary independently of the end atlas. -/
theorem prepared_two_end_frozen_solve [ConnectedSpace M] (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geom : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0<R) (hT : 0<T) (largeR : r₁≤R) (largeT : r₂≤T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ P>(0:ℝ), ∀ p : OriginalProfileInput M,
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 p.prescribed D → ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 p.function D →
      ContinuousOn p.sourceWeight D → ContinuousOn p.penaltyZero D → ContinuousOn p.penaltyOne D → Continuous p.penalty →
      ∃ e : OriginalProfileEstimates data p (interior D),
        (∃! u : IntrinsicH1 data (interior D) hc, original_variational_balance_on_cut data p (interior D) hc e u) ∧
        ∀ u, original_variational_balance_on_cut data p (interior D) hc e u →
          ‖u‖ ≤ (P+1)/e.coefficient.lower *
            (‖(original_cut_load data p e).bulkLp‖+‖(original_cut_load data p e).magnitudeLp‖) := by
  intro D
  have hD : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geom.initial geom.first_exterior geom.second_exterior
  have core : (c.chart.source ∪ b.chart.source)ᶜ⊆interior D :=
    geom.core.trans (interior_mono (twoEndTruncation_mono c b largeR largeT))
  have unique := uniqueMDiffOn_twoEndTruncation c b geom.disjoint R T hR hT core
  have regular := two_end_closure_interior c b geom.disjoint R T hR hT core
  have exterior : {x : SpatialPoint | r₁<‖x‖}⊆c.chart.target := by
    intro x hx
    exact geom.first_exterior (show r₁≤‖x‖ from (show r₁<‖x‖ from hx).le)
  obtain ⟨P,hP,solve⟩ := two_end_frozen_variational_solve data c b R T r₁ exterior hD (fun q _ => geom.interior q)
  refine ⟨hD.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hD.isClosed),P,hP,?_⟩
  intro p hZ hF hs h₀ h₁ hp
  obtain ⟨e⟩ := estimates_from_cut_data data D hD unique regular geom.interior p hZ hF hs h₀ h₁ hp
  exact ⟨e,solve p e⟩

/-- The manuscript's homotopy, with both actual end weights and the reflected
Dirichlet data, defines the second weak solution for every closed regular input. -/
theorem reflected_frozen_solve [ConnectedSpace M] (data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geom : PreparedHeightGeometry data c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0<R) (hT : 0<T) (largeR : r₁≤R) (largeT : r₂≤T)
    (s β : ℝ) (hβ : 0<β) :
    let D := twoEndTruncation c b R T
    let d := ProfileHomotopy.dataAt data s
    let base := max 1 (max r₁ r₂)
    let P₀ := twoEndWeight c b base 4
    let P₁ := twoEndWeight c b base (2*β)
    ∃ hc : IsCompact (closure (interior D)), ∃ P>(0:ℝ),
      ∀ (F Z : M → ℝ), ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D → ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D →
      ∀ (n δ τ ε κ size : ℝ) (hn : 0<n) (penalty : ℝ → ℝ), Continuous penalty →
      let p := reflectedDirichletInput F Z n s δ τ ε size hn (fun q => κ*P₀ q) P₀ P₁ penalty
      ∃ e : OriginalProfileEstimates d p (interior D),
        (∃! u : IntrinsicH1 d (interior D) hc, original_variational_balance_on_cut d p (interior D) hc e u) ∧
        ∀ u, original_variational_balance_on_cut d p (interior D) hc e u →
          ‖u‖≤(P+1)/e.coefficient.lower *
            (‖(original_cut_load d p e).bulkLp‖+‖(original_cut_load d p e).magnitudeLp‖) := by
  intro D d base P₀ P₁
  obtain ⟨hc,P,hP,solve⟩ := prepared_two_end_frozen_solve data d c b r₁ r₂ rate geom R T hR hT largeR largeT
  obtain ⟨h₀,h₁,_,_,_⟩ := physical_two_end_penalty_weights c b geom.disjoint r₁ r₂ β hβ
    geom.first_exterior geom.second_exterior geom.core
  refine ⟨hc,P,hP,?_⟩
  intro F Z hF hZ n δ τ ε κ size hn penalty hp p
  exact solve p hZ hF ((continuous_const.mul h₀.continuous).continuousOn)
    h₀.continuous.continuousOn h₁.continuous.continuousOn hp

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.OuterAtlas.two_end_closure_interior
#print axioms JSPPenrose.FixedProfileJet.prepared_two_end_frozen_solve
#print axioms JSPPenrose.FixedProfileJet.reflected_frozen_solve
