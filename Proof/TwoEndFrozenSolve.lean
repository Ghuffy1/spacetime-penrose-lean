import CompactCutPoincare
import TwoEndTerminalFields

/-! The linear second equation with its original signed geometric loads on
the energy completion of the two-ended cut. All coefficients and loads are
frozen at the stated profile. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.ManifoldMixedGraph
open Bundle Set Filter Manifold MeasureTheory Metric OuterAtlas IntrinsicFixedProfileSecondMap FixedProfileJet
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
local instance frozenSolveMeas : MeasurableSpace M := borel M
local instance frozenSolveBorel : BorelSpace M := ⟨rfl⟩
variable (data : SmoothInitialData M) (p : OriginalProfileInput M)
local notation "S" => scalarLoad data p.prescribed p.function p.scale p.hscale p.homotopy
  p.delta p.capillarity p.epsilon p.penaltySize p.sourceWeight p.penaltyZero p.penaltyOne p.penalty
local notation "J" => vectorLoad data p.prescribed p.function p.scale p.hscale p.homotopy
local notation "N" => boundaryLoadExtension data p.prescribed p.function p.scale p.hscale
  p.homotopy p.boundaryWeight p.switch

def original_cut_load {Ω : Set M} (e : OriginalProfileEstimates data p Ω) : ContinuousIntrinsicMixedLoad data Ω := {
  bulk := Ω.indicator (fun q => -S q)
  bulk_memLp := e.source_mem
  drift := fun q => -J q
  drift_continuous := fun q hq => (e.drift_regular q hq).neg_section
  drift_memLp := e.drift_mem }

/-- The variational functional evaluated on any energy test agrees with
the manuscript equation on smooth tests, including its physical-boundary term. -/
theorem original_cut_functional_iff (Ω : Set M) (hΩ : IsOpen Ω) (hint : Ω⊆(𝓡∂ 3).interior M)
    (hc : IsCompact (closure Ω)) (e : OriginalProfileEstimates data p Ω) (u : IntrinsicH1 data Ω hc) :
    original_variational_balance_on_cut data p Ω hc e u ↔
      ∀ v, e.coefficient.form hc u v = (original_cut_load data p e).functional hc v := by
  classical
  let load := original_cut_load data p e
  have onGenerator (t : EnergyGenerator data Ω hc) : let φ : M → ℝ := EnergyGenerator.toSmooth data hc t
      load.functional hc t = -(∫ q in Ω, S q*φ q ∂data.volume) -
        (∫ q in Ω, data.metric.inner q (J q) (data.gradient φ q) ∂data.volume) -
        (∫ q in (𝓡∂ 3).boundary M, φ q*N q ∂data.surfaceAreaMeasure) := by
    intro φ
    have bulk : (∫ q, Ω.indicator (fun y => -S y) q*φ q ∂data.volume)=
        -(∫ q in Ω, S q*φ q ∂data.volume) := by
      rw [← integral_indicator hΩ.measurableSet,← integral_neg]
      apply integral_congr_ae
      exact Eventually.of_forall fun q => by
        by_cases h : q∈Ω
        · simp only [indicator_of_mem h,neg_mul]
        · simp only [indicator_of_notMem h,zero_mul,neg_zero]
    have drift : (∫ q, data.metric.inner q (-J q) (data.gradient φ q) ∂data.volume)=
        -(∫ q in Ω, data.metric.inner q (J q) (data.gradient φ q) ∂data.volume) := by
      simp only [map_neg,neg_apply,integral_neg]
      congr 1
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro q hq
      have germ := generator_zero_near_artificial_boundary (EnergyGenerator.toSmooth data hc t) hq
      have zero : data.gradient φ q=0 := by
        rw [data.gradient_eq_of_eventuallyEq germ]
        let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
        unfold SmoothInitialData.gradient
        simp only [mvfderiv_zero,map_zero]
      rw [zero,map_zero]
    have surface : (∫ q in (𝓡∂ 3).boundary M, φ q*N q ∂data.surfaceAreaMeasure)=0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro q hq
      have out : q∉tsupport φ := fun h =>
        ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint q).mp hq (hint ((EnergyGenerator.toSmooth data hc t).property.2 h))
      rw [image_eq_zero_of_notMem_tsupport out,zero_mul]
    rw [load.functional_coe]
    change (∫ q, Ω.indicator (fun y => -S y) q*φ q ∂data.volume)+
      (∫ q, data.metric.inner q (-J q) (data.gradient φ q) ∂data.volume)=_
    rw [bulk,drift,surface,sub_zero,sub_eq_add_neg]
  constructor
  · intro weak v
    refine UniformSpace.Completion.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    exact fun t => (weak t).trans (onGenerator t).symm
  · exact fun variational t => (variational t).trans (onGenerator t)

omit [T2Space M] in
private theorem cut_exterior_tail (c : SmoothCoordinateChart M) (R base : ℝ)
    (ht : {x : SpatialPoint | base<‖x‖}⊆c.chart.target) :
    IsOpen (chartOuterTail c R) ∧ (chartOuterTail c R).Nonempty := by
  refine ⟨c.chart.continuousOn.isOpen_inter_preimage c.chart.open_source (isOpen_lt continuous_const continuous_norm),?_⟩
  let b := |base|+|R|+1
  have hb : 0<b := by dsimp [b]; positivity
  let x : SpatialPoint := EuclideanSpace.single (0:SpatialIndex) b
  have hn : ‖x‖=b := by simp only [x,PiLp.norm_single,Real.norm_eq_abs,abs_of_pos hb]
  have hx : x∈c.chart.target := ht (by change base<‖x‖; rw [hn]; dsimp [b]; linarith only [le_abs_self base,abs_nonneg R])
  refine ⟨c.chart.symm x,c.chart.map_target hx,?_⟩
  change R < ‖c.chart (c.chart.symm x)‖
  rw [c.chart.right_inv hx,hn]
  dsimp only [b]; linarith only [abs_nonneg base,le_abs_self R]

/-- On the actual two-ended truncation there is a unique finite-energy solution of the
frozen second equation. Its norm is controlled by its signed bulk and drift data and
the ellipticity constant. The Poincaré constant is shared by all frozen profiles. -/
theorem two_end_frozen_variational_solve [ConnectedSpace M] (c b : SmoothCoordinateChart M) (R T base : ℝ)
    (ht : {x : SpatialPoint | base<‖x‖}⊆c.chart.target) :
    let D := twoEndTruncation c b R T
    ∀ hD : IsCompact D, D⊆(𝓡∂ 3).interior M →
    let hc := hD.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hD.isClosed)
    ∃ P>(0:ℝ), ∀ p : OriginalProfileInput M, ∀ e : OriginalProfileEstimates data p (interior D),
      (∃! u : IntrinsicH1 data (interior D) hc, original_variational_balance_on_cut data p (interior D) hc e u) ∧
      ∀ u, original_variational_balance_on_cut data p (interior D) hc e u →
        ‖u‖ ≤ (P+1)/e.coefficient.lower *
          (‖(original_cut_load data p e).bulkLp‖+‖(original_cut_load data p e).magnitudeLp‖) := by
  intro D hD hint hc
  let : SecondCountableTopology M := second_countable_of_two_end_cut c b R T hD
  have hcl : closure (interior D)⊆D := closure_minimal interior_subset hD.isClosed
  obtain ⟨ho,hn⟩ := cut_exterior_tail c R base ht
  have hout : chartOuterTail c R ⊆ (closure (interior D))ᶜ := fun _ hy h => (hcl h) (Or.inl hy)
  obtain ⟨P,hP,est⟩ := IntrinsicH1.compact_cut_poincare data (interior D) _ hc (hcl.trans hint) ho hn hout
  refine ⟨P,hP,?_⟩
  intro p e
  have equiv := original_cut_functional_iff data p (interior D) isOpen_interior (interior_subset.trans hint) hc e
  obtain ⟨⟨u,hu,only⟩,bound⟩ := (original_cut_load data p e).existsUnique_weighted_solution hc e.coefficient P hP.le est
  exact ⟨⟨u,(equiv u).mpr hu,fun v hv => only v ((equiv v).mp hv)⟩,fun v hv => bound v ((equiv v).mp hv)⟩

end JSPPenrose.ManifoldMixedGraph
#print axioms JSPPenrose.ManifoldMixedGraph.original_cut_functional_iff
#print axioms JSPPenrose.ManifoldMixedGraph.two_end_frozen_variational_solve
