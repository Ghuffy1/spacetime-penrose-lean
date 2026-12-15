module
public import TwoEndTerminalEnergy
public import JSPPenrose.ProfileTensorHomotopy
public import JSPPenrose.OriginalProfileSolve
public import ProfileEstimates.FixedPointFieldEquation
public import ProfileEstimates.TruncationHeightBoundary
public import TwoEndTruncationExhaustion

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
namespace JSPPenrose.ManifoldMixedGraph
open Bundle Set Filter Manifold MeasureTheory Metric OuterAtlas IntrinsicFixedProfileSecondMap FixedProfileJet
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
local instance terminalFieldsMeas : MeasurableSpace M := borel M
local instance terminalFieldsBorel : BorelSpace M := ⟨rfl⟩

/-- The original signed bulk, drift and physical-surface weak equation tested
on the smooth dense generators of the zero-Dirichlet graph of this domain.
The principal tensor and weight are identified by the estimate record. -/
def original_variational_balance_on_cut (data : SmoothInitialData M) (p : OriginalProfileInput M)
    (Ω : Set M) (hc : IsCompact (closure Ω)) (e : OriginalProfileEstimates data p Ω)
    (u : IntrinsicH1 data Ω hc) : Prop :=
  ∀ t : EnergyGenerator data Ω hc, let φ : M → ℝ := EnergyGenerator.toSmooth data hc t
    e.coefficient.form hc u t =
      -(∫ y in Ω, scalarLoad data p.prescribed p.function p.scale p.hscale p.homotopy p.delta p.capillarity
        p.epsilon p.penaltySize p.sourceWeight p.penaltyZero p.penaltyOne p.penalty y*φ y ∂data.volume) -
      (∫ y in Ω, data.metric.inner y (vectorLoad data p.prescribed p.function p.scale p.hscale p.homotopy y)
        (data.gradient φ y) ∂data.volume) -
      (∫ y in (𝓡∂ 3).boundary M, φ y*boundaryLoadExtension data p.prescribed p.function p.scale p.hscale
        p.homotopy p.boundaryWeight p.switch y ∂data.surfaceAreaMeasure)

private theorem terminal_balance_iff (data : SmoothInitialData M) (p : OriginalProfileInput M)
    (hfour : p.homotopy=4) (Ω : Set M) (hc : IsCompact (closure Ω))
    (e : OriginalProfileEstimates data p Ω) (u : IntrinsicH1 data Ω hc) :
    original_variational_balance_on_cut data p Ω hc e u ↔ ∀ v, e.coefficient.form hc u v=0 := by
  have hS (x : M) : scalarLoad data p.prescribed p.function p.scale p.hscale p.homotopy p.delta
      p.capillarity p.epsilon p.penaltySize p.sourceWeight p.penaltyZero p.penaltyOne p.penalty x=0 := by
    norm_num [IntrinsicFixedProfileSecondMap.scalarLoad,hfour]
  have hB (x : M) : vectorLoad data p.prescribed p.function p.scale p.hscale p.homotopy x=0 := by
    norm_num [IntrinsicFixedProfileSecondMap.vectorLoad,hfour]
  have hN (x : M) : boundaryLoadExtension data p.prescribed p.function p.scale p.hscale p.homotopy
      p.boundaryWeight p.switch x=0 := by
    classical
    unfold boundaryLoadExtension
    split
    · simp [IntrinsicFixedProfileSecondMap.boundaryLoad,hfour]
    · rfl
  have hgen : original_variational_balance_on_cut data p Ω hc e u ↔
      ∀ t : EnergyGenerator data Ω hc, e.coefficient.form hc u t=0 := by
    simp only [original_variational_balance_on_cut,hS,hB,hN,map_zero,zero_apply,mul_zero,zero_mul,
      integral_zero,neg_zero,sub_zero]
  rw [hgen]
  constructor
  · intro h v
    exact UniformSpace.Completion.induction_on v (isClosed_eq (by fun_prop) continuous_const) h
  · exact fun h v => h v

private theorem true_exterior_tail (c : SmoothCoordinateChart M) (R base : ℝ)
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

/-- At parameter four the actual variational problem on the two-cut carrier
has precisely the zero solution. Neither solvability nor invertibility on a
different, one-ended manifold is required. -/
theorem two_end_terminal_variational_solution [ConnectedSpace M]
    (c b : SmoothCoordinateChart M) (R T base : ℝ) (ht : {x : SpatialPoint | base<‖x‖}⊆c.chart.target)
    (data : SmoothInitialData M) (p : OriginalProfileInput M) (hfour : p.homotopy=4) :
    let D := twoEndTruncation c b R T
    ∀ hD : IsCompact D, D⊆(𝓡∂ 3).interior M →
    let hc := hD.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hD.isClosed)
    ∀ e : OriginalProfileEstimates data p (interior D), ∀ u : IntrinsicH1 data (interior D) hc,
      original_variational_balance_on_cut data p (interior D) hc e u ↔ u=0 := by
  intro D hD hint hc e u
  letI : SecondCountableTopology M := second_countable_of_two_end_cut c b R T hD
  have hcl : closure (interior D)⊆D := closure_minimal interior_subset hD.isClosed
  obtain ⟨ho,hn⟩ := true_exterior_tail c R base ht
  have ho' : chartOuterTail c R ⊆ (closure (interior D))ᶜ := fun y hy hin => (hcl hin) (Or.inl hy)
  rw [terminal_balance_iff data p hfour]
  constructor
  · intro h
    have hbound := e.coefficient.form_lower hc u
    rw [h u] at hbound
    have he0 := IntrinsicH1.dirichletForm_nonneg data hc u
    have he : IntrinsicH1.dirichletForm data hc u u=0 := by nlinarith only [hbound,he0,e.coefficient.lower_pos]
    exact intrinsic_zero_energy_of_exterior data (interior D) (chartOuterTail c R) hc (hcl.trans hint) ho hn ho' u he
  · rintro rfl
    simp

/-- Both fields and the one-sided implicit height vanish at the terminal
parameter on the complete closed two-ended carrier, including the two
spherical Dirichlet faces. -/
theorem two_end_terminal_fields_and_height [ConnectedSpace M]
    (c b : SmoothCoordinateChart M) (R T base : ℝ) (ht : {x : SpatialPoint | base<‖x‖}⊆c.chart.target)
    (data : SmoothInitialData M) (p : OriginalProfileInput M) (hfour : p.homotopy=4) (hτ : 0<p.capillarity) :
    let D := twoEndTruncation c b R T
    let d := ProfileHomotopy.dataAt data 4
    let F := p.function; let Z := p.prescribed
    ∀ hD : IsCompact D, D⊆(𝓡∂ 3).interior M →
    let hc := hD.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hD.isClosed)
    ∀ (e : OriginalProfileEstimates d p (interior D)) (u : IntrinsicH1 d (interior D) hc),
      original_variational_balance_on_cut d p (interior D) hc e u →
      (IntrinsicH1.valueMap d hc u : M → ℝ) =ᵐ[d.volume.restrict (interior D)] Z →
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D → ContinuousOn Z D →
      (∀ y∈D \ interior D, F y=0 ∧ Z y=0) →
      EqOn (intrinsicFirstTrace d F Z 1 p.scale p.hscale) (fun y => p.capillarity*F y) (interior D) →
      EqOn F 0 D ∧ EqOn Z 0 D ∧ EqOn (truncationHeight data D F Z p.scale p.hscale) 0 D := by
  intro D d F Z hD hint hc e u hweak hrep hF hZ houter hfirst
  have hfirst' := solves_first_trace_of_prepared_intrinsic_equation D data F Z (ProfileHomotopy.tensorFactor 4)
    p.scale p.capillarity p.hscale hF hfirst
  rw [ProfileHomotopy.tensorFactor_four] at hfirst'
  have hF0 := classical_first_profile_eq_zero D data F Z p.scale p.capillarity p.hscale hτ hD hF.continuousOn
    (fun x hx hnx => (houter x ⟨hx,fun hi => hnx ⟨hi,hint hx⟩⟩).1) hfirst'
  have hU0 := (two_end_terminal_variational_solution c b R T base ht d p hfour hD hint e u).mp hweak
  rw [hU0,map_zero] at hrep
  letI : Measure.IsOpenPosMeasure d.volume := d.volume_isOpenPosMeasure
  have hzAE : Z =ᵐ[d.volume.restrict (interior D)] (0 : M → ℝ) :=
    hrep.symm.trans (ae_mono Measure.restrict_le_self (Lp.coeFn_zero ℝ 2 d.volume))
  have hin := Measure.eqOn_open_of_ae_eq hzAE isOpen_interior (hZ.mono interior_subset) continuousOn_const
  have hZ0 : EqOn Z 0 D := fun x hx => by
    by_cases hi : x∈interior D
    · exact hin hi
    · exact (houter x ⟨hx,hi⟩).2
  refine ⟨hF0,hZ0,?_⟩
  intro x hx
  have hw : mvfderivWithin (I:=𝓡∂ 3) F D x=0 := by
    unfold mvfderivWithin
    rw [mfderivWithin_congr_of_mem (f:=fun _ : M => (0:ℝ)) (fun y hy => hF0 hy) hx,mfderivWithin_const]
    simp
  have hg : truncationGradient data D F x=0 := by
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    unfold truncationGradient
    rw [hw,map_zero]
  rw [truncationHeight,hZ0 hx,hg,data.tangentNorm_zero,CoupledWarp.profileHeight_zero_slope]

end JSPPenrose.ManifoldMixedGraph
#print axioms JSPPenrose.ManifoldMixedGraph.two_end_terminal_variational_solution
#print axioms JSPPenrose.ManifoldMixedGraph.two_end_terminal_fields_and_height
