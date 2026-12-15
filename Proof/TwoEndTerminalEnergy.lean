module
public import JSPPenrose.IntrinsicPoincare
public import JSPPenrose.IntrinsicValueSupport
public import JSPPenrose.ContinuousIntrinsicWeightedForm
public import TwoEndedOuterSpherePatch

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.ManifoldMixedGraph
open Set Filter Manifold MeasureTheory Metric OuterAtlas
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
local instance terminalMeas : MeasurableSpace M := borel M
local instance terminalBorel : BorelSpace M := ⟨rfl⟩

/-- A compact core and two chart exteriors give countability on the actual
ambient manifold of the doubled truncation. -/
theorem second_countable_of_two_end_cut (c b : SmoothCoordinateChart M) (R T : ℝ)
    (hD : IsCompact (twoEndTruncation c b R T)) : SecondCountableTopology M := by
  letI (a : SmoothCoordinateChart M) : LocallyCompactSpace a.chart.target := a.chart.open_target.locallyCompactSpace
  let ac (a : SmoothCoordinateChart M) : ℕ → Set M := fun n =>
    (fun x : a.chart.target => a.chart.symm x) '' compactCovering a.chart.target n
  have hc (a : SmoothCoordinateChart M) (n : ℕ) : IsCompact (ac a n) :=
    (isCompact_compactCovering _ n).image
      (continuous_subtype_val.comp a.chart.toHomeomorphSourceTarget.symm.continuous)
  have hm (a : SmoothCoordinateChart M) (x : M) (hx : x∈a.chart.source) : ∃ n, x∈ac a n := by
    let y : a.chart.target := ⟨a.chart x,a.chart.map_source hx⟩
    obtain ⟨n,hn⟩ := exists_mem_compactCovering y
    exact ⟨n,y,hn,a.chart.left_inv hx⟩
  letI : SigmaCompactSpace M := by
    refine ⟨⟨fun n => (twoEndTruncation c b R T ∪ ac c n) ∪ ac b n,
      fun n => (hD.union (hc c n)).union (hc b n),?_⟩⟩
    ext x
    simp only [mem_iUnion,mem_union,mem_univ,iff_true]
    by_cases hx : x∈twoEndTruncation c b R T
    · exact ⟨0,Or.inl (Or.inl hx)⟩
    · have h : x∈chartOuterTail c R ∪ chartOuterTail b T := by simpa only [twoEndTruncation,mem_compl_iff,not_not] using hx
      rcases h with h | h
      · obtain ⟨n,hn⟩ := hm c x h.1
        exact ⟨n,Or.inl (Or.inr hn)⟩
      · obtain ⟨n,hn⟩ := hm b x h.1
        exact ⟨n,Or.inr hn⟩
  letI : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M

/-- Zero Dirichlet energy forces a completed variational field to vanish.
Its zero extension and a nonempty exterior open patch pin the constant.
This statement applies to compact cuts contained in the manifold interior. -/
theorem intrinsic_zero_energy_of_exterior [SecondCountableTopology M] [ConnectedSpace M]
    (data : SmoothInitialData M) (Ω O : Set M) (hc : IsCompact (closure Ω))
    (hint : closure Ω ⊆ (𝓡∂ 3).interior M) (hO : IsOpen O) (hne : O.Nonempty)
    (hout : O⊆(closure Ω)ᶜ) (u : IntrinsicH1 data Ω hc)
    (he : IntrinsicH1.dirichletForm data hc u u=0) : u=0 := by
  classical
  letI : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  let limit := IntrinsicH1.valueMap data hc u
  have hz := IntrinsicH1.valueMap_zero_off_closure data hc u
  have hex (n : ℕ) : ∃ v : EnergyGenerator data Ω hc, dist u (v : IntrinsicH1 data Ω hc) < 1/((n:ℝ)+1) :=
    UniformSpace.Completion.denseRange_coe.exists_dist_lt u (by positivity)
  choose v hv using hex
  have hlim : Tendsto (fun n => (v n : IntrinsicH1 data Ω hc)) atTop (𝓝 u) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by simpa only [dist_comm u] using (hv n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let g := fun n => EnergyGenerator.toSmooth data hc (v n)
  let l := fun n => IntrinsicH1.valueMap data hc (v n)
  have hl : Tendsto l atTop (𝓝 limit) := ((IntrinsicH1.valueMap data hc).continuous.tendsto u).comp hlim
  have hclass (n) : (l n : M → ℝ) =ᵐ[data.volume] (g n : M → ℝ) := by
    dsimp only [l,g]
    rw [IntrinsicH1.valueMap_coe]; exact EnergyGenerator.valueLp_ae data hc (v n)
  have henergy : Tendsto (fun n => ∫ p, data.tangentNorm p (data.gradient (g n) p)^2 ∂data.volume) atTop (𝓝 0) := by
    have hcont : Continuous (fun v : IntrinsicH1 data Ω hc => IntrinsicH1.dirichletForm data hc v v) := by fun_prop
    simpa only [he,Function.comp_def,IntrinsicH1.dirichletForm_coe_self,g] using (hcont.tendsto u).comp hlim
  have hloc (x : M) (_hx : x∈(univ : Set M)) : ∃ S : Set M, IsOpen S ∧ x∈S ∧ S⊆univ ∧
      ∃ c : ℝ, (limit : M → ℝ) =ᵐ[data.volume.restrict S] (fun _ => c) := by
    by_cases hx : x∈closure Ω
    · obtain ⟨r,hr,c,hc'⟩ := local_coordinate_constant_of_global_L2_and_gradient_energy_limit data x (hint hx)
        (fun n => (g n : M → ℝ)) (fun n => (g n).property.1) (fun n => generator_compact_support hc (g n))
        l limit hclass hl henergy
      obtain ⟨S,ho,hxS,_,hS⟩ := ManifoldAEConstancy.exists_intrinsic_constant_neighborhood_of_coordinate_constant
        data x (hint hx) (limit : M → ℝ) r hr c hc'
      exact ⟨S,ho,hxS,subset_univ _,c,hS⟩
    · refine ⟨(closure Ω)ᶜ,isClosed_closure.isOpen_compl,hx,subset_univ _,0,?_⟩
      exact (ae_restrict_iff' isClosed_closure.measurableSet.compl).mpr hz
  obtain ⟨c,hc'⟩ := ManifoldAEConstancy.ae_constant_of_local_ae_constants univ isPreconnected_univ (limit : M → ℝ) hloc
  rw [Measure.restrict_univ] at hc'
  have hOzero : (limit : M → ℝ) =ᵐ[data.volume.restrict O] (fun _ => (0:ℝ)) :=
    (ae_restrict_iff' hO.measurableSet).mpr (hz.mono fun x hx hmem => hx (hout hmem))
  have hcz : c=0 := ManifoldAEConstancy.constants_eq_on_overlap (limit : M → ℝ) hO hO
    (by simpa only [inter_self] using hne) c 0 (ae_restrict_of_ae hc') hOzero
  have hval : limit=0 := Lp.eq_zero_iff_ae_eq_zero.mpr (by simpa only [hcz,Pi.zero_def] using hc')
  rw [IntrinsicH1.dirichletForm_self,show IntrinsicH1.valueMap data hc u=0 from hval,norm_zero,zero_pow two_ne_zero,sub_zero] at he
  exact norm_eq_zero.mp (by nlinarith only [he,norm_nonneg u])

end JSPPenrose.ManifoldMixedGraph
#print axioms JSPPenrose.ManifoldMixedGraph.second_countable_of_two_end_cut
#print axioms JSPPenrose.ManifoldMixedGraph.intrinsic_zero_energy_of_exterior
