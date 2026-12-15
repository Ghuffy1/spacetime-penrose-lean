import CutEnergyRepresentative
import GlobalHeightCutoff
import JSPPenrose.IntrinsicSmoothComposition

/-! The completed coefficient pairing for the global high-value test is the
integral of the classical principal density of the actual scalar. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Filter MeasureTheory Set Manifold ManifoldMixedGraph Bundle
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
local instance pairingMeas : MeasurableSpace M := borel M
local instance pairingBorel : BorelSpace M := ⟨rfl⟩

private theorem localize_form (data : SmoothInitialData M) {Ω : Set M}
    (hc : IsCompact (closure Ω)) (e : ContinuousIntrinsicWeightedCoefficient data Ω)
    (a b : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (a0 : a 0=0) (b0 : b 0=0)
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B) (ad : ∀ v, |deriv a v|≤A) (bd : ∀ v, |deriv b v|≤B)
    (locality : ∀ v, deriv b v=0 ∨ deriv a v=1) (u : IntrinsicH1 data Ω hc) :
    let ac := IntrinsicH1.smoothComposition data hc a ha a0
    let bc := IntrinsicH1.smoothComposition data hc b hb b0
    e.form hc u (bc u)=e.form hc (ac u) (bc u) := by
  intro ac bc
  have haC : Continuous ac := IntrinsicH1.smoothComposition_continuous data hc a ha a0 A hA ad
  have hbC : Continuous bc := IntrinsicH1.smoothComposition_continuous data hc b hb b0 B hB bd
  refine UniformSpace.Completion.induction_on u ?_ ?_
  · exact isClosed_eq ((e.form hc).continuous.clm_apply hbC) (((e.form hc).continuous.comp haC).clm_apply hbC)
  · intro w
    have heA := IntrinsicH1.smoothComposition_coe data hc a ha a0 A hA ad w
    have heB := IntrinsicH1.smoothComposition_coe data hc b hb b0 B hB bd w
    change ac w=_ at heA
    change bc w=_ at heB
    rw [heA,heB,e.form_coe,e.form_coe]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro q
    simp only [ContinuousIntrinsicWeightedCoefficient.density,EnergyGenerator.smoothComposition_gradient]
    rcases locality ((EnergyGenerator.toSmooth data hc w : M → ℝ) q) with he | he <;> simp [he]

private def upperGate (B v : ℝ) : ℝ := Real.smoothTransition (v-B)
private def highRepresentative (B v : ℝ) : ℝ := v*Real.smoothTransition ((4/B)*v-1)

private theorem gate_regular (B : ℝ) : ContDiff ℝ ∞ (upperGate B) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
private theorem rep_regular (B : ℝ) : ContDiff ℝ ∞ (highRepresentative B) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
private theorem gate_low {B v : ℝ} (h : v<B) : upperGate B =ᶠ[𝓝 v] (fun _ => 0) := by
  filter_upwards [gt_mem_nhds h] with w hw using Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hw.le)
private theorem gate_high {B v : ℝ} (h : B+1<v) : upperGate B =ᶠ[𝓝 v] (fun _ => 1) := by
  filter_upwards [lt_mem_nhds h] with w hw using Real.smoothTransition.one_of_one_le (by linarith)
private theorem rep_zero {B v : ℝ} (hB : 0<B) (hv : v≤B/4) : highRepresentative B v=0 := by
  have hlow : (4/B)*v-1≤0 := by
    rw [div_mul_eq_mul_div,sub_nonpos,div_le_iff₀ hB]
    linarith
  simp [highRepresentative,Real.smoothTransition.zero_of_nonpos hlow]
private theorem rep_high {B v : ℝ} (hB : 0<B) (hv : B/2<v) : highRepresentative B =ᶠ[𝓝 v] id := by
  filter_upwards [lt_mem_nhds hv] with w hw
  have he : 1≤(4/B)*w-1 := by
    rw [le_sub_iff_add_le,div_mul_eq_mul_div,le_div_iff₀ hB]
    linarith
  simp only [highRepresentative,Real.smoothTransition.one_of_one_le he,mul_one,id_eq]

private theorem slope_bound (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) (l r : ℝ)
    (lo : ∀ x<l, deriv v x=0) (hi : ∀ x>r, |deriv v x|≤1) :
    ∃ K≥(0:ℝ), ∀ x, |deriv v x|≤K := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=l) (b:=r)).exists_bound_of_continuousOn
    (hv.continuous_deriv (by simp)).continuousOn
  refine ⟨max 1 C,zero_le_one.trans (le_max_left _ _),?_⟩
  intro x
  rcases lt_or_ge x l with hx | hx
  · simpa only [lo x hx,abs_zero] using zero_le_one.trans (le_max_left (1:ℝ) C)
  rcases lt_or_ge r x with hr | hr
  · exact (hi x hr).trans (le_max_left _ _)
  · exact (hC x ⟨hx,hr⟩).trans (le_max_right _ _)

private theorem rep_generator {D : Set M} (data : SmoothInitialData M) (hc : IsCompact (closure (interior D)))
    (hd : IsCompact D) (Z : M → ℝ) (B : ℝ) (hZ : ContinuousOn Z D)
    (zero : ∀ q∈D \ interior D, Z q=0) (hs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ Z (interior D)) :
    ∃ g : EnergyGenerator data (interior D) hc,
      EqOn (EnergyGenerator.toSmooth data hc g : M → ℝ) (highRepresentative B ∘ Z) (interior D) := by
  let W := fun q => (4/B)*Z q
  let η := cutValueTest D W 1
  obtain ⟨_,support,sm⟩ := global_value_cutoff hd W 1 zero_lt_one
    ((continuousOn_const.mul hZ) : ContinuousOn W D)
    (fun q hq => by simp [W,zero q hq]) ((contMDiffOn_const.mul hs) : ContMDiffOn _ _ ∞ W (interior D))
  let φ := fun q => Z q*η q
  have inc : tsupport φ⊆tsupport η := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro q hq
    by_contra out
    exact hq (by simp [φ,image_eq_zero_of_notMem_tsupport out])
  have reg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ φ := by
    intro q
    by_cases hi : q∈interior D
    · exact ((hs q hi).contMDiffAt (isOpen_interior.mem_nhds hi)).mul (sm.contMDiffAt)
    · exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp (fun h => hi (support (inc h))))
  refine ⟨⟨φ,reg,inc.trans support⟩,?_⟩
  intro q hq
  change Z q*cutValueTest D W 1 q=highRepresentative B (Z q)
  simp [cutValueTest,interior_subset hq,W,highRepresentative]

private theorem identify_composition [SecondCountableTopology M] (data : SmoothInitialData M)
    (hint : ∀ q : M, (𝓡∂ 3).IsInteriorPoint q) {Ω : Set M} (ho : IsOpen Ω)
    (hc : IsCompact (closure Ω)) (u : IntrinsicH1 data Ω hc) (Z : M → ℝ)
    (rep : (IntrinsicH1.valueMap data hc u : M → ℝ)=ᵐ[data.volume.restrict Ω] Z)
    (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (a0 : a 0=0) (A : ℝ) (hA : 0≤A) (ad : ∀ v, |deriv a v|≤A)
    (g : EnergyGenerator data Ω hc) (hg : EqOn (EnergyGenerator.toSmooth data hc g : M → ℝ) (a ∘ Z) Ω) :
    IntrinsicH1.smoothComposition data hc a ha a0 u=(g : IntrinsicH1 data Ω hc) := by
  apply energy_eq_of_interior_value data hint ho hc
  rw [IntrinsicH1.valueMap_coe]
  filter_upwards [ae_restrict_of_ae (μ:=data.volume) (s:=Ω) (IntrinsicH1.smoothComposition_value_ae data hc a ha a0 A hA ad u),
    rep,ae_restrict_of_ae (μ:=data.volume) (s:=Ω) (EnergyGenerator.valueLp_ae data hc g),ae_restrict_mem ho.measurableSet]
    with q ha' hv hg' hq
  exact ha'.trans ((congrArg a hv).trans ((hg hq).symm.trans hg'.symm))

omit [T2Space M] in
private theorem gradient_zero_germ (data : SmoothInitialData M) (f : M → ℝ) (q : M)
    (h : f=ᶠ[𝓝 q] 0) : data.gradient f q=0 := by
  rw [data.gradient_eq_of_eventuallyEq h]
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  unfold SmoothInitialData.gradient
  simp only [mvfderiv_zero,map_zero]

/-- Absolute integrability of each of the three terms and the signed weak
identity for their sum with the Riemannian volume measure. -/
structure CutoffWorkBalance {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (Ω : Set Y) (principal drift source : Y → ℝ) : Prop where
  principal_integrable : IntegrableOn principal Ω μ
  drift_integrable : IntegrableOn drift Ω μ
  source_integrable : IntegrableOn source Ω μ
  work_zero : (∫ q in Ω, principal q+drift q+source q ∂μ)=0

/-- The original global variational equation gives the signed physical
cutoff integral. Every term uses the classical gradient of the prescribed
representative, including the weighted principal tensor in the first term. -/
theorem physical_global_cutoff_integrals [SecondCountableTopology M]
    {D : Set M} (hd : IsCompact D) (data : SmoothInitialData M) (p : OriginalProfileInput M)
    (B : ℝ) (hB : 0<B) (hint : ∀ q : M, (𝓡∂ 3).IsInteriorPoint q)
    (hZ : ContinuousOn p.prescribed D) (zero : ∀ q∈D \ interior D, p.prescribed q=0)
    (hs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ p.prescribed (interior D))
    (hc : IsCompact (closure (interior D))) (e : OriginalProfileEstimates data p (interior D))
    (u : IntrinsicH1 data (interior D) hc) (eqn : original_variational_balance_on_cut data p (interior D) hc e u)
    (rep : (IntrinsicH1.valueMap data hc u : M → ℝ)=ᵐ[data.volume.restrict (interior D)] p.prescribed) :
    let β := fun q => Real.smoothTransition (p.prescribed q-B)
    let A := IntrinsicFixedProfileSecondMap.principalTensor data p.prescribed p.function p.scale p.hscale
    let W := IntrinsicFixedProfileSecondMap.conformalWeight data p.prescribed p.function p.scale p.hscale
    let S := IntrinsicFixedProfileSecondMap.scalarLoad data p.prescribed p.function p.scale p.hscale p.homotopy
      p.delta p.capillarity p.epsilon p.penaltySize p.sourceWeight p.penaltyZero p.penaltyOne p.penalty
    let J := IntrinsicFixedProfileSecondMap.vectorLoad data p.prescribed p.function p.scale p.hscale p.homotopy
    CutoffWorkBalance data.volume (interior D)
      (fun q => 4*W q*A q (data.gradient p.prescribed q) (data.gradient β q))
      (fun q => data.metric.inner q (J q) (data.gradient β q)) (fun q => S q*β q) := by
  intro β A W S J
  let Z := p.prescribed
  let a := highRepresentative B
  let b := upperGate B
  let Ω := interior D
  have a0 : a 0=0 := rep_zero hB (by positivity)
  have b0 : b 0=0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have alow (x : ℝ) (hx : x<B/4) : a=ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [gt_mem_nhds hx] with y hy using rep_zero hB hy.le
  have ahigh (x : ℝ) (hx : B/2<x) : deriv a x=1 := (rep_high hB hx).deriv_eq.trans (deriv_id _)
  obtain ⟨A₀,hA₀,ad⟩ := slope_bound a (rep_regular B) (B/4) (B/2)
    (fun x hx => (alow x hx).deriv_eq.trans (deriv_const _ _))
    (fun x hx => by rw [ahigh x hx,abs_one])
  obtain ⟨B₀,hB₀,bd⟩ := slope_bound b (gate_regular B) B (B+1)
    (fun x hx => (gate_low hx).deriv_eq.trans (deriv_const _ _))
    (fun x hx => by rw [(gate_high hx).deriv_eq,deriv_const,abs_zero]; exact zero_le_one)
  have local' (x : ℝ) : deriv b x=0 ∨ deriv a x=1 := by
    by_cases hx : x<B
    · exact Or.inl ((gate_low hx).deriv_eq.trans (deriv_const _ _))
    · exact Or.inr (ahigh x (by linarith))
  obtain ⟨g,hg⟩ := rep_generator data hc hd Z B hZ zero hs
  obtain ⟨t,ht,weak⟩ := global_variational_high_cutoff hd data p B hB (fun q _ => hint q) hZ zero hs hc e u eqn
  have tv : EqOn (EnergyGenerator.toSmooth data hc t : M → ℝ) (b ∘ Z) Ω := by
    rw [ht]
    exact fun q hq => indicator_of_mem (interior_subset hq) _
  have first := identify_composition data hint isOpen_interior hc u Z rep a (rep_regular B) a0 A₀ hA₀ ad g hg
  have second := identify_composition data hint isOpen_interior hc u Z rep b (gate_regular B) b0 B₀ hB₀ bd t tv
  have form := localize_form data hc e.coefficient a b (rep_regular B) (gate_regular B) a0 b0 A₀ B₀ hA₀ hB₀ ad bd local' u
  dsimp only at form
  rw [first,second,e.coefficient.form_coe] at form
  let G : M → ℝ := EnergyGenerator.toSmooth data hc g
  let U : M → ℝ := EnergyGenerator.toSmooth data hc t
  have sameGradient (q : M) (hq : q∈Ω) : data.gradient U q=data.gradient β q := by
    apply data.gradient_eq_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds hq] with y hy using tv hy
  have densityMatch (q : M) (hq : q∈Ω) : e.coefficient.density G U q=e.coefficient.density Z β q := by
    have hn : Ω∈𝓝 q := isOpen_interior.mem_nhds hq
    have cont : ContinuousAt Z q := hs.continuousOn.continuousAt hn
    rw [ContinuousIntrinsicWeightedCoefficient.density,ContinuousIntrinsicWeightedCoefficient.density,sameGradient q hq]
    by_cases low : Z q<B
    · have near : β=ᶠ[𝓝 q] 0 := (gate_low low).comp_tendsto cont.tendsto
      rw [gradient_zero_germ data β q near]
      simp
    · have hg' : G=ᶠ[𝓝 q] (a ∘ Z) := by filter_upwards [hn] with y hy using hg hy
      have near : G=ᶠ[𝓝 q] Z := hg'.trans
        ((rep_high hB (show B/2<Z q by linarith)).comp_tendsto cont.tendsto)
      rw [data.gradient_eq_of_eventuallyEq near]
  have identity : e.coefficient.pairing hc g t=∫ q in Ω, e.coefficient.density Z β q ∂data.volume := by
    change (∫ q, e.coefficient.density G U q ∂data.volume)=_
    calc
      _ = ∫ q in Ω, e.coefficient.density G U q ∂data.volume := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro q hq
        have out := generator_zero_near_artificial_boundary (EnergyGenerator.toSmooth data hc t) hq
        simp only [ContinuousIntrinsicWeightedCoefficient.density,gradient_zero_germ data U q out,map_zero,mul_zero]
      _ = _ := setIntegral_congr_fun isOpen_interior.measurableSet densityMatch
  rw [form,identity] at weak
  let load : ContinuousIntrinsicMixedLoad data Ω := {
    bulk := Ω.indicator (fun q => -S q)
    bulk_memLp := e.source_mem
    drift := fun q => -J q
    drift_continuous := fun q hq => (e.drift_regular q hq).neg_section
    drift_memLp := e.drift_mem }
  have ip : IntegrableOn (e.coefficient.density Z β) Ω data.volume :=
    (e.coefficient.density_integrable hc g t).integrableOn.congr ((ae_restrict_mem isOpen_interior.measurableSet).mono densityMatch)
  have idrift : IntegrableOn (fun q => data.metric.inner q (J q) (data.gradient β q)) Ω data.volume := by
    apply (load.driftDensity_integrable hc t).neg.integrableOn.congr
    filter_upwards [ae_restrict_mem (μ:=data.volume) isOpen_interior.measurableSet] with q hq
    change -(data.metric.inner q (-J q) (data.gradient U q))=_
    rw [sameGradient q hq,map_neg,neg_apply,neg_neg]
  have isource : IntegrableOn (fun q => S q*β q) Ω data.volume := by
    apply (load.bulkDensity_integrable hc t).neg.integrableOn.congr
    filter_upwards [ae_restrict_mem (μ:=data.volume) isOpen_interior.measurableSet] with q hq
    change -(Ω.indicator (fun y => -S y) q*U q)=_
    have same : U q=β q := tv hq
    rw [indicator_of_mem hq,same,neg_mul,neg_neg]
  have result : CutoffWorkBalance data.volume Ω (e.coefficient.density Z β)
      (fun q => data.metric.inner q (J q) (data.gradient β q)) (fun q => S q*β q) := by
    refine ⟨ip,idrift,isource,?_⟩
    let drift := fun q => data.metric.inner q (J q) (data.gradient β q)
    let source := fun q => S q*β q
    have ipd : Integrable (fun q => e.coefficient.density Z β q+drift q) (data.volume.restrict Ω) := ip.add idrift
    rw [integral_add ipd isource,integral_add ip idrift]
    change (∫ q in Ω, e.coefficient.density Z β q ∂data.volume) =
      -(∫ q in Ω, source q ∂data.volume)-(∫ q in Ω, drift q ∂data.volume) at weak
    change (∫ q in Ω, e.coefficient.density Z β q ∂data.volume) +
      (∫ q in Ω, drift q ∂data.volume)+(∫ q in Ω, source q ∂data.volume)=0
    rw [weak]
    ring
  have coeff : e.coefficient.density Z β =
      fun q => 4*W q*A q (data.gradient p.prescribed q) (data.gradient β q) := by
    funext q
    simp only [ContinuousIntrinsicWeightedCoefficient.density,e.weight_eq,e.tensor_eq,W,A,Z]
  rwa [coeff] at result

/-- The two physical end charts supply the required topology, and the regular
variational fixed point supplies the energy class and its value representative. -/
theorem two_end_variational_cutoff_integrals (c b : SmoothCoordinateChart M)
    (compact : ∀ R T : ℝ, IsCompact (OuterAtlas.twoEndTruncation c b R T))
    (data : SmoothInitialData M) (p : OriginalProfileInput M) (R T B : ℝ) (hB : 0<B)
    (hint : ∀ q : M, (𝓡∂ 3).IsInteriorPoint q) :
    let D := OuterAtlas.twoEndTruncation c b R T
    RegularVariationalCut data p D → ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ p.prescribed (interior D) →
    let β := fun q => Real.smoothTransition (p.prescribed q-B)
    let A := IntrinsicFixedProfileSecondMap.principalTensor data p.prescribed p.function p.scale p.hscale
    let W := IntrinsicFixedProfileSecondMap.conformalWeight data p.prescribed p.function p.scale p.hscale
    let S := IntrinsicFixedProfileSecondMap.scalarLoad data p.prescribed p.function p.scale p.hscale p.homotopy
      p.delta p.capillarity p.epsilon p.penaltySize p.sourceWeight p.penaltyZero p.penaltyOne p.penalty
    let J := IntrinsicFixedProfileSecondMap.vectorLoad data p.prescribed p.function p.scale p.hscale p.homotopy
    CutoffWorkBalance data.volume (interior D)
      (fun q => 4*W q*A q (data.gradient p.prescribed q) (data.gradient β q))
      (fun q => data.metric.inner q (J q) (data.gradient β q)) (fun q => S q*β q) := by
  intro D sol hs
  let : SecondCountableTopology M := two_end_second_countable c b compact
  obtain ⟨hc,e,u,eqn,rep⟩ := sol.energy_solution
  exact physical_global_cutoff_integrals (compact R T) data p B hB hint sol.second_regular.continuousOn
    (fun q hq => (sol.zero q hq).2) hs hc e u eqn rep

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.physical_global_cutoff_integrals
#print axioms JSPPenrose.FixedProfileJet.two_end_variational_cutoff_integrals
