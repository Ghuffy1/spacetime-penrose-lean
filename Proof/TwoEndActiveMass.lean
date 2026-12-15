import PhysicalFrameCutoff
import C1HighGate
import ProfileEstimates.UniformInteriorPenalty

/-! The starting integral in (15) on the active tensor stage, from the
original weak equation and closed height floor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Filter MeasureTheory Set Manifold OuterAtlas ManifoldMixedGraph SmoothCoordinateChart CoupledWarp ClosedFloorEstimates
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
local instance massMeas : MeasurableSpace M := borel M
local instance massBorel : BorelSpace M := ⟨rfl⟩

omit [T2Space M] in
private theorem data_on_active_path (data : SmoothInitialData M) {s : ℝ} (hs : s≤1) :
    ProfileHomotopy.dataAt data s=data := by
  have h : (ProfileHomotopy.dataAt data s).secondFundamentalForm=data.secondFundamentalForm := by
    funext q
    rw [ProfileHomotopy.dataAt_tensor,ProfileHomotopy.tensorFactor_eq_one_of_le_one hs,one_smul]
  have equal (a b : SmoothInitialData M) (g : a.metric=b.metric) (k : a.secondFundamentalForm=b.secondFundamentalForm) : a=b := by
    cases a
    cases b
    cases g
    cases k
    rfl
  exact equal _ _ rfl h

omit [T2Space M] in
private theorem starting_jet_height (data : SmoothInitialData M) (D : Set M) (F Z : M → ℝ) (n : ℝ) (hn : 0<n)
    (c : SmoothCoordinateChart M) (x : SpatialPoint) (hx : x∈c.chart.target) (hg : c.metricInCoordinates data x=1)
    (hi : c.chart.symm x∈interior D) (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) F (c.chart.symm x)) :
    let j := joinChartJet (c.metricInCoordinates data) (F ∘ c.chart.symm) (Z ∘ c.chart.symm) x
    height 1 n hn j=truncationHeight data D F Z n hn (c.chart.symm x) := by
  intro j
  have sq := (chart_slope_eq_coordinate_jet c data (F ∘ c.chart.symm) (Z ∘ c.chart.symm) x hx).symm.trans
    (c.profileSlopeSquareInChart_eq_tangentNorm_sq data F hx hf)
  simp only [hg,inv_one] at sq
  rw [truncationHeight_eq_interior data D F Z n hn hi]
  exact congrArg (fun v => profileHeight n hn (Z (c.chart.symm x),v))
    ((congrArg Real.sqrt sq).trans (Real.sqrt_sq (data.tangentNorm_nonneg _ _)))

set_option maxHeartbeats 900000 in
/-- With a positive source floor on a compact patch, (15) follows from the
actual regular variational fixed point. Its constant precedes both end
radii, the homotopy parameter on [0,1], and the individual fields. Here
X=exp(4(Z-height)) is the positive square root of the graph denominator. -/
private theorem two_end_mass_from_cutoff_balance (data : SmoothInitialData M) (core : Set M) (hc : IsCompact core)
    (support : ∀ q∉core, data.secondFundamentalForm q=0) (c b : SmoothCoordinateChart M)
    (hint : ∀ q : M, (𝓡∂ 3).IsInteriorPoint q) (n δ τ ε size r : ℝ) (hn : 0<n)
    (hδ : 0<δ) (hτ : 0<τ) (hzs : 0≤size) (hr : 0<r) (penalty : ℝ → ℝ)
    (hp : ∀ t, 0≤penalty t ∧ penalty t≤1) (off : ∀ t, 1≤t → penalty t=0) :
    ∃ A>(0:ℝ), ∃ L≥(0:ℝ), ∀ (R T s : ℝ), s∈Icc (0:ℝ) 1 → ∀ (F Z ρ P₀ P₁ : M → ℝ),
      let D := twoEndTruncation c b R T
      let p := reflectedDirichletInput F Z n s δ τ ε size hn ρ P₀ P₁ penalty
      RegularVariationalCut (ProfileHomotopy.dataAt data s) p D →
      (∀ B>(0:ℝ), let work := physicalTestWork data p (fun q => Real.smoothTransition (Z q-B))
        IntegrableOn work (interior D) data.volume ∧ (∫ q in interior D, work q ∂data.volume)=0) →
      let H := truncationHeight data D F Z n hn
      (∀ q∈D, -ε≤H q ∧ 0≤ρ q ∧ P₀ q∈Icc (0:ℝ) 1 ∧ P₁ q∈Icc (0:ℝ) 1) →
      ∀ patch : Set M, IsCompact patch → patch⊆interior D → (∀ q∈patch, r≤ρ q) →
      let X := fun q => Real.exp (4*(Z q-H q))
      let density := fun q => X q^2+X q*Real.exp (2*Z q)
      IntegrableOn density patch data.volume ∧ (∫ q in patch, density q ∂data.volume)≤A*(data.volume patch).toReal+L := by
  obtain ⟨B,hB,C,hC,tailEstimate⟩ := exists_active_drift_tail_estimate n δ τ ε size (2*size) hn hδ hτ penalty hp off
  obtain ⟨A,hA,a,ha,start⟩ := root_density_from_cutoff_tail B n δ τ (-ε) r hn hδ hτ hr
  obtain ⟨N,hN,_,_,tensorBound⟩ := exists_weighted_compact_tensor_bounds data core hc support (fun _ => 1)
    continuous_const (fun _ => zero_lt_one)
  let cost := core.indicator (fun _ => N)
  have icost : Integrable cost data.volume := (integrable_indicator_iff hc.measurableSet).mpr
    (integrableOn_const (data.volume_compact_lt_top hc).ne)
  have nc (q : M) : 0≤cost q := indicator_nonneg (fun _ _ => hN) _
  have ci : 0≤∫ q, cost q ∂data.volume := integral_nonneg nc
  refine ⟨A,hA,a*(C*∫ q, cost q ∂data.volume),mul_nonneg ha.le (mul_nonneg hC ci),?_⟩
  intro R T s path F Z ρ P₀ P₁ D p sol test H geom patch hpatch inside positive X density
  rw [data_on_active_path data path.2] at sol
  let Ω := interior D
  let β := fun q => Real.smoothTransition (Z q-B)
  let P := IntrinsicFixedProfileSecondMap.principalTensor data Z F n hn
  let W := IntrinsicFixedProfileSecondMap.conformalWeight data Z F n hn
  let J := IntrinsicFixedProfileSecondMap.vectorLoad data Z F n hn s
  let S := IntrinsicFixedProfileSecondMap.scalarLoad data Z F n hn s δ τ ε size ρ P₀ P₁ penalty
  let work := fun q => 4*W q*P q (data.gradient Z q) (data.gradient β q)+
    data.metric.inner q (J q) (data.gradient β q)+S q*β q
  obtain ⟨wi,wz⟩ : IntegrableOn work Ω data.volume ∧ (∫ q in Ω, work q ∂data.volume)=0 := test B hB
  let major := fun q => work q+C*cost q
  have mi : IntegrableOn major Ω data.volume := wi.add (icost.const_mul C).integrableOn
  have point (q : M) (hq : q∈Ω) : 0≤major q ∧ (r≤ρ q → density q≤A+a*major q) := by
    have qD := interior_subset hq
    have f : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F q := (sol.first_regular q qD).contMDiffAt (mem_interior_iff_mem_nhds.mp hq)
    have z : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z q := (sol.second_regular q qD).contMDiffAt (mem_interior_iff_mem_nhds.mp hq)
    obtain ⟨ch,_,target,back,_,_,metric,normal,axis⟩ :=
      exists_slope_aligned_normal_chart data F q (hint q) (f.mdifferentiableAt (by norm_num))
    let j := joinChartJet (ch.metricInCoordinates data) (F ∘ ch.chart.symm) (Z ∘ ch.chart.symm) 0
    let K := ch.tensorInCoordinates data 0
    have f' : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (ch.chart.symm 0) := back ▸ f
    have z' : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z (ch.chart.symm 0) := back ▸ z
    have hh : height 1 n hn j=H q :=
      (starting_jet_height data D F Z n hn ch 0 target metric (back ▸ hq) (f'.mdifferentiableAt (by norm_num))).trans (congrArg H back)
    have eqWork : work q=scalarCutoffWork B n hn s δ τ ε size (ρ q) (P₀ q) (P₁ q) penalty K j := by
      have eq := physical_cutoff_in_normal_chart ch data F Z n s δ τ ε size B hn ρ P₀ P₁ penalty 0 target metric f' z'
      change work (ch.chart.symm 0)=scalarCutoffWork B n hn s δ τ ε size
        (ρ (ch.chart.symm 0)) (P₀ (ch.chart.symm 0)) (P₁ (ch.chart.symm 0)) penalty K j at eq
      rwa [back] at eq
    have kt : tensorNormSq 1 K≤cost q := by
      by_cases hin : q∈core
      · have bound := (tensorBound ch 0 target metric normal 1 (by norm_num)).1
        simpa only [cost,indicator_of_mem hin,one_smul,mul_one,K] using bound
      · have k0 : K=0 := by
          ext i l
          change data.secondFundamentalForm (ch.chart.symm 0) _ _=0
          rw [back,support q hin]
          rfl
        simp [cost,hin,k0,tensorNormSq_one]
    have ax (i : SpatialIndex) (hi : i≠0) : j.2.2.1 i=0 := axis i hi
    have sk (i l : SpatialIndex) : K i l=K l i := ch.tensorInCoordinates_symmetric data 0 i l
    have sh (i l : SpatialIndex) : j.2.2.2 i l=j.2.2.2 l i := chart_jet_hessian_symmetric ch data _ _ 0
      (f'.comp 0 ((ch.inverse_smooth.contMDiffAt (ch.chart.open_target.mem_nhds target)).of_le (by norm_num))).contDiffAt i l
    have value : j.1=Z q := congrArg Z back
    clear_value K j
    obtain ⟨floor,source,h₀,h₁⟩ := geom q qD
    have hf : -ε≤height 1 n hn j := hh.trans_ge floor
    have oneD : 1≤denominator 1 n hn j :=
      le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (le_max_left _ _))
    have invD := inv_pos.mpr (denominator_pos 1 n hn j)
    have frac : (1-(denominator 1 n hn j)⁻¹)∈Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr ((inv_le_one₀ (denominator_pos _ _ _ _)).mpr oneD),sub_le_self _ invD.le⟩
    have charge : size*(P₀ q+(1-(denominator 1 n hn j)⁻¹)*P₁ q)∈Icc (0:ℝ) (2*size) := by
      refine ⟨mul_nonneg hzs (add_nonneg h₀.1 (mul_nonneg frac.1 h₁.1)),?_⟩
      have hmul := mul_le_mul frac.2 h₁.2 h₁.1 zero_le_one
      linarith only [mul_le_mul_of_nonneg_left (add_le_add h₀.2 hmul) hzs]
    obtain ⟨nonneg,high⟩ := tailEstimate K j s (ρ q) (P₀ q) (P₁ q) path hf ax sk sh source charge
    have ub : highValueTail B n hn δ τ (ρ q) K j≤major q := high.trans
      (add_le_add eqWork.symm.le (mul_le_mul_of_nonneg_left kt hC))
    refine ⟨nonneg.trans ub,?_⟩
    intro hpq
    have qpos : 0≤quadratic 1 K n hn j := by
      apply le_trans _ (orthonormal_axial_quadratic_controls_height K n hn j ax sk sh)
      positivity
    have root : Real.sqrt (denominator 1 n hn j)=X q := by
      have eq := profileRootDenominator_eq_exp (le_max_left _ _ : 0≤slopeNormSq 1 j) (height_eq_residual 1 n hn j)
      change Real.sqrt (denominator 1 n hn j)=Real.exp (4*(j.1-height 1 n hn j)) at eq
      simpa only [hh,value,X] using eq
    have square : X q^2=denominator 1 n hn j := root ▸ Real.sq_sqrt (denominator_pos _ _ _ _).le
    have de : density q=rootStartingDensity n hn j := by
      simp only [density,square,rootStartingDensity,root,value]
    rw [de]
    exact (start j K (ρ q) hf hpq qpos).trans (add_le_add (le_refl A) (mul_le_mul_of_nonneg_left ub ha.le))
  have zc : ContinuousOn Z Ω := sol.second_regular.continuousOn.mono interior_subset
  have hcont : ContinuousOn H Ω := by
    apply (truncationHeight_continuousOn data Ω F Z n hn isOpen_interior.uniqueMDiffOn
      ((sol.first_regular.of_le (by norm_num)).mono interior_subset) zc).congr
    intro q hq
    have openΩ : IsOpen Ω := isOpen_interior
    have inner : q∈interior Ω := by rwa [openΩ.interior_eq]
    rw [show H=truncationHeight data D F Z n hn from rfl,truncationHeight_eq_interior data D F Z n hn hq,
      truncationHeight_eq_interior data Ω F Z n hn inner]
  have xc : ContinuousOn X Ω := Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (zc.sub hcont))
  have dc : ContinuousOn density patch := ((xc.pow 2).add (xc.mul
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul zc)))).mono inside
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  have di : IntegrableOn density patch data.volume := dc.integrableOn_compact hpatch
  have mi' := mi.mono_set inside
  have ia : IntegrableOn (fun _ : M => A) patch data.volume := integrableOn_const (data.volume_compact_lt_top hpatch).ne
  have imaj : IntegrableOn (fun q => A+a*major q) patch data.volume := ia.add (mi'.const_mul a)
  have toMajor := integral_mono_ae di imaj ((ae_restrict_mem hpatch.measurableSet).mono fun q hq =>
    (point q (inside hq)).2 (positive q hq))
  have total := setIntegral_mono_set mi ((ae_restrict_mem isOpen_interior.measurableSet).mono fun q hq => (point q hq).1)
    (Filter.Eventually.of_forall inside : patch≤ᵐ[data.volume] Ω)
  change (∫ q in patch, major q ∂data.volume)≤∫ q in Ω, work q+C*cost q ∂data.volume at total
  rw [integral_add wi (icost.const_mul C).integrableOn,wz,zero_add,integral_const_mul] at total
  have bound := total.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral icost (Filter.Eventually.of_forall nc)) hC)
  rw [integral_add ia (mi'.const_mul a),integral_const,integral_const_mul] at toMajor
  simp only [measureReal_def,Measure.restrict_apply_univ,smul_eq_mul] at toMajor
  exact ⟨di,by linarith only [toMajor,mul_le_mul_of_nonneg_left bound ha.le]⟩

/-- Equation (15) for an interior-smooth representative, without continuity
assumptions on the external weights. -/
theorem two_end_active_starting_mass (data : SmoothInitialData M) (core : Set M) (hc : IsCompact core)
    (support : ∀ q∉core, data.secondFundamentalForm q=0) (c b : SmoothCoordinateChart M)
    (compact : ∀ R T : ℝ, IsCompact (twoEndTruncation c b R T))
    (hint : ∀ q : M, (𝓡∂ 3).IsInteriorPoint q) (n δ τ ε size r : ℝ) (hn : 0<n)
    (hδ : 0<δ) (hτ : 0<τ) (hzs : 0≤size) (hr : 0<r) (penalty : ℝ → ℝ)
    (hp : ∀ t, 0≤penalty t ∧ penalty t≤1) (off : ∀ t, 1≤t → penalty t=0) :
    ∃ A>(0:ℝ), ∃ L≥(0:ℝ), ∀ (R T s : ℝ), s∈Icc (0:ℝ) 1 → ∀ (F Z ρ P₀ P₁ : M → ℝ),
      let D := twoEndTruncation c b R T
      let p := reflectedDirichletInput F Z n s δ τ ε size hn ρ P₀ P₁ penalty
      RegularVariationalCut (ProfileHomotopy.dataAt data s) p D → ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ Z (interior D) →
      let H := truncationHeight data D F Z n hn
      (∀ q∈D, -ε≤H q ∧ 0≤ρ q ∧ P₀ q∈Icc (0:ℝ) 1 ∧ P₁ q∈Icc (0:ℝ) 1) →
      ∀ patch : Set M, IsCompact patch → patch⊆interior D → (∀ q∈patch, r≤ρ q) →
      let X := fun q => Real.exp (4*(Z q-H q))
      let density := fun q => X q^2+X q*Real.exp (2*Z q)
      IntegrableOn density patch data.volume ∧ (∫ q in patch, density q ∂data.volume)≤A*(data.volume patch).toReal+L := by
  obtain ⟨A,hA,L,hL,estimate⟩ := two_end_mass_from_cutoff_balance data core hc support c b hint n δ τ ε size r
    hn hδ hτ hzs hr penalty hp off
  refine ⟨A,hA,L,hL,?_⟩
  intro R T s path F Z ρ P₀ P₁ D p sol smooth
  apply estimate R T s path F Z ρ P₀ P₁ sol
  intro B hB
  rw [data_on_active_path data path.2] at sol
  have result := two_end_variational_cutoff_integrals c b compact data p R T B hB hint sol smooth
  exact ⟨(result.principal_integrable.add result.drift_integrable).add result.source_integrable,result.work_zero⟩

/-- Equation (15) with only the regularity of the original variational cut
when the prescribed source and penalty weights are continuous. -/
theorem two_end_C1_starting_mass (data : SmoothInitialData M) (core : Set M) (hc : IsCompact core)
    (support : ∀ q∉core, data.secondFundamentalForm q=0) (c b : SmoothCoordinateChart M)
    (compact : ∀ R T : ℝ, IsCompact (twoEndTruncation c b R T))
    (hint : ∀ q : M, (𝓡∂ 3).IsInteriorPoint q) (n δ τ ε size r : ℝ) (hn : 0<n)
    (hδ : 0<δ) (hτ : 0<τ) (hzs : 0≤size) (hr : 0<r) (penalty : ℝ → ℝ)
    (continuousPenalty : Continuous penalty) (hp : ∀ t, 0≤penalty t ∧ penalty t≤1) (off : ∀ t, 1≤t → penalty t=0) :
    ∃ A>(0:ℝ), ∃ L≥(0:ℝ), ∀ (R T s : ℝ), s∈Icc (0:ℝ) 1 → ∀ (F Z ρ P₀ P₁ : M → ℝ),
      let D := twoEndTruncation c b R T
      let p := reflectedDirichletInput F Z n s δ τ ε size hn ρ P₀ P₁ penalty
      RegularVariationalCut (ProfileHomotopy.dataAt data s) p D →
      Continuous ρ → Continuous P₀ → Continuous P₁ →
      let H := truncationHeight data D F Z n hn
      (∀ q∈D, -ε≤H q ∧ 0≤ρ q ∧ P₀ q∈Icc (0:ℝ) 1 ∧ P₁ q∈Icc (0:ℝ) 1) →
      ∀ patch : Set M, IsCompact patch → patch⊆interior D → (∀ q∈patch, r≤ρ q) →
      let X := fun q => Real.exp (4*(Z q-H q))
      let density := fun q => X q^2+X q*Real.exp (2*Z q)
      IntegrableOn density patch data.volume ∧ (∫ q in patch, density q ∂data.volume)≤A*(data.volume patch).toReal+L := by
  obtain ⟨A,hA,L,hL,estimate⟩ := two_end_mass_from_cutoff_balance data core hc support c b hint n δ τ ε size r
    hn hδ hτ hzs hr penalty hp off
  refine ⟨A,hA,L,hL,?_⟩
  intro R T s path F Z ρ P₀ P₁ D p sol hρ h₀ h₁
  apply estimate R T s path F Z ρ P₀ P₁ sol
  intro B hB
  rw [data_on_active_path data path.2] at sol
  exact two_end_C1_high_cutoff c b compact data p R T B hB hint hρ h₀ h₁ continuousPenalty sol

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.two_end_active_starting_mass
#print axioms JSPPenrose.FixedProfileJet.two_end_C1_starting_mass
