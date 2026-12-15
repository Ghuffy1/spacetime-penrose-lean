module
public import PhysicalRootEnergy

/-! The two weighted starting integrals in (15) from the high-value cutoff work. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open CoupledWarp ClosedFloorEstimates Set Filter MeasureTheory

def rootStartingDensity (n : ℝ) (hn : 0<n) (j : Input) : ℝ :=
  denominator 1 n hn j + Real.sqrt (denominator 1 n hn j)*Real.exp (2*j.1)

/-- Both terms in (15) are bounded by a constant plus a fixed multiple of
the actual source on the high set. The constants precede the jet. -/
theorem root_density_from_cutoff_tail (M n δ τ floor r : ℝ) (hn : 0<n) (hδ : 0<δ) (hτ : 0<τ) (hr : 0<r) :
    ∃ A>(0:ℝ), ∃ B>(0:ℝ), ∀ (j : Input) (K : CovariantTensor) (ρ : ℝ),
      floor≤height 1 n hn j → r≤ρ → 0≤quadratic 1 K n hn j →
      rootStartingDensity n hn j≤A+B*highValueTail M n hn δ τ ρ K j := by
  let c := min r (δ*τ/(2*Real.exp 1))
  let low := profileLapse n floor
  let e := Real.exp (2*floor)
  let Xmax := Real.exp (4*(M+1-floor))
  have hlow : 0<low := profileLapse_pos _ _
  have he : 0<e := Real.exp_pos _
  have hc : 0<c := lt_min hr (by positivity)
  have hxmax : 0<Xmax := Real.exp_pos _
  let A := Xmax^2+Xmax*Real.exp (2*(M+1))
  let B := (c*e*low)⁻¹+(c*low)⁻¹
  have hA : 0<A := by dsimp [A]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  refine ⟨A,hA,B,hB,?_⟩
  intro j K ρ hf hρ hQ
  let t := height 1 n hn j
  let ℓ := profileLapse n t
  let q := slopeNormSq 1 j
  let X := Real.sqrt (denominator 1 n hn j)
  let cap := profileCapillarySlope n t q
  have hq : 0≤q := le_max_left _ _
  have hx1 : 1≤X := Real.sqrt_one.symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (sq_nonneg ℓ) hq)))
  have hx := zero_lt_one.trans_le hx1
  have square : X^2=denominator 1 n hn j := Real.sq_sqrt (denominator_pos _ _ _ _).le
  have algebra := profileRootDenominator_eq_exp hq (height_eq_residual 1 n hn j)
  change X=Real.exp (4*(j.1-t)) at algebra
  have ht : t≤j.1 := by
    have h := Real.exp_le_exp.mp (show Real.exp 0≤Real.exp (4*(j.1-t)) from Real.exp_zero.trans_le (hx1.trans_eq algebra))
    linarith only [h]
  change denominator 1 n hn j+X*Real.exp (2*j.1)≤_
  rw [←square]
  by_cases high : M+1≤j.1
  · let tail := highValueTail M n hn δ τ ρ K j
    have capid : ℓ*cap=X-X⁻¹ := by
      change ℓ*profileCapillarySlope n t q=_
      rw [profileCapillarySlope_eq_root_difference n t hq]
      change ℓ*((X-X⁻¹)/ℓ)=_
      exact (mul_div_assoc ℓ (X-X⁻¹) ℓ).symm.trans (mul_div_cancel_left₀ _ (show ℓ≠0 from (profileLapse_pos n t).ne'))
    have cℓ : c*ℓ≤δ*τ/2 := calc
      _ ≤ (δ*τ/(2*Real.exp 1))*Real.exp 1 := mul_le_mul (min_le_right _ _)
        (profileLapse_le_exp_one hn t) (profileLapse_pos _ _).le (by positivity)
      _ = _ := by field_simp
    have hcap : 0≤cap := div_nonneg (mul_nonneg (profileLapse_pos _ _).le hq) hx.le
    have hcx : c*X≤ρ+δ*τ*cap/2 := by
      have hdiff : c*(X-X⁻¹)≤δ*τ*cap/2 := by
        rw [←capid]
        linarith only [mul_le_mul_of_nonneg_right cℓ hcap]
      linarith only [hdiff, (min_le_left _ _ : c≤r).trans hρ,
        mul_le_mul_of_nonneg_left ((inv_le_one₀ hx).mpr hx1) hc.le]
    have htail : c*Real.exp (2*t)*ℓ*X^2≤tail := by
      simp only [tail,highValueTail,high,ite_true]
      change _ ≤ (Real.exp (2*t)*ℓ*X)*(δ*quadratic 1 K n hn j+ρ+δ*τ*cap/2)
      have pos : 0≤Real.exp (2*t)*ℓ*X := mul_nonneg (mul_nonneg (Real.exp_pos _).le (profileLapse_pos _ _).le) hx.le
      have h : c*X≤δ*quadratic 1 K n hn j+ρ+δ*τ*cap/2 := by linarith only [hcx,mul_nonneg hδ.le hQ]
      linarith only [mul_le_mul_of_nonneg_left h pos]
    have hl : low≤ℓ := profileLapse_monotone hn.le hf
    have het : e≤Real.exp (2*t) := Real.exp_le_exp.mpr (by linarith only [hf])
    have smaller := mul_le_mul het hl hlow.le (Real.exp_pos _).le
    have hd : c*e*low*X^2≤tail :=
      (show c*e*low*X^2≤c*Real.exp (2*t)*ℓ*X^2 by
        linarith only [mul_le_mul_of_nonneg_left smaller (mul_nonneg hc.le (sq_nonneg X))]).trans htail
    have ze : Real.exp (2*j.1)≤Real.exp (2*t)*X := by
      rw [algebra,←Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [ht])
    have haux := mul_le_mul hl ze (Real.exp_pos _).le (profileLapse_pos _ _).le
    have hz : c*low*(X*Real.exp (2*j.1))≤tail :=
      (show c*low*(X*Real.exp (2*j.1))≤c*Real.exp (2*t)*ℓ*X^2 by
        linarith only [mul_le_mul_of_nonneg_left haux (mul_nonneg hc.le hx.le)]).trans htail
    have d := (le_div_iff₀ (mul_pos (mul_pos hc he) hlow)).mpr (hd.trans_eq' (mul_comm _ _))
    have z := (le_div_iff₀ (mul_pos hc hlow)).mpr (hz.trans_eq' (mul_comm _ _))
    change X^2+X*Real.exp (2*j.1) ≤ A+B*tail
    dsimp only [B]
    rw [div_eq_mul_inv] at d z
    linarith only [d,z,hA.le]
  · simp only [highValueTail,high,ite_false,mul_zero,add_zero]
    have hz : j.1≤M+1 := (lt_of_not_ge high).le
    have hX : X≤Xmax := algebra.trans_le (Real.exp_le_exp.mpr (by dsimp only [t] at *; linarith only [hz,hf]))
    have hE := Real.exp_le_exp.mpr (show 2*j.1≤2*(M+1) by linarith only [hz])
    exact add_le_add (pow_le_pow_left₀ hx.le hX 2) (mul_le_mul hX hE (Real.exp_pos _).le hxmax.le)

/-- Integrating the high cutoff gives the local bound on both physical
densities on every measurable finite-volume patch with a positive source
floor. The same threshold works for every solution and all 0 ≤ s ≤ 3. -/
theorem physical_starting_mass_of_cutoff (n δ τ ε size P r : ℝ) (hn : 0<n) (hδ : 0<δ)
    (hτ : 0<τ) (hr : 0<r) (penalty : ℝ → ℝ) (hp : ∀ a, 0≤penalty a ∧ penalty a≤1)
    (off : ∀ a, 1≤a → penalty a=0) {Y : Type*} [MeasurableSpace Y] :
    ∃ M>(0:ℝ), ∃ A>(0:ℝ), ∃ B≥(0:ℝ), ∀ (μ : Measure Y)
      (K : Y → CovariantTensor) (j : Y → Input) (s : ℝ) (ρ P₀ P₁ : Y → ℝ)
      (patch : Set Y), MeasurableSet patch → μ patch<⊤ → s∈Icc (0:ℝ) 3 →
      (∀ᵐ x ∂μ, -ε≤height 1 n hn (j x) ∧ (∀ i≠(0:SpatialIndex), (j x).2.2.1 i=0) ∧
        (∀ i m, K x i m=K x m i) ∧ (∀ i m, (j x).2.2.2 i m=(j x).2.2.2 m i) ∧
        0≤ρ x ∧ size*(P₀ x+(1-(denominator 1 n hn (j x))⁻¹)*P₁ x)∈Icc 0 P) →
      (∀ᵐ x ∂μ.restrict patch, r≤ρ x) →
      let tail := fun x => highValueTail M n hn δ τ (ρ x) (K x) (j x)
      let work := fun x => scalarCutoffWork M n hn s δ τ ε size (ρ x) (P₀ x) (P₁ x) penalty (K x) (j x)
      let density := fun x => rootStartingDensity n hn (j x)
      AEStronglyMeasurable tail μ → Integrable work μ → Integrable (fun x => tensorNormSq 1 (K x)) μ →
      (∫ x, work x ∂μ)=0 → AEStronglyMeasurable density (μ.restrict patch) →
      IntegrableOn density patch μ ∧ (∫ x in patch, density x ∂μ) ≤
        A*(μ patch).toReal+B*(∫ x, tensorNormSq 1 (K x) ∂μ) := by
  obtain ⟨M,hM,C,hC,hw⟩ := exists_active_drift_tail_estimate n δ τ ε size P hn hδ hτ penalty hp off
  obtain ⟨A,hA,b,hb,compare⟩ := root_density_from_cutoff_tail M n δ τ (-ε) r hn hδ hτ hr
  refine ⟨M,hM,A,hA,b*C,mul_nonneg hb.le hC,?_⟩
  intro μ K j s ρ P₀ P₁ patch hpatch hfinite path geom hlo tail work density htm hwi hKi bal hm
  let : IsFiniteMeasure (μ.restrict patch) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hpoint : ∀ᵐ x ∂μ, 0≤tail x ∧ tail x≤work x+C*tensorNormSq 1 (K x) := by
    filter_upwards [geom] with x g
    have pat : min s 1∈Icc (0:ℝ) 1 := ⟨le_min path.1 zero_le_one,min_le_right _ _⟩
    obtain ⟨hf,ha,hK,hH,hpos,hcharge⟩ := g
    have h := hw (K x) (j x) (min s 1) (ρ x) (P₀ x) (P₁ x) pat hf ha hK hH hpos hcharge
    rcases le_total s 1 with hs | hs
    · simpa only [min_eq_left hs,tail,work] using h
    · have fac : min (1:ℝ) (4-s)=1 := min_eq_left (by linarith only [path.2])
      simpa only [tail,work,scalarCutoffWork,scalarLoad,vectorLoad,min_eq_right hs,
        max_eq_right (sub_nonpos.mpr hs),sub_self,max_self,fac,show min (1:ℝ) (4-1)=1 by norm_num] using h
  obtain ⟨hti,htb⟩ := integral_highValueTail_le μ tail work _ C htm hwi hKi hpoint bal
  have major : IntegrableOn (fun x => A+b*tail x) patch μ := (integrable_const A).add (hti.integrableOn.const_mul b)
  have hcmp : ∀ᵐ x ∂μ.restrict patch, density x≤A+b*tail x := by
    filter_upwards [hlo,ae_restrict_of_ae geom] with x hr' g
    obtain ⟨hf,ha,hK,hH,_,_⟩ := g
    apply compare (j x) (K x) (ρ x) hf hr'
    apply le_trans _ (orthonormal_axial_quadratic_controls_height (K x) n hn (j x) ha hK hH)
    have hD := inv_pos.mpr (denominator_pos 1 n hn (j x)); positivity
  have hi : IntegrableOn density patch μ := major.mono' hm (hcmp.mono fun x hx => by
    have hpos : 0≤density x := add_nonneg (denominator_pos _ _ _ _).le
      (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    simpa only [Real.norm_eq_abs,abs_of_nonneg hpos] using hx)
  have hbound := (setIntegral_le_integral hti (hpoint.mono fun x hx => hx.1) (s:=patch)).trans htb
  have hi' := integral_mono_ae hi major hcmp
  rw [integral_add (integrable_const A) (hti.integrableOn.const_mul b), integral_const, integral_const_mul] at hi'
  simp only [measureReal_def,Measure.restrict_apply_univ,smul_eq_mul] at hi'
  exact ⟨hi,by linarith only [hi',mul_le_mul_of_nonneg_left hbound hb.le]⟩

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.root_density_from_cutoff_tail
#print axioms JSPPenrose.FixedProfileJet.physical_starting_mass_of_cutoff
