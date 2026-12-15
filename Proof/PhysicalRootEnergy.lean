module
public import ProfileEstimates.GraphPowerEnergy

/-! Keep the physical graph factor √D in the cutoff energy of §4.2. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open CoupledWarp ClosedFloorEstimates Set Matrix

/-- The capillarity term pays for the physical graph factor uniformly in the
jet. The inequality holds on all of the first three homotopy intervals. -/
theorem canonical_root_reaction (G K : CovariantTensor) (n : ℝ) (hn : 0<n) (j : Input)
    (s δ τ ε size ρ P₀ P₁ P : ℝ) (hs : s≤3) (hδ : 0<δ) (hτ : 0<τ)
    (hρ : 0≤ρ) (penalty : ℝ → ℝ) (hp : ∀ v, penalty v≤1)
    (hcharge : size*(P₀+(1-(denominator G n hn j)⁻¹)*P₁)∈Icc 0 P) :
    let X := Real.sqrt (denominator G n hn j)
    let c := δ*τ/Real.exp 1
    δ*quadratic G K n hn j+c*(X-1)-P ≤
      scalarLoad G K n hn s δ τ ε size ρ P₀ P₁ penalty j/conformalWeight G n hn j := by
  intro X c
  let t := height G n hn j
  let q := slopeNormSq G j
  let ℓ := profileLapse n t
  let cap := profileCapillarySlope n t q
  have hq : 0≤q := le_max_left _ _
  have hℓ : 0<ℓ := profileLapse_pos _ _
  have hX : 1≤X := by
    change 1≤Real.sqrt (1+ℓ^2*q)
    exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hq)))
  have hx := zero_lt_one.trans_le hX
  have capid : cap=(X-X⁻¹)/ℓ := profileCapillarySlope_eq_root_difference n t hq
  have hcap : (X-1)/Real.exp 1≤cap := by
    rw [capid]
    exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hX) hℓ (profileLapse_le_exp_one hn t)).trans
      ((div_le_div_iff_of_pos_right hℓ).mpr (sub_le_sub_left ((inv_le_one₀ hx).mpr hX) _))
  have hcost : c*(X-1)≤δ*τ*cap := (show c*(X-1)=δ*τ*((X-1)/Real.exp 1) by dsimp [c]; ring).trans_le
    (mul_le_mul_of_nonneg_left hcap (mul_pos hδ hτ).le)
  have weight : 0<conformalWeight G n hn j := mul_pos (mul_pos (Real.exp_pos _) hℓ) hx
  have charge := (mul_le_mul_of_nonneg_right (hp (n*(t+ε))) hcharge.1).trans_eq (one_mul _)
  rw [scalarLoad,min_eq_left (by linarith only [hs] : (1:ℝ)≤4-s),one_mul,mul_div_cancel_left₀ _ weight.ne']
  change δ*quadratic G K n hn j+c*(X-1)-P ≤ δ*quadratic G K n hn j+ρ+
    δ*τ*ℓ*q/X-penalty (n*(t+ε))*size*(P₀+(1-(denominator G n hn j)⁻¹)*P₁)
  have hc' : δ*τ*cap=δ*τ*ℓ*q/X := by change δ*τ*(ℓ*q/X)=_; ring
  rw [hc'] at hcost
  linarith only [hcost,hρ,charge.trans hcharge.2]

/-- Before integration, the physical power test controls the graph-mass
term X², the quadratic and the axial scalar gradient with the weight X=√D.
The compact tensor and the chart cutoff contribute the displayed errors. -/
theorem canonical_root_power_work (n δ τ ε size P : ℝ) (hn : 0<n) (hδ : 0<δ) (hτ : 0<τ)
    (K : CovariantTensor) (j : Input) (s k η : ℝ) (dη : CartesianPoint)
    (path : s∈Icc (0:ℝ) 3) (hk : 1≤k) (hlarge : 5*(n+2)^2≤k*δ)
    (ha : ∀ i≠(0:SpatialIndex), j.2.2.1 i=0) (hK : ∀ i m, K i m=K m i)
    (hH : ∀ i m, j.2.2.2 i m=j.2.2.2 m i) (ρ P₀ P₁ : ℝ) (hρ : 0≤ρ)
    (penalty : ℝ → ℝ) (hp : ∀ v, penalty v≤1)
    (hcharge : size*(P₀+(1-(denominator 1 n hn j)⁻¹)*P₁)∈Icc 0 P) :
    let X := Real.sqrt (denominator 1 n hn j)
    let E := Real.exp (2*k*j.1)*X
    let c := δ*τ/Real.exp 1
    let χ := axialWeight (profileSlope n (height 1 n hn j)) (denominator 1 n hn j)⁻¹
    E*η^2*(δ/2*quadratic 1 K n hn j+c*X+2*k*axialPair χ j.2.1 j.2.1) ≤
      powerTestWork n hn j K s k η dη δ τ ε size ρ P₀ P₁ penalty +
        E*(17*axialPair 1 dη dη+η^2*(3*k*tensorNormSq 1 K+P+c)) := by
  intro X E c χ
  have hsrc := canonical_root_reaction 1 K n hn j s δ τ ε size ρ P₀ P₁ P path.2 hδ hτ hρ penalty hp hcharge
  let S := scalarLoad 1 K n hn s δ τ ε size ρ P₀ P₁ penalty j/conformalWeight 1 n hn j
  let flux := powerTestFlux n hn j K s k η dη
  have hvalid : min s 1∈Icc (0:ℝ) 1 := ⟨le_min path.1 zero_le_one,min_le_right _ _⟩
  have heq : powerTestFlux n hn j K (min s 1) k η dη=flux := by
    rcases le_total s 1 with h | h
    · rw [min_eq_left h]
    · simp only [flux,powerTestFlux,vectorLoad,min_eq_right h,max_eq_right (sub_nonpos.mpr h),sub_self,max_self]
  have hflux := active_power_flux_estimate n δ hn hδ K j (min s 1) k η dη hvalid hk hlarge ha hK hH
  change 2*k*η^2*axialPair χ j.2.1 j.2.1 ≤ powerTestFlux n hn j K (min s 1) k η dη+
    17*axialPair 1 dη dη+δ/2*η^2*quadratic 1 K n hn j+3*k*η^2*tensorNormSq 1 K at hflux
  rw [heq] at hflux
  change δ*quadratic 1 K n hn j+c*(X-1)-P≤S at hsrc
  have pos : 0≤E := mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have localBound : η^2*(δ/2*quadratic 1 K n hn j+c*X+2*k*axialPair χ j.2.1 j.2.1) ≤
    (flux+η^2*S)+(17*axialPair 1 dη dη+η^2*(3*k*tensorNormSq 1 K+P+c)) := by
    linarith only [hflux,mul_le_mul_of_nonneg_left hsrc (sq_nonneg η)]
  rw [powerTestWork_eq]
  change E*η^2*_ ≤ E*(flux+η^2*S)+E*_
  simpa only [mul_add,mul_assoc] using mul_le_mul_of_nonneg_left localBound pos

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.canonical_root_reaction
#print axioms JSPPenrose.FixedProfileJet.canonical_root_power_work
