module

public import ProfileEstimates.ActiveDriftFlux
public import EllipticPdes.Extension.Cutoff

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open CoupledWarp ClosedFloorEstimates Filter Matrix MeasureTheory Set

def highValueTail (M scale : ℝ) (hscale : 0 < scale) (delta capillarity ρ : ℝ)
    (K : CovariantTensor) (jet : Input) : ℝ :=
  if M + 1 ≤ jet.1 then conformalWeight 1 scale hscale jet *
    (delta * quadratic 1 K scale hscale jet + ρ + delta * capillarity *
      profileCapillarySlope scale (height 1 scale hscale jet) (slopeNormSq 1 jet) / 2) else 0

def scalarCutoffWork (M scale : ℝ) (hscale : 0 < scale) (s delta capillarity epsilon size ρ P₀ P₁ : ℝ)
    (penalty : ℝ → ℝ) (K : CovariantTensor) (jet : Input) : ℝ :=
  let test := fun z => Real.smoothTransition (z - M)
  deriv test jet.1 * (tensorPairing (weightedTensor 1 1 scale hscale jet) jet.2.1 jet.2.1 +
    jet.2.1 ⬝ᵥ vectorLoad 1 K scale hscale s jet) +
    test jet.1 * scalarLoad 1 K scale hscale s delta capillarity epsilon size ρ P₀ P₁ penalty jet

/-- On the active drift interval, the cost of the scalar cutoff is bounded by
a constant times the full squared norm of the prepared tensor. Both the
cutoff and its constant are selected uniformly before the jet and the tensor. -/
theorem exists_active_drift_tail_estimate
    (scale delta capillarity epsilon size penaltyBound : ℝ)
    (hscale : 0 < scale) (hdelta : 0 < delta) (hcap : 0 < capillarity)
    (penalty : ℝ → ℝ) (hpen : ∀ a, 0 ≤ penalty a ∧ penalty a ≤ 1)
    (hoff : ∀ a, 1 ≤ a → penalty a = 0) :
    ∃ M > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (K : CovariantTensor) (jet : Input) (s ρ P₀ P₁ : ℝ),
      s ∈ Icc 0 1 → -epsilon ≤ height 1 scale hscale jet →
      (∀ i ≠ (0 : SpatialIndex), jet.2.2.1 i = 0) → (∀ i j, K i j = K j i) →
      (∀ i j, jet.2.2.2 i j = jet.2.2.2 j i) → 0 ≤ ρ →
      size * (P₀ + (1 - (denominator 1 scale hscale jet)⁻¹) * P₁) ∈ Icc 0 penaltyBound →
      0 ≤ highValueTail M scale hscale delta capillarity ρ K jet ∧
      highValueTail M scale hscale delta capillarity ρ K jet ≤
        scalarCutoffWork M scale hscale s delta capillarity epsilon size ρ P₀ P₁ penalty K jet +
          C * tensorNormSq 1 K := by
  obtain ⟨M, hM, hcut⟩ := exists_high_cutoff_for_scalarLoad scale delta capillarity epsilon size
    penaltyBound hscale hdelta hcap penalty hpen hoff
  obtain ⟨B, hB, hderiv⟩ := EllipticPdes.Extension.exists_bound_deriv_smoothTransition
  let U := Real.exp 1 * Real.exp (4 * (M + 1) - 2 * (-epsilon))
  have hU : 0 ≤ U := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  refine ⟨M, hM, B * U / 8, by positivity, ?_⟩
  intro K j s ρ P₀ P₁ hs hfloor haxis hK hH hρ hcharge
  let u := conformalWeight 1 scale hscale j
  let N := tensorNormSq 1 K
  let a := max (1 - s) 0
  let β := Real.smoothTransition (j.1 - M)
  let b := deriv Real.smoothTransition (j.1 - M)
  let source := scalarLoad 1 K scale hscale s delta capillarity epsilon size ρ P₀ P₁ penalty j
  let E := u * (delta * quadratic 1 K scale hscale j + ρ + delta * capillarity *
    profileCapillarySlope scale (height 1 scale hscale j) (slopeNormSq 1 j) / 2)
  let principal := tensorPairing (weightedTensor 1 1 scale hscale j) j.2.1 j.2.1
  let flux := principal + j.2.1 ⬝ᵥ vectorLoad 1 K scale hscale s j
  have hu : 0 ≤ u := by
    unfold u
    rw [conformalWeight_eq_prescribed_exponential]
    exact mul_nonneg (profileLapse_pos _ _).le (Real.exp_pos _).le
  have hN : 0 ≤ N := by unfold N; rw [tensorNormSq_one]; positivity
  have hQ : 0 ≤ quadratic 1 K scale hscale j := by
    refine le_trans ?_ (orthonormal_axial_quadratic_controls_height K scale hscale j haxis hK hH)
    have hd := inv_pos.mpr (denominator_pos 1 scale hscale j)
    positivity
  have hE : 0 ≤ E := by
    have hC : 0 ≤ profileCapillarySlope scale (height 1 scale hscale j) (slopeNormSq 1 j) :=
      div_nonneg (mul_nonneg (profileLapse_pos _ _).le (le_max_left _ _)) (Real.sqrt_nonneg _)
    unfold E
    positivity
  have hη : min 1 (4 - s) = 1 := min_eq_left (by linarith only [hs.2])
  have hS (h : M ≤ j.1) : E ≤ source := by
    have hbound := hcut 1 K j s ρ P₀ P₁ (by linarith only [hs.2]) h hcharge.1 hcharge.2
    simpa only [hη, one_mul] using hbound
  have hload : 0 ≤ highValueTail M scale hscale delta capillarity ρ K j ∧
      highValueTail M scale hscale delta capillarity ρ K j ≤ β * source := by
    by_cases hhigh : M + 1 ≤ j.1
    · have hβ : β = 1 := Real.smoothTransition.one_of_one_le (by linarith only [hhigh])
      simpa only [highValueTail, ite_eq_left hhigh, hβ, one_mul] using
        And.intro hE (hS (by linarith only [hhigh]))
    · rw [highValueTail, ite_eq_right hhigh]
      refine ⟨le_rfl, ?_⟩
      by_cases hmid : M ≤ j.1
      · exact mul_nonneg (Real.smoothTransition.nonneg _) (hE.trans (hS hmid))
      · have hβ : β = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_not_ge hmid))
        rw [hβ, zero_mul]
  have hb : 0 ≤ b := Real.smoothTransition.monotone.deriv_nonneg
  have hbB : b ≤ B := (le_abs_self b).trans (hderiv _)
  have ha : 0 ≤ a := le_max_right _ _
  have ha1 : a ≤ 1 := max_le (by linarith only [hs.1]) (by norm_num)
  have ha2 : a ^ 2 ≤ 1 := by nlinarith only [mul_nonneg ha (sub_nonneg.mpr ha1), ha1]
  have hbu : b * u ≤ B * U := by
    by_cases hband : j.1 - M ∈ Icc 0 1
    · exact mul_le_mul hbB (conformalWeight_le_of_height_floor 1 scale hscale j (-epsilon) (M + 1)
        hfloor (by linarith only [hband.2])) hu hB
    · have hz : b = 0 := EllipticPdes.Extension.deriv_smoothTransition_eq_zero hband
      rw [hz, zero_mul]
      exact mul_nonneg hB hU
  have hcost : (b * u * a ^ 2) * N ≤ (B * U) * N :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ha2 (mul_nonneg hb hu)).trans
      (by simpa only [mul_one] using hbu)) hN
  have hP : 0 ≤ principal := by
    have hsl := orthonormal_axial_slope_square scale hscale j haxis
    have hχ := axialWeight_pos (profileSlope_bounds hscale.le (height 1 scale hscale j)).1
      (inv_pos.mpr (denominator_pos 1 scale hscale j)) (by linarith only [hsl, sq_nonneg (slopeVector 1 scale hscale j 0)])
    unfold principal
    rw [orthonormal_axial_weighted_principal_pairing scale hscale j haxis]
    change 0 ≤ 4 * u * _
    positivity
  have hflux : principal / 2 - u * a ^ 2 * N / 8 ≤ flux :=
    orthonormal_test_flux_lower K scale hscale j s haxis j.2.1
  have hbflux : b * (principal / 2 - u * a ^ 2 * N / 8) ≤ b * flux :=
    mul_le_mul_of_nonneg_left hflux hb
  have htest : deriv (fun z : ℝ => Real.smoothTransition (z - M)) j.1 = b := by
    have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable_one (j.1 - M)).hasDerivAt.comp
      j.1 ((hasDerivAt_id j.1).sub_const M)
    simpa only [Function.comp_def, id_eq, mul_one] using h.deriv
  have hwork : scalarCutoffWork M scale hscale s delta capillarity epsilon size ρ P₀ P₁ penalty K j =
      b * flux + β * source := by
    unfold scalarCutoffWork
    dsimp only
    rw [htest]
  refine ⟨hload.1, ?_⟩
  rw [hwork]
  change _ ≤ b * flux + β * source + B * U / 8 * N
  nlinarith only [hload.2, hbflux, hcost, mul_nonneg hb hP]

/-- A tested global cutoff transfers the pointwise estimate to an integral
bound by the tensor energy on the domain. -/
theorem integral_highValueTail_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (tail work tensorSquare : X → ℝ) (C : ℝ)
    (htail : AEStronglyMeasurable tail μ) (hwork : Integrable work μ)
    (htensor : Integrable tensorSquare μ)
    (hpoint : ∀ᵐ x ∂μ, 0 ≤ tail x ∧ tail x ≤ work x + C * tensorSquare x)
    (htest : (∫ x, work x ∂μ) = 0) :
    Integrable tail μ ∧ (∫ x, tail x ∂μ) ≤ C * ∫ x, tensorSquare x ∂μ := by
  have hsum : Integrable (fun x => work x + C * tensorSquare x) μ :=
    hwork.add (htensor.const_mul C)
  have hInt : Integrable tail μ := hsum.mono' htail (hpoint.mono fun x hx => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2)
  refine ⟨hInt, (integral_mono_ae hInt hsum (hpoint.mono fun x hx => hx.2)).trans_eq ?_⟩
  rw [integral_add hwork (htensor.const_mul C), htest, zero_add, integral_const_mul]

/-- The active-interval cutoff estimate integrated for the actual finite-jet
source and flux. The constants precede the fields, measure and test identity. -/
theorem exists_active_drift_integral_bound
    (scale delta capillarity epsilon size penaltyBound : ℝ)
    (hscale : 0 < scale) (hdelta : 0 < delta) (hcap : 0 < capillarity)
    (penalty : ℝ → ℝ) (hpen : ∀ a, 0 ≤ penalty a ∧ penalty a ≤ 1)
    (hoff : ∀ a, 1 ≤ a → penalty a = 0) {X : Type*} [MeasurableSpace X] :
    ∃ M > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (μ : Measure X) (K : X → CovariantTensor)
      (j : X → Input) (s : ℝ) (ρ P₀ P₁ : X → ℝ), s ∈ Icc 0 1 →
      (∀ᵐ x ∂μ, -epsilon ≤ height 1 scale hscale (j x) ∧
        (∀ i ≠ (0 : SpatialIndex), (j x).2.2.1 i = 0) ∧
        (∀ i k, K x i k = K x k i) ∧ (∀ i k, (j x).2.2.2 i k = (j x).2.2.2 k i) ∧
        0 ≤ ρ x ∧ size * (P₀ x + (1 - (denominator 1 scale hscale (j x))⁻¹) * P₁ x)
          ∈ Icc 0 penaltyBound) →
      let tail := fun x => highValueTail M scale hscale delta capillarity (ρ x) (K x) (j x)
      let work := fun x => scalarCutoffWork M scale hscale s delta capillarity epsilon size
        (ρ x) (P₀ x) (P₁ x) penalty (K x) (j x)
      AEStronglyMeasurable tail μ → Integrable work μ →
      Integrable (fun x => tensorNormSq 1 (K x)) μ → (∫ x, work x ∂μ) = 0 →
        Integrable tail μ ∧ (∫ x, tail x ∂μ) ≤ C * ∫ x, tensorNormSq 1 (K x) ∂μ := by
  obtain ⟨M, hM, C, hC, hbound⟩ := exists_active_drift_tail_estimate scale delta capillarity
    epsilon size penaltyBound hscale hdelta hcap penalty hpen hoff
  refine ⟨M, hM, C, hC, ?_⟩
  intro μ K j s ρ P₀ P₁ hs hdata tail work hmeas hwork hnorm hzero
  apply integral_highValueTail_le μ tail work _ C hmeas hwork hnorm _ hzero
  filter_upwards [hdata] with x hx
  obtain ⟨hfloor, haxis, hK, hH, hρ, hcharge⟩ := hx
  exact hbound (K x) (j x) s (ρ x) (P₀ x) (P₁ x) hs hfloor haxis hK hH hρ hcharge

end JSPPenrose.FixedProfileJet
