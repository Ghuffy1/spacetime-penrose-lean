module

public import ProfileEstimates.GraphPowerEnergy

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open MeasureTheory Filter Set
open scoped ENNReal NNReal

/-- The integrated energy for the exponential test in the ordinary graph
measure. The tested weak balance concerns the original canonical flux and
source in base measure. The constants precede the measure and all fields. -/
theorem exists_active_graph_caccioppoli {Y : Type*} [MeasurableSpace Y]
    (scale floor δ τ ε size P N : ℝ) (hs : 0 < scale) (hδ : 0 < δ) (hτ : 0 < τ)
    (hP : 0 ≤ P) (hN : 0 ≤ N) (penalty : ℝ → ℝ) (hpen : ∀ u, penalty u ≤ 1) :
    ∃ B > (0 : ℝ), ∀ (μ : Measure Y) (K : Y → CovariantTensor) (j : Y → Input)
      (s k : ℝ) (η : Y → ℝ) (dη : Y → CartesianPoint) (ρ P₀ P₁ : Y → ℝ),
      s ∈ Icc (0 : ℝ) 1 → 1 ≤ k → 5 * (scale + 2)^2 ≤ k * δ →
      Measurable (fun x => slopeNormSq 1 (j x)) →
      (∀ᵐ x ∂μ, floor ≤ height 1 scale hs (j x) ∧
        (∀ i ≠ (0 : SpatialIndex), (j x).2.2.1 i = 0) ∧ (∀ i m, K x i m = K x m i) ∧
        (∀ i m, (j x).2.2.2 i m = (j x).2.2.2 m i) ∧ tensorNormSq 1 (K x) ≤ N ∧
        0 ≤ ρ x ∧ size * (P₀ x + (1 - (denominator 1 scale hs (j x))⁻¹) * P₁ x) ∈ Icc 0 P) →
      let γ := μ.withDensity (fun x => (ordinaryGraphWeight (j x) : ℝ≥0∞))
      let work := fun x => powerTestWork scale hs (j x) (K x) s k (η x) (dη x) δ τ ε size (ρ x) (P₀ x) (P₁ x) penalty
      let energy := fun x => Real.exp (2 * k * (j x).1) * (η x)^2 *
        (quadratic 1 (K x) scale hs (j x) + k * ordinaryGraphGradientSq (j x) (j x).2.1)
      let cost := fun x => Real.exp (2 * k * (j x).1) * ((η x)^2 + axialPair 1 (dη x) (dη x))
      Integrable work μ → (∫ x, work x ∂μ) = 0 → Integrable cost γ →
        AEStronglyMeasurable (fun x => (ordinaryGraphWeight (j x) : ℝ) * energy x) μ →
        Integrable energy γ ∧ (∫ x, energy x ∂γ) ≤ B * k * ∫ x, cost x ∂γ := by
  obtain ⟨c, hc, C, hC, hlocal⟩ := exists_graph_power_work_bound scale floor δ τ ε size P N hs hδ hτ hP hN penalty hpen
  refine ⟨C / c, div_pos hC hc, ?_⟩
  intro μ K j s k η dη ρ P₀ P₁ hpath hk hlarge hq hgeom γ work energy cost hiw hzero hic hmeas
  let W := fun x => (ordinaryGraphWeight (j x) : ℝ)
  have hwmeas : Measurable (fun x => ordinaryGraphWeight (j x)) :=
    (Real.continuous_sqrt.measurable.comp (measurable_const.add hq)).subtype_mk
  have hcost : Integrable (fun x => W x * cost x) μ := by
    simpa only [W, smul_eq_mul] using (integrable_withDensity_iff_integrable_coe_smul hwmeas).1 hic
  let lhs := fun x => c * (W x * energy x)
  let rhs := fun x => work x + (C * k) * (W x * cost x)
  have hmaj : Integrable rhs μ := hiw.add (hcost.const_mul _)
  have hpoint : ∀ᵐ x ∂μ, 0 ≤ lhs x ∧ lhs x ≤ rhs x := by
    filter_upwards [hgeom] with x hx
    obtain ⟨hf, ha, hK, hH, hKN, hρ, hcharge⟩ := hx
    have hQ : 0 ≤ quadratic 1 (K x) scale hs (j x) := by
      apply le_trans _ (orthonormal_axial_quadratic_controls_height (K x) scale hs (j x) ha hK hH)
      have hd := inv_pos.mpr (denominator_pos 1 scale hs (j x))
      positivity
    have hG : 0 ≤ ordinaryGraphGradientSq (j x) (j x).2.1 := by
      rw [ordinary_graph_gradient_axial _ ha]
      have hq₀ : 0 ≤ (1 + slopeNormSq 1 (j x))⁻¹ := inv_nonneg.mpr (by linarith only [show 0 ≤ slopeNormSq 1 (j x) from le_max_left _ _])
      unfold axialPair
      nlinarith only [mul_nonneg hq₀ (sq_nonneg ((j x).2.1 0)), sq_nonneg ((j x).2.1 1), sq_nonneg ((j x).2.1 2)]
    have hk₀ : 0 ≤ k := zero_le_one.trans hk
    refine ⟨mul_nonneg hc.le (mul_nonneg (ordinaryGraphWeight (j x)).property
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (add_nonneg hQ (mul_nonneg hk₀ hG)))), ?_⟩
    have h := hlocal (K x) (j x) s k (η x) (dη x) (ρ x) (P₀ x) (P₁ x) hpath hk hlarge hf ha hK hH hKN hρ hcharge
    dsimp only [lhs, rhs, W, energy, cost, work]
    dsimp only at h
    linarith only [h]
  have hi : Integrable lhs μ := hmaj.mono' (hmeas.const_mul c)
    (hpoint.mono fun x hx => by simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2)
  have hie : Integrable (fun x => W x * energy x) μ := by
    have h := hi.const_mul c⁻¹
    simpa only [lhs, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using h
  refine ⟨(integrable_withDensity_iff_integrable_coe_smul hwmeas).2 (by simpa only [smul_eq_mul] using hie), ?_⟩
  have hh := integral_mono_ae hi hmaj (hpoint.mono fun x hx => hx.2)
  dsimp only [lhs, rhs] at hh
  rw [integral_const_mul, integral_add hiw (hcost.const_mul _), integral_const_mul, hzero, zero_add] at hh
  change (∫ x, energy x ∂μ.withDensity _) ≤ C / c * k * ∫ x, cost x ∂μ.withDensity _
  rw [integral_withDensity_eq_integral_smul hwmeas, integral_withDensity_eq_integral_smul hwmeas]
  change (∫ x, W x * energy x ∂μ) ≤ C / c * k * ∫ x, W x * cost x ∂μ
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith only [hh]

end JSPPenrose.FixedProfileJet

