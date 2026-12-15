module

public import JSPPenrose.ScreenedFrobeniusContraction

/-! The L² correction for a fixed measurable axial coefficient, in the Fourier
normalization of mathlib. All differential operators in the conclusion act on
the same tempered distribution. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory TemperedDistribution
open scoped ENNReal SchwartzMap Laplacian LineDeriv

namespace JSPPenrose.ScreenedLaplacian

abbrev Spatial := EuclideanSpace ℝ (Fin 3)
abbrev EnergySpace := Lp ℂ 2 (volume : Measure Spatial)

/-- The constants are uniform over unit basis directions and all measurable
coefficient fields with the same ellipticity floor. Write c=(2π)⁻². Then the
value solves v - c Δv + c(1-χ) ∂ₑₑv = source distributionally, with the
measurable coefficient multiplying an actual L² representative. -/
theorem exists_axial_energy_correction
    (basis : OrthonormalBasis (Fin 3) ℝ Spatial) (axis : Fin 3)
    (lower : ℝ) (hpos : 0 < lower) (hone : lower ≤ 1)
    (χ : Spatial → ℝ) (hm : AEStronglyMeasurable χ volume)
    (hrange : ∀ᵐ x ∂volume, lower ≤ χ x ∧ χ x ≤ 1)
    (source : EnergySpace) :
    ∃ (value density : EnergySpace) (hessian : Fin 3 → Fin 3 → EnergySpace),
      MemSobolev 2 2 (value : 𝓢'(Spatial, ℂ)) ∧
      (value : 𝓢'(Spatial, ℂ)) - ((2 * Real.pi)^2 : ℝ)⁻¹ • Δ (value : 𝓢'(Spatial, ℂ))
        = (density : 𝓢'(Spatial, ℂ)) ∧
      (∀ i j, (hessian i j : 𝓢'(Spatial, ℂ)) =
        ((2 * Real.pi)^2 : ℝ)⁻¹ • (∂_{basis i} (∂_{basis j} (value : 𝓢'(Spatial, ℂ))))) ∧
      (∀ᵐ x ∂volume, density x + (1 - (χ x : ℂ)) * hessian axis axis x = source x) ∧
      ‖density‖ ≤ ‖source‖ / lower ∧ ‖value‖ ≤ ‖source‖ / lower ∧
      (∑ i, ∑ j, ‖hessian i j‖ ^ 2) ≤ (‖source‖ / lower) ^ 2 := by
  classical
  let D := fun (p : Fin 3 × Fin 3) (x : Spatial) =>
    if p = (axis,axis) then (χ x : ℂ) - 1 else 0
  have hD (p : Fin 3 × Fin 3) : AEStronglyMeasurable (D p) volume := by
    by_cases h : p = (axis,axis)
    · simp only [D, if_pos h]
      exact (((Complex.continuous_ofReal.comp_aestronglyMeasurable hm).sub
        (aestronglyMeasurable_const (b := (1 : ℂ)))) :
        AEStronglyMeasurable (fun x => (χ x : ℂ) - 1) volume)
    · simpa only [D, if_neg h] using
        (aestronglyMeasurable_const (b := (0 : ℂ)) (μ := (volume : Measure Spatial)))
  have hb : 0 ≤ 1 - lower := sub_nonneg.mpr hone
  have hk : 1 - lower < 1 := by linarith
  have hdef : ∀ᵐ x ∂volume, (∑ p, ‖D p x‖^2) ≤ (1-lower)^2 := by
    filter_upwards [hrange] with x hx
    have he : ‖(χ x : ℂ) - 1‖ = 1 - χ x := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx.2)]
      ring
    simp only [D, apply_ite norm, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_ite_eq', Finset.mem_univ, if_true, he]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hx.2) (sub_le_sub_left hx.1 _) 2
  obtain ⟨g, hg, _⟩ := exists_unique_screened_residual basis D hD _ hb hk hdef source
  have hn : ‖g‖ ≤ ‖source‖ / lower := by
    simpa using screened_residual_norm basis D hD _ hb hk hdef source g hg
  obtain ⟨v, hEq, hSob, hv⟩ := exists_screened_inverse g
  have hB : besselPotential Spatial ℂ 2 (v : 𝓢'(Spatial, ℂ)) = (g : 𝓢'(Spatial, ℂ)) := by
    simpa only [bessel_potential_two_eq, smul_neg, sub_eq_add_neg] using hEq
  have hvi : besselPotential Spatial ℂ (-2) (g : 𝓢'(Spatial, ℂ)) = (v : 𝓢'(Spatial, ℂ)) := by
    rw [← hB, besselPotential_besselPotential_apply]
    norm_num
  let H := screenedHessian basis g
  refine ⟨v,g,H,hSob,hEq,?_,?_,hn,hv.trans hn,?_⟩
  · intro i j
    rw [← hvi]
    exact screenedHessian_distribution basis g i j
  · have hsum := Lp.coeFn_add source (screenedDefectAction basis D hD _ hb hdef g)
    have hp := screenedDefectAction_coe basis D hD _ hb hdef g
    filter_upwards [hsum,hp] with x hs hp
    have hpoint := congrArg (fun z : EnergySpace => z x) hg
    change g x = (source + screenedDefectAction basis D hD _ hb hdef g) x at hpoint
    rw [hs,Pi.add_apply,hp] at hpoint
    simp only [D, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hpoint
    change g x + (1 - (χ x : ℂ)) * screenedHessian basis g axis axis x = source x
    linear_combination hpoint
  · have h := screenedHessian_norm_square basis g
    simp only [Fintype.sum_prod_type] at h
    exact h.trans (pow_le_pow_left₀ (norm_nonneg _) hn 2)

end JSPPenrose.ScreenedLaplacian

#print axioms JSPPenrose.ScreenedLaplacian.exists_axial_energy_correction
