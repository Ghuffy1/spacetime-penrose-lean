module

public import AxialEnergyCorrection

@[expose] public section

noncomputable section

open Filter MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap Laplacian LineDeriv ENNReal Real

namespace JSPPenrose.ScreenedLaplacian

private def weight (x : Spatial) : ℂ := ((1 + ‖x‖ ^ 2) ^ ((-2 : ℝ) / 2) : ℝ)

private theorem weight_mem_of_order (s : ℝ) (hdim : (Module.finrank ℝ Spatial : ℝ) < 2*s) :
    MemLp (fun x : Spatial => (1 + ‖x‖ ^ 2) ^ (-s/2)) 2 volume := by
  have hm : AEStronglyMeasurable (fun x : Spatial => (1 + ‖x‖ ^ 2) ^ (-s/2)) volume := by
    have ht : (fun x : Spatial => (1 + ‖x‖ ^ 2) ^ (-s/2)).HasTemperateGrowth := by fun_prop
    exact ht.1.continuous.aestronglyMeasurable
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simp) (by simp) hm]
  suffices h : ∫⁻ a : Spatial, ENNReal.ofReal ‖(1 + ‖a‖ ^ 2) ^ (-s)‖ < ⊤ by
    norm_cast
    simp_rw [ofReal_norm] at h
    simp_rw [← eNorm_pow]
    convert h
    rw [← Real.rpow_mul_natCast (by positivity)]
    simp
  apply ((integrable_rpow_neg_one_add_norm_sq hdim).congr _).lintegral_lt_top
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_eq_self.mpr (by positivity)]
  congr
  ring

private theorem weight_mem : MemLp weight 2 volume := by
  exact (weight_mem_of_order 2 (by norm_num [Spatial])).ofReal

/-- The continuous inverse transform represents the inverse-transform distribution. -/
private theorem l1_inverse_rep (h : Lp ℂ 1 (volume : Measure Spatial)) :
    ∃ f : Spatial → ℂ, Continuous f ∧ (∀ x, ‖f x‖ ≤ ‖h‖) ∧
      ∀ φ : 𝓢(Spatial, ℂ), (𝓕⁻ (h : 𝓢'(Spatial, ℂ))) φ = ∫ x, φ x • f x := by
  refine ⟨𝓕⁻ (h : Spatial → ℂ), ?_, ?_, ?_⟩
  · rw [show 𝓕⁻ (h : Spatial → ℂ) = (𝓕 (h : Spatial → ℂ)) ∘ fun x => -x by
          funext x; exact Real.fourierInv_eq_fourier_neg _ _]
    exact (Real.Lp.fourierTransform h).continuous.comp continuous_neg
  · intro x
    rw [Real.fourierInv_eq_fourier_neg, L1.norm_eq_integral_norm]
    exact Real.norm_fourier_le_integral_norm _ _
  · intro φ
    rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
    simp only [SchwartzMap.fourierInv_coe]
    have hf : (-innerₗ Spatial).flip = -innerₗ Spatial := by
      ext x y
      simp [real_inner_comm]
    have he := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (μ := volume) (ν := volume) (L := -innerₗ Spatial) Real.continuous_fourierChar (continuous_inner.neg)
      φ.integrable (L1.integrable_coeFn h)
    rw [hf] at he
    exact he

/-- A universal finite constant controls the continuous representative of the
screened inverse in dimension three. The constant is the L² norm of the actual
inverse symbol. The hypotheses mention only the distributional equation. -/
theorem screened_value_sup_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v g : EnergySpace),
      (v : 𝓢'(Spatial, ℂ)) - ((2*Real.pi)^2 : ℝ)⁻¹ • Δ (v : 𝓢'(Spatial, ℂ)) =
        (g : 𝓢'(Spatial, ℂ)) →
      ∃ f : Spatial → ℂ, Continuous f ∧ (∀ x, ‖f x‖ ≤ C * ‖g‖) ∧ (v : Spatial → ℂ) =ᵐ[volume] f ∧
        ∀ φ : 𝓢(Spatial, ℂ), (v : 𝓢'(Spatial, ℂ)) φ = ∫ x, φ x • f x := by
  let w : EnergySpace := weight_mem.toLp weight
  refine ⟨‖w‖, norm_nonneg _, ?_⟩
  intro v g eqn
  have hb : besselPotential Spatial ℂ 2 (v : 𝓢'(Spatial, ℂ)) = (g : 𝓢'(Spatial, ℂ)) := by
    simpa only [bessel_potential_two_eq, smul_neg, sub_eq_add_neg] using eqn
  have hinv : besselPotential Spatial ℂ (-2) (g : 𝓢'(Spatial, ℂ)) = (v : 𝓢'(Spatial, ℂ)) := by
    rw [← hb, besselPotential_besselPotential_apply]
    norm_num
  let h : Lp ℂ 1 (volume : Measure Spatial) := w • 𝓕 g
  have hn : ‖h‖ ≤ ‖w‖ * ‖g‖ := by
    simpa only [h, Lp.norm_fourier_eq] using (Lp.norm_smul_le (r := 1) w (𝓕 g))
  have heq : (h : 𝓢'(Spatial, ℂ)) = 𝓕 (v : 𝓢'(Spatial, ℂ)) := by
    rw [← hinv, fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
      Lp.fourier_toTemperedDistribution_eq]
    exact Lp.toTemperedDistribution_smul_eq (by unfold weight; fun_prop) weight_mem (𝓕 g)
  obtain ⟨f, hc, hpt, hrep⟩ := l1_inverse_rep h
  rw [heq, fourierInv_fourier_eq] at hrep
  refine ⟨f, hc, fun x => (hpt x).trans hn, ?_, hrep⟩
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp v).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro φ hd hs
  have hs' : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hs.comp_left rfl
  have hd' := Complex.ofRealCLM.contDiff.comp hd
  simpa using hrep (hs'.toSchwartzMap hd')

/-- The same fixed-axis correction solves the measurable-coefficient PDE,
has a uniform Hessian estimate and a continuous representative bounded by the
L² norm of the forcing. Neither the axis nor the coefficients enter C. -/
theorem exists_continuous_axial_correction :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (basis : OrthonormalBasis (Fin 3) ℝ Spatial) (axis : Fin 3)
      (lower : ℝ) (_ : 0 < lower) (_ : lower ≤ 1)
      (χ : Spatial → ℝ) (_ : AEStronglyMeasurable χ volume)
      (_ : ∀ᵐ x ∂volume, lower ≤ χ x ∧ χ x ≤ 1) (source : EnergySpace),
      ∃ (v g : EnergySpace) (H : Fin 3 → Fin 3 → EnergySpace) (f : Spatial → ℂ),
        Continuous f ∧ (v : Spatial → ℂ) =ᵐ[volume] f ∧
        (∀ x, ‖f x‖ ≤ C * (‖source‖ / lower)) ∧ MemSobolev 2 2 (v : 𝓢'(Spatial, ℂ)) ∧
        (v : 𝓢'(Spatial, ℂ)) - ((2*Real.pi)^2 : ℝ)⁻¹ • Δ (v : 𝓢'(Spatial, ℂ)) =
          (g : 𝓢'(Spatial, ℂ)) ∧
        (∀ i j, (H i j : 𝓢'(Spatial, ℂ)) = ((2*Real.pi)^2 : ℝ)⁻¹ •
          (∂_{basis i} (∂_{basis j} (v : 𝓢'(Spatial, ℂ))))) ∧
        (∀ᵐ x ∂volume, g x + (1 - (χ x : ℂ)) * H axis axis x = source x) ∧
        (∑ i, ∑ j, ‖H i j‖ ^ 2) ≤ (‖source‖ / lower)^2 := by
  obtain ⟨C, hC, estimate⟩ := screened_value_sup_bound
  refine ⟨C,hC,?_⟩
  intro basis axis lower hp h1 χ hmeas hr source
  obtain ⟨v,g,H,hSob,hEq,hH,hfix,hg,_,hEn⟩ :=
    exists_axial_energy_correction basis axis lower hp h1 χ hmeas hr source
  obtain ⟨f,hf,hpt,hae,_⟩ := estimate v g hEq
  exact ⟨v,g,H,f,hf,hae,fun x => (hpt x).trans (mul_le_mul_of_nonneg_left hg hC),
    hSob, hEq, hH, hfix, hEn⟩

end JSPPenrose.ScreenedLaplacian

#print axioms JSPPenrose.ScreenedLaplacian.screened_value_sup_bound
#print axioms JSPPenrose.ScreenedLaplacian.exists_continuous_axial_correction
