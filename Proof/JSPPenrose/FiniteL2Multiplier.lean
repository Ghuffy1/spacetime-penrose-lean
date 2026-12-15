module

public import JSPPenrose.ScreenedLaplacianInverse

/-! Joint L2 bounds for a finite family of Fourier multipliers. -/

@[expose] public section

noncomputable section

namespace JSPPenrose.ScreenedLaplacian

open Filter FourierTransform MeasureTheory TemperedDistribution
open scoped SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem complex_L2_norm_square (function : Lp ℂ 2 (volume : Measure E)) :
    ‖function‖ ^ 2 = ∫ point, ‖function point‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner function function)]
  apply integral_congr_ae
  exact Eventually.of_forall fun point => (norm_sq_eq_re_inner (𝕜 := ℂ) (function point)).symm

theorem exists_finite_bounded_multipliers {Index : Type*} [Fintype Index]
    (symbol : Index → E → ℂ) (hsymbol : ∀ index, (symbol index).HasTemperateGrowth)
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hsum : ∀ point, (∑ index, ‖symbol index point‖ ^ 2) ≤ bound ^ 2)
    (source : Lp ℂ 2 (volume : Measure E)) :
    ∃ result : Index → Lp ℂ 2 (volume : Measure E),
      (∀ index, (result index : 𝓢'(E, ℂ)) =
        fourierMultiplierCLM ℂ (symbol index) (source : 𝓢'(E, ℂ))) ∧
      (∑ index, ‖result index‖ ^ 2) ≤ bound ^ 2 * ‖source‖ ^ 2 := by
  classical
  have hpointwise (index : Index) (point : E) : ‖symbol index point‖ ≤ bound := by
    apply le_of_sq_le_sq _ hbound
    exact (Finset.single_le_sum (fun other _ => sq_nonneg ‖symbol other point‖)
      (Finset.mem_univ index)).trans (hsum point)
  have hsymbolMem (index : Index) : MemLp (symbol index) ⊤ (volume : Measure E) :=
    (BoundedContinuousFunction.ofNormedAddCommGroup (symbol index)
      (hsymbol index).1.continuous bound (hpointwise index)).memLp_top
  let product (index : Index) : Lp ℂ 2 (volume : Measure E) :=
    ((hsymbolMem index).toLp (symbol index)) • (𝓕 source)
  let result (index : Index) : Lp ℂ 2 (volume : Measure E) := 𝓕⁻ (product index)
  have hproduct (index : Index) :
      (product index : E → ℂ) =ᵐ[volume] fun point => symbol index point * (𝓕 source) point := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) ((hsymbolMem index).toLp (symbol index)) (𝓕 source),
      (hsymbolMem index).coeFn_toLp] with point hvalue hsymbolValue
    simpa only [product, Pi.smul_apply', hsymbolValue, smul_eq_mul] using hvalue
  refine ⟨result, ?_, ?_⟩
  · intro index
    change ((𝓕⁻ (product index) : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) = _
    rw [← Lp.fourierInv_toTemperedDistribution_eq]
    rw [show (product index : 𝓢'(E, ℂ)) =
      smulLeftCLM ℂ (symbol index) (𝓕 source : Lp ℂ 2 (volume : Measure E)) from
        Lp.toTemperedDistribution_smul_eq (hsymbol index) (hsymbolMem index) (𝓕 source)]
    rw [← Lp.fourier_toTemperedDistribution_eq]
    rfl
  · have hintegrable (index : Index) : Integrable (fun point => ‖product index point‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (product index))).mp
        (Lp.memLp (product index))
    have hsourceIntegral : Integrable (fun point => ‖(𝓕 source : Lp ℂ 2 (volume : Measure E)) point‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (𝓕 source))).mp
        (Lp.memLp (𝓕 source))
    have hnorm (index : Index) : ‖result index‖ = ‖product index‖ :=
      (Lp.fourierTransformₗᵢ E ℂ).symm.norm_map (product index)
    calc
      (∑ index, ‖result index‖ ^ 2) =
          ∫ point, ∑ index, ‖product index point‖ ^ 2 := by
        simp_rw [hnorm, complex_L2_norm_square]
        exact (integral_finsetSum _ (fun index _ => hintegrable index)).symm
      _ ≤ ∫ point, bound ^ 2 * ‖(𝓕 source : Lp ℂ 2 (volume : Measure E)) point‖ ^ 2 := by
        apply integral_mono_ae (integrable_finsetSum _ (fun index _ => hintegrable index))
          (hsourceIntegral.const_mul (bound ^ 2))
        filter_upwards [ae_all_iff.mpr hproduct] with point hpoint
        simp_rw [hpoint, norm_mul, mul_pow, ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hsum point) (sq_nonneg _)
      _ = bound ^ 2 * ‖source‖ ^ 2 := by
        rw [integral_const_mul, ← complex_L2_norm_square, Lp.norm_fourier_eq]

end JSPPenrose.ScreenedLaplacian
