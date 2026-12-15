module

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! The actual whole-space screened Laplace inverse on L2. -/

@[expose] public section

noncomputable section

namespace JSPPenrose.ScreenedLaplacian

open Filter FourierTransform MeasureTheory TemperedDistribution
open scoped SchwartzMap Laplacian Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A bounded smooth multiplier has its actual L2 representative and norm bound. -/
theorem exists_bounded_multiplier (symbol : E → ℂ)
    (hsymbol : symbol.HasTemperateGrowth) (bound : ℝ) (hbound : 0 ≤ bound)
    (hpointwise : ∀ point, ‖symbol point‖ ≤ bound)
    (source : Lp ℂ 2 (volume : Measure E)) :
    ∃ result : Lp ℂ 2 (volume : Measure E),
      (result : 𝓢'(E, ℂ)) = fourierMultiplierCLM ℂ symbol (source : 𝓢'(E, ℂ)) ∧
      ‖result‖ ≤ bound * ‖source‖ := by
  let bounded := BoundedContinuousFunction.ofNormedAddCommGroup symbol
    hsymbol.1.continuous bound hpointwise
  have hsymbolMem : MemLp symbol ⊤ (volume : Measure E) := bounded.memLp_top
  let product : Lp ℂ 2 (volume : Measure E) :=
    (hsymbolMem.toLp symbol) • (𝓕 source)
  refine ⟨𝓕⁻ product, ?_, ?_⟩
  · rw [← Lp.fourierInv_toTemperedDistribution_eq]
    change 𝓕⁻ (product : 𝓢'(E, ℂ)) = _
    rw [show (product : 𝓢'(E, ℂ)) =
      smulLeftCLM ℂ symbol (𝓕 source : Lp ℂ 2 (volume : Measure E)) from
        Lp.toTemperedDistribution_smul_eq hsymbol hsymbolMem (𝓕 source)]
    rw [← Lp.fourier_toTemperedDistribution_eq]
    rfl
  · have hproduct : ‖product‖ ≤ bound * ‖𝓕 source‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (hsymbolMem.toLp symbol) (𝓕 source),
        hsymbolMem.coeFn_toLp] with point hproduct hsymbolAt
      change ‖product point‖ ≤ bound * ‖(𝓕 source : Lp ℂ 2 (volume : Measure E)) point‖
      rw [hproduct, Pi.smul_apply', hsymbolAt, norm_smul]
      exact mul_le_mul_of_nonneg_right (hpointwise point) (norm_nonneg _)
    have hinverse : ‖𝓕⁻ product‖ = ‖product‖ := by
      exact (Lp.fourierTransformₗᵢ E ℂ).symm.norm_map product
    rw [hinverse, Lp.norm_fourier_eq] at *
    exact hproduct

theorem bessel_potential_two_eq (distribution : 𝓢'(E, ℂ)) :
    besselPotential E ℂ 2 distribution =
      distribution + ((2 * Real.pi) ^ 2 : ℝ)⁻¹ • (-Δ distribution) := by
  have hsymbol : (fun point : E => ((‖point‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_norm_sq E)
  have hconstant : (fun _point : E => (1 : ℂ)).HasTemperateGrowth := by fun_prop
  have hsum : besselPotential E ℂ 2 distribution =
      distribution + fourierMultiplierCLM ℂ (fun point : E => ((‖point‖ ^ 2 : ℝ) : ℂ)) distribution := by
    unfold besselPotential
    have hfunction : (fun point : E => (((1 + ‖point‖ ^ 2) ^ (2 / 2 : ℝ) : ℝ) : ℂ)) =
        (fun _point : E => (1 : ℂ)) + (fun point : E => ((‖point‖ ^ 2 : ℝ) : ℂ)) := by
      funext point
      simp
    rw [hfunction, fourierMultiplierCLM_apply,
      smulLeftCLM_add hconstant hsymbol]
    simp only [ContinuousLinearMap.add_apply, FourierTransform.fourierInv_add,
      smulLeftCLM_const, one_smul, FourierTransform.fourierInv_fourier_eq,
      fourierMultiplierCLM_apply]
  rw [hsum, laplacian_eq_fourierMultiplierCLM]
  have hnonzero : ((2 * Real.pi) ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hnonzero, one_smul]

/-- Existence, equation and order-two Sobolev regularity follow from the Bessel inverse. -/
theorem exists_screened_inverse (source : Lp ℂ 2 (volume : Measure E)) :
    ∃ result : Lp ℂ 2 (volume : Measure E),
      result - ((2 * Real.pi) ^ 2 : ℝ)⁻¹ • (Δ (result : 𝓢'(E, ℂ))) =
        (source : 𝓢'(E, ℂ)) ∧
      MemSobolev 2 2 (result : 𝓢'(E, ℂ)) ∧
      ‖result‖ ≤ ‖source‖ := by
  let symbol : E → ℂ := fun point => ((1 + ‖point‖ ^ 2) ^ (-1 : ℝ) : ℝ)
  have hsymbol : symbol.HasTemperateGrowth := by
    exact Complex.hasTemperateGrowth_ofReal.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (-1))
  have hbound : ∀ point, ‖symbol point‖ ≤ 1 := by
    intro point
    have hbase : (1 : ℝ) ≤ 1 + ‖point‖ ^ 2 := by linarith [sq_nonneg ‖point‖]
    simpa only [symbol, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hbase) (-1))] using
      (Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num : (-1 : ℝ) ≤ 0))
  obtain ⟨result, hresult, hnorm⟩ :=
    exists_bounded_multiplier symbol hsymbol 1 zero_le_one hbound source
  have hresultBessel : (result : 𝓢'(E, ℂ)) =
      besselPotential E ℂ (-2) (source : 𝓢'(E, ℂ)) := by
    rw [hresult]
    unfold besselPotential
    congr 2
    funext point
    norm_num [symbol]
  have hequation : besselPotential E ℂ 2 (result : 𝓢'(E, ℂ)) =
      (source : 𝓢'(E, ℂ)) := by
    rw [hresultBessel, besselPotential_besselPotential_apply]
    norm_num
  refine ⟨result, ?_, ⟨source, hequation⟩, by simpa only [one_mul] using hnorm⟩
  rw [bessel_potential_two_eq, smul_neg, ← sub_eq_add_neg] at hequation
  exact hequation

end JSPPenrose.ScreenedLaplacian
