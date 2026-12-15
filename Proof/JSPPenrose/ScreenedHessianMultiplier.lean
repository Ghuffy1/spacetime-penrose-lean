module

public import JSPPenrose.FiniteL2Multiplier
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Sharp full-Hessian L2 control for the screened inverse. -/

@[expose] public section

noncomputable section

namespace JSPPenrose.ScreenedLaplacian

open Filter FourierTransform MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def screenedHessianSymbol (first second : E) (frequency : E) : ℂ :=
  Complex.ofReal (-(inner ℝ frequency first * inner ℝ frequency second * (1 + ‖frequency‖ ^ 2)⁻¹))

theorem screenedHessianSymbol_temperate (first second : E) :
    (screenedHessianSymbol first second).HasTemperateGrowth := by
  have hinverse : (fun frequency : E => (1 + ‖frequency‖ ^ 2)⁻¹).HasTemperateGrowth := by
    simpa only [Real.rpow_neg_one] using
      Function.hasTemperateGrowth_one_add_norm_sq_rpow E (-1)
  exact Complex.hasTemperateGrowth_ofReal.comp
    (((Function.hasTemperateGrowth_inner_left first).mul
      (Function.hasTemperateGrowth_inner_left second)).mul hinverse).neg

theorem screenedHessianSymbol_square_sum {Index : Type*} [Fintype Index]
    (basis : OrthonormalBasis Index ℝ E) (frequency : E) :
    (∑ first, ∑ second, ‖screenedHessianSymbol (basis first) (basis second) frequency‖ ^ 2) ≤ 1 := by
  have hnorm : 0 ≤ ‖frequency‖ ^ 2 := sq_nonneg _
  have hdenominator : 0 < 1 + ‖frequency‖ ^ 2 := by positivity
  have hsum : (∑ first, ∑ second,
      ‖screenedHessianSymbol (basis first) (basis second) frequency‖ ^ 2) =
      (‖frequency‖ ^ 2 / (1 + ‖frequency‖ ^ 2)) ^ 2 := by
    simp only [screenedHessianSymbol, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, neg_sq, mul_pow, mul_assoc]
    simp_rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
    simp only [basis.sum_sq_inner_left frequency]
    simp only [div_eq_mul_inv, mul_pow]
    ring
  rw [hsum]
  have hfractionNonnegative : 0 ≤ ‖frequency‖ ^ 2 / (1 + ‖frequency‖ ^ 2) :=
    div_nonneg hnorm hdenominator.le
  have hfraction : ‖frequency‖ ^ 2 / (1 + ‖frequency‖ ^ 2) ≤ 1 :=
    (div_le_one hdenominator).mpr (by linarith)
  nlinarith only [hfractionNonnegative, hfraction]

theorem second_derivative_screened_inverse
    (first second : E) (source : Lp ℂ 2 (volume : Measure E)) :
    ((2 * Real.pi) ^ 2 : ℝ)⁻¹ •
        (∂_{first} (∂_{second} (besselPotential E ℂ (-2) (source : 𝓢'(E, ℂ))))) =
      fourierMultiplierCLM ℂ (screenedHessianSymbol first second) (source : 𝓢'(E, ℂ)) := by
  have hfirst : (fun frequency : E => (inner ℝ frequency first : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hsecond : (fun frequency : E => (inner ℝ frequency second : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hbase : (fun frequency : E => (((1 + ‖frequency‖ ^ 2) ^ (-2 / 2 : ℝ) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  rw [lineDeriv_eq_fourierMultiplierCLM, lineDeriv_eq_fourierMultiplierCLM, map_smul]
  unfold besselPotential
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply hbase hsecond,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (hbase.mul hsecond) hfirst]
  simp only [smul_smul]
  have hscalar : Complex.ofReal (((2 * Real.pi) ^ 2 : ℝ)⁻¹) *
      ((2 * Real.pi * Complex.I) * (2 * Real.pi * Complex.I)) = -1 := by
    have hnonzero : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp [hnonzero]
    simp [Complex.I_sq]
  rw [← Complex.coe_smul, smul_smul, hscalar, ← ContinuousLinearMap.smul_apply, ← fourierMultiplierCLM_smul
    ((hbase.mul hsecond).mul hfirst) (-1)]
  congr 2
  funext frequency
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, screenedHessianSymbol]
  norm_num
  simp only [Real.rpow_neg_one]
  push_cast
  ring

theorem exists_screened_hessian {Index : Type*} [Fintype Index]
    (basis : OrthonormalBasis Index ℝ E) (source : Lp ℂ 2 (volume : Measure E)) :
    ∃ hessian : Index → Index → Lp ℂ 2 (volume : Measure E),
      (∀ first second, (hessian first second : 𝓢'(E, ℂ)) =
        ((2 * Real.pi) ^ 2 : ℝ)⁻¹ •
          (∂_{basis first} (∂_{basis second}
            (besselPotential E ℂ (-2) (source : 𝓢'(E, ℂ)))))) ∧
      (∑ first, ∑ second, ‖hessian first second‖ ^ 2) ≤ ‖source‖ ^ 2 := by
  obtain ⟨result, hresult, hbound⟩ := exists_finite_bounded_multipliers
    (fun pair : Index × Index => screenedHessianSymbol (basis pair.1) (basis pair.2))
    (fun pair => screenedHessianSymbol_temperate _ _) 1 zero_le_one
    (fun frequency => by simpa only [Fintype.sum_prod_type, one_pow] using
      screenedHessianSymbol_square_sum basis frequency) source
  refine ⟨fun first second => result (first, second), ?_, ?_⟩
  · intro first second
    rw [hresult, second_derivative_screened_inverse]
  · simpa only [Fintype.sum_prod_type, one_pow, one_mul] using hbound

end JSPPenrose.ScreenedLaplacian
