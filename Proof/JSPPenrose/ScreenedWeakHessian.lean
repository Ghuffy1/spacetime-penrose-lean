module

public import JSPPenrose.ScreenedHessianMultiplier
public import JSPPenrose.ScreenedFirstDerivative
public import JSPPenrose.TemperedWeakDerivative
public import EllipticPdes.Embedding.WeakGradient

/-! The screened inverse has an actual real weak Hessian with the sharp L2 bound. -/

@[expose] public section

noncomputable section

namespace JSPPenrose.ScreenedLaplacian

open Filter MeasureTheory TemperedDistribution TopologicalSpace
open scoped SchwartzMap LineDeriv
open EllipticPdes.Embedding

abbrev ScreenedPoint := EuclideanSpace ℝ (Fin 3)

theorem exists_screened_real_weak_hessian (source : Lp ℂ 2 (volume : Measure ScreenedPoint)) :
    ∃ (value : Lp ℂ 2 (volume : Measure ScreenedPoint))
      (first : Fin 3 → Lp ℂ 2 (volume : Measure ScreenedPoint))
      (second : Fin 3 → Fin 3 → Lp ℂ 2 (volume : Measure ScreenedPoint)),
      ‖value‖ ≤ ‖source‖ ∧
      (value : 𝓢'(ScreenedPoint, ℂ)) =
        besselPotential ScreenedPoint ℂ (-2) (source : 𝓢'(ScreenedPoint, ℂ)) ∧
      (∀ row, ‖first row‖ ≤ (2 * Real.pi) * ‖source‖) ∧
      EllipticPdes.HasWeakFDerivOn (⊤ : Opens ScreenedPoint)
        (fun point => (value point).re) (gradCLM (fun row point => (first row point).re)) volume ∧
      (∀ row, EllipticPdes.HasWeakFDerivOn (⊤ : Opens ScreenedPoint)
        (fun point => (first row point).re)
        (gradCLM (fun column point => (second column row point).re)) volume) ∧
      (∑ row, ∑ column,
        ∫ point, |((2 * Real.pi) ^ 2 : ℝ)⁻¹ * (second row column point).re| ^ 2) ≤ ‖source‖ ^ 2 := by
  classical
  obtain ⟨value, hequation, hsobolev, hnorm⟩ := exists_screened_inverse source
  have hvalue : (value : 𝓢'(ScreenedPoint, ℂ)) =
      besselPotential ScreenedPoint ℂ (-2) (source : 𝓢'(ScreenedPoint, ℂ)) := by
    symm
    apply (besselPotential_neg_apply_eq_iff 2 (source : 𝓢'(ScreenedPoint, ℂ))
      (value : 𝓢'(ScreenedPoint, ℂ))).mpr
    rw [bessel_potential_two_eq, smul_neg, ← sub_eq_add_neg]
    exact hequation
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  have hfirstExists (row : Fin 3) : ∃ derivative : Lp ℂ 2 (volume : Measure ScreenedPoint),
      ∂_{basis row} (value : 𝓢'(ScreenedPoint, ℂ)) = (derivative : 𝓢'(ScreenedPoint, ℂ)) ∧
        ‖derivative‖ ≤ (2 * Real.pi) * ‖source‖ := by
    obtain ⟨derivative, hderivative, hnormDerivative⟩ := exists_screened_first_derivative (basis row) source
    refine ⟨derivative, ?_, ?_⟩
    · rw [hvalue]
      exact hderivative.symm
    · simpa only [basis.norm_eq_one, mul_one] using hnormDerivative
  choose first hfirst hfirstNorm using hfirstExists
  obtain ⟨normalizedHessian, hnormalized, hbound⟩ := exists_screened_hessian basis source
  let coefficient : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  have hcoefficient : coefficient ≠ 0 := by dsimp only [coefficient]; positivity
  let second (row column : Fin 3) : Lp ℂ 2 (volume : Measure ScreenedPoint) :=
    coefficient⁻¹ • normalizedHessian row column
  have hsecond (row column : Fin 3) :
      ∂_{basis row} (first column : 𝓢'(ScreenedPoint, ℂ)) =
        (second row column : 𝓢'(ScreenedPoint, ℂ)) := by
    rw [← hfirst column, hvalue]
    have h := hnormalized row column
    change (normalizedHessian row column : 𝓢'(ScreenedPoint, ℂ)) =
      coefficient • (∂_{basis row} (∂_{basis column}
        (besselPotential ScreenedPoint ℂ (-2) (source : 𝓢'(ScreenedPoint, ℂ))))) at h
    apply_fun (fun distribution : 𝓢'(ScreenedPoint, ℂ) => coefficient⁻¹ • distribution) at h
    rw [smul_smul, inv_mul_cancel₀ hcoefficient, one_smul] at h
    simpa only [second, ← Lp.toTemperedDistributionCLM_apply,
      ContinuousLinearMap.map_smul_of_tower] using h.symm
  refine ⟨value, first, second, hnorm, hvalue, hfirstNorm, ?_, ?_, ?_⟩
  · apply EllipticPdes.HasWeakFDerivOn.of_basis basis.toBasis
      (((Lp.memLp value).re.locallyIntegrable (by norm_num)).locallyIntegrableOn Set.univ)
    intro row
    have h := real_weak_line_derivative value (first row) (basis row) (hfirst row)
    simpa only [basis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      gradCLM_apply_single] using h
  · intro row
    apply EllipticPdes.HasWeakFDerivOn.of_basis basis.toBasis
      (((Lp.memLp (first row)).re.locallyIntegrable (by norm_num)).locallyIntegrableOn Set.univ)
    intro column
    have h := real_weak_line_derivative (first row) (second column row)
      (basis column) (hsecond column row)
    simpa only [basis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      gradCLM_apply_single] using h
  · apply le_trans _ hbound
    apply Finset.sum_le_sum
    intro row _
    apply Finset.sum_le_sum
    intro column _
    have hnormalizedReal : (fun point => coefficient * (second row column point).re)
        =ᵐ[volume] fun point => (normalizedHessian row column point).re := by
      filter_upwards [Lp.coeFn_smul coefficient⁻¹ (normalizedHessian row column)]
        with point hpoint
      change coefficient * ((coefficient⁻¹ • normalizedHessian row column) point).re = _
      rw [hpoint, Pi.smul_apply, Complex.smul_re, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hcoefficient, one_mul]
    calc
      (∫ point, |coefficient * (second row column point).re| ^ 2) =
          ∫ point, |(normalizedHessian row column point).re| ^ 2 := by
        apply integral_congr_ae
        exact hnormalizedReal.mono fun point hpoint => congrArg (fun r : ℝ => |r|^2) hpoint
      _ ≤ ∫ point, ‖normalizedHessian row column point‖ ^ 2 := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
          ((memLp_two_iff_integrable_sq_norm
            (Lp.aestronglyMeasurable (normalizedHessian row column))).mp
              (Lp.memLp (normalizedHessian row column)))
        exact Eventually.of_forall fun point =>
          (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_re_le_norm _)
      _ = ‖normalizedHessian row column‖ ^ 2 := (complex_L2_norm_square _).symm

end JSPPenrose.ScreenedLaplacian
