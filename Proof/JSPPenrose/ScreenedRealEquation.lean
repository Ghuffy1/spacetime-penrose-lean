module

public import JSPPenrose.ScreenedFrobeniusContraction
public import JSPPenrose.ScreenedWeakHessian
public import Mathlib.Basic.Complex.BigOperators

/-! A measurable real Frobenius defect gives an actual whole-space screened weak solution. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.ScreenedLaplacian

open Filter MeasureTheory TemperedDistribution TopologicalSpace
open scoped BigOperators ENNReal SchwartzMap LineDeriv Laplacian
open EllipticPdes.Embedding

private theorem complex_L2_eq_of_distribution_eq
    {first second : Lp ℂ 2 (volume : Measure ScreenedPoint)}
    (hequal : (first : 𝓢'(ScreenedPoint, ℂ)) = (second : 𝓢'(ScreenedPoint, ℂ))) :
    first = second := by
  have hinjective : Function.Injective
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure ScreenedPoint) 2) :=
    (LinearMap.ker_eq_bot).mp Lp.ker_toTemperedDistributionCLM_eq_bot
  exact hinjective hequal

theorem exists_canonical_screened_weak_hessian
    (source : Lp ℂ 2 (volume : Measure ScreenedPoint)) :
    ∃ (value : Lp ℂ 2 (volume : Measure ScreenedPoint))
      (first : Fin 3 → Lp ℂ 2 (volume : Measure ScreenedPoint))
      (second : Fin 3 → Fin 3 → Lp ℂ 2 (volume : Measure ScreenedPoint)),
      ‖value‖ ≤ ‖source‖ ∧
       (value : 𝓢'(ScreenedPoint, ℂ)) =
         besselPotential ScreenedPoint ℂ (-2) (source : 𝓢'(ScreenedPoint, ℂ)) ∧
      (∀ row, ‖first row‖ ≤ (2 * Real.pi) * ‖source‖) ∧
      EllipticPdes.HasWeakFDerivOn (⊤ : Opens ScreenedPoint)
        (fun point => (value point).re)
        (gradCLM (fun row point => (first row point).re)) volume ∧
      (∀ row, EllipticPdes.HasWeakFDerivOn (⊤ : Opens ScreenedPoint)
        (fun point => (first row point).re)
        (gradCLM (fun column point => (second column row point).re)) volume) ∧
      (∀ row column, second row column = ((2 * Real.pi) ^ 2 : ℝ) •
        screenedHessian (EuclideanSpace.basisFun (Fin 3) ℝ) source row column) ∧
      ∀ᵐ point ∂volume, value point -
        (∑ row, screenedHessian (EuclideanSpace.basisFun (Fin 3) ℝ) source row row point) =
          source point := by
  classical
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let scale : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  have hscale : scale ≠ 0 := by dsimp only [scale]; positivity
  obtain ⟨value, hequation, _hsobolev, hvalueNorm⟩ := exists_screened_inverse source
  have hvalue : (value : 𝓢'(ScreenedPoint, ℂ)) =
      besselPotential ScreenedPoint ℂ (-2) (source : 𝓢'(ScreenedPoint, ℂ)) := by
    symm
    apply (besselPotential_neg_apply_eq_iff 2 (source : 𝓢'(ScreenedPoint, ℂ))
      (value : 𝓢'(ScreenedPoint, ℂ))).mpr
    rw [bessel_potential_two_eq, smul_neg, ← sub_eq_add_neg]
    exact hequation
  have hfirstExists (row : Fin 3) : ∃ derivative : Lp ℂ 2 (volume : Measure ScreenedPoint),
      ∂_{basis row} (value : 𝓢'(ScreenedPoint, ℂ)) = (derivative : 𝓢'(ScreenedPoint, ℂ)) ∧
        ‖derivative‖ ≤ (2 * Real.pi) * ‖source‖ := by
    obtain ⟨derivative, hderivative, hnorm⟩ := exists_screened_first_derivative (basis row) source
    refine ⟨derivative, ?_, ?_⟩
    · rw [hvalue]
      exact hderivative.symm
    · simpa only [basis.norm_eq_one, mul_one] using hnorm
  choose first hfirst hfirstNorm using hfirstExists
  let second := fun row column => scale⁻¹ • screenedHessian basis source row column
  have hsecond (row column : Fin 3) :
      ∂_{basis row} (first column : 𝓢'(ScreenedPoint, ℂ)) =
        (second row column : 𝓢'(ScreenedPoint, ℂ)) := by
    rw [← hfirst column, hvalue]
    have h := screenedHessian_distribution basis source row column
    change (screenedHessian basis source row column : 𝓢'(ScreenedPoint, ℂ)) =
      scale • (∂_{basis row} (∂_{basis column}
        (besselPotential ScreenedPoint ℂ (-2) (source : 𝓢'(ScreenedPoint, ℂ))))) at h
    apply_fun (fun distribution : 𝓢'(ScreenedPoint, ℂ) => scale⁻¹ • distribution) at h
    rw [smul_smul, inv_mul_cancel₀ hscale, one_smul] at h
    simpa only [second, ← Lp.toTemperedDistributionCLM_apply,
      ContinuousLinearMap.map_smul_of_tower] using h.symm
  have htrace : ((∑ row, screenedHessian basis source row row :
      Lp ℂ 2 (volume : Measure ScreenedPoint)) : 𝓢'(ScreenedPoint, ℂ)) =
        scale • Δ (value : 𝓢'(ScreenedPoint, ℂ)) := by
    calc
      _ = ∑ row, (screenedHessian basis source row row : 𝓢'(ScreenedPoint, ℂ)) :=
        map_sum (Lp.toTemperedDistributionCLM ℂ (volume : Measure ScreenedPoint) 2) _ _
      _ = ∑ row, scale • (∂_{basis row} (∂_{basis row}
          (besselPotential ScreenedPoint ℂ (-2) (source : 𝓢'(ScreenedPoint, ℂ))))) := by
        apply Finset.sum_congr rfl
        intro row _
        exact screenedHessian_distribution basis source row row
      _ = scale • Δ (value : 𝓢'(ScreenedPoint, ℂ)) := by
        rw [← Finset.smul_sum, ← TemperedDistribution.laplacian_eq_sum basis, ← hvalue]
  have hvalueEquation : value - ∑ row, screenedHessian basis source row row = source := by
    apply complex_L2_eq_of_distribution_eq
    have hsub : ((value - ∑ row, screenedHessian basis source row row :
        Lp ℂ 2 (volume : Measure ScreenedPoint)) : 𝓢'(ScreenedPoint, ℂ)) =
        (value : 𝓢'(ScreenedPoint, ℂ)) -
          ((∑ row, screenedHessian basis source row row :
            Lp ℂ 2 (volume : Measure ScreenedPoint)) : 𝓢'(ScreenedPoint, ℂ)) :=
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure ScreenedPoint) 2).map_sub _ _
    rw [hsub, htrace]
    exact hequation
  refine ⟨value, first, second, hvalueNorm, hvalue, hfirstNorm, ?_, ?_, ?_, ?_⟩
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
  · intro row column
    simp only [second, scale, inv_inv, basis]
  · filter_upwards [Lp.coeFn_sub value (∑ row, screenedHessian basis source row row),
      Lp.coeFn_finsetSum Finset.univ (fun row => screenedHessian basis source row row)]
      with point hsub hsum
    have h := congrArg (fun result : Lp ℂ 2 (volume : Measure ScreenedPoint) => result point)
      hvalueEquation
    rw [hsub, Pi.sub_apply, hsum] at h
    simpa only [Finset.sum_apply, basis] using h

theorem exists_real_screened_equation
    (matrix : Fin 3 → Fin 3 → ScreenedPoint → ℝ)
    (hmeasurable : ∀ row column, AEStronglyMeasurable (matrix row column) volume)
    (bound : ℝ) (hbound : 0 ≤ bound) (hsmall : bound < 1)
    (hdefect : ∀ᵐ point ∂volume,
      (∑ pair : Fin 3 × Fin 3,
        |matrix pair.1 pair.2 point - (if pair.1 = pair.2 then 1 else 0)| ^ 2) ≤ bound ^ 2)
    (source : Lp ℝ 2 (volume : Measure ScreenedPoint)) :
    ∃ (residual value : Lp ℂ 2 (volume : Measure ScreenedPoint))
      (first : Fin 3 → Lp ℂ 2 (volume : Measure ScreenedPoint))
      (second : Fin 3 → Fin 3 → Lp ℂ 2 (volume : Measure ScreenedPoint)),
      ‖residual‖ ≤ ‖source‖ / (1 - bound) ∧
      ‖value‖ ≤ ‖source‖ / (1 - bound) ∧
       (value : 𝓢'(ScreenedPoint, ℂ)) =
         besselPotential ScreenedPoint ℂ (-2) (residual : 𝓢'(ScreenedPoint, ℂ)) ∧
      (∀ row, ‖first row‖ ≤ (2 * Real.pi) * (‖source‖ / (1 - bound))) ∧
      EllipticPdes.HasWeakFDerivOn (⊤ : Opens ScreenedPoint)
        (fun point => (value point).re)
        (gradCLM (fun row point => (first row point).re)) volume ∧
      (∀ row, EllipticPdes.HasWeakFDerivOn (⊤ : Opens ScreenedPoint)
        (fun point => (first row point).re)
        (gradCLM (fun column point => (second column row point).re)) volume) ∧
      (∑ row, ∑ column, ∫ point,
        |((2 * Real.pi) ^ 2 : ℝ)⁻¹ * (second row column point).re| ^ 2) ≤
          (‖source‖ / (1 - bound)) ^ 2 ∧
      ∀ᵐ point ∂volume, (value point).re - ((2 * Real.pi) ^ 2 : ℝ)⁻¹ *
        (∑ row, ∑ column, matrix row column point * (second row column point).re) =
          source point := by
  classical
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let scale : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  have hscale : scale ≠ 0 := by dsimp only [scale]; positivity
  let complexSource := Complex.ofRealCLM.compLp source
  have hsourceAE : complexSource =ᵐ[volume] fun point => (source point : ℂ) :=
    Complex.ofRealCLM.coeFn_compLp source
  have hsourceNorm : ‖complexSource‖ = ‖source‖ := by
    apply le_antisymm
    · apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hsourceAE] with point hpoint
      rw [hpoint, Complex.norm_real]
    · apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hsourceAE] with point hpoint
      rw [hpoint, Complex.norm_real]
  let defect := fun pair : Fin 3 × Fin 3 => fun point : ScreenedPoint =>
    ((matrix pair.1 pair.2 point - (if pair.1 = pair.2 then 1 else 0) : ℝ) : ℂ)
  have hdefectMeasurable (pair : Fin 3 × Fin 3) : AEStronglyMeasurable (defect pair) volume :=
    Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
      ((hmeasurable pair.1 pair.2).sub aestronglyMeasurable_const)
  have hdefectBound : ∀ᵐ point ∂volume,
      (∑ pair, ‖defect pair point‖ ^ 2) ≤ bound ^ 2 := by
    simpa only [defect, Complex.norm_real, Real.norm_eq_abs] using hdefect
  obtain ⟨residual, hresidual, _hunique⟩ := exists_unique_screened_residual basis defect
    hdefectMeasurable bound hbound hsmall hdefectBound complexSource
  have hresidualNorm : ‖residual‖ ≤ ‖source‖ / (1 - bound) := by
    simpa only [hsourceNorm] using screened_residual_norm basis defect hdefectMeasurable
      bound hbound hsmall hdefectBound complexSource residual hresidual
  obtain ⟨value, first, second, hvalueNorm, hvalueDistribution, hfirstNorm, hweak, hweakSecond,
    hsecond, hequation⟩ := exists_canonical_screened_weak_hessian residual
  have hnormalized (pair : Fin 3 × Fin 3) :
      (fun point => scale * (second pair.1 pair.2 point).re) =ᵐ[volume]
        fun point => (screenedHessian basis residual pair.1 pair.2 point).re := by
    rw [hsecond]
    filter_upwards [Lp.coeFn_smul ((2 * Real.pi) ^ 2 : ℝ)
      (screenedHessian basis residual pair.1 pair.2)] with point hpoint
    rw [hpoint, Pi.smul_apply, Complex.smul_re, smul_eq_mul]
    dsimp only [scale]
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity : (2 * Real.pi) ^ 2 ≠ 0), one_mul]
  have henergy : (∑ row, ∑ column, ∫ point,
      |scale * (second row column point).re| ^ 2) ≤ ‖residual‖ ^ 2 := by
    apply le_trans _ (by simpa only [Fintype.sum_prod_type] using
      screenedHessian_norm_square basis residual)
    apply Finset.sum_le_sum
    intro row _
    apply Finset.sum_le_sum
    intro column _
    calc
      _ = ∫ point, |(screenedHessian basis residual row column point).re| ^ 2 :=
        integral_congr_ae ((hnormalized (row, column)).mono fun point hpoint =>
          congrArg (fun r : ℝ => |r|^2) hpoint)
      _ ≤ ∫ point, ‖screenedHessian basis residual row column point‖ ^ 2 := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
          ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _))
        exact Eventually.of_forall fun point =>
          (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_re_le_norm _)
      _ = ‖screenedHessian basis residual row column‖ ^ 2 :=
        (complex_L2_norm_square _).symm
  refine ⟨residual, value, first, second, hresidualNorm, hvalueNorm.trans hresidualNorm,
    hvalueDistribution,
    (fun row => (hfirstNorm row).trans (mul_le_mul_of_nonneg_left hresidualNorm (by positivity))),
    hweak, hweakSecond, ?_, ?_⟩
  · exact henergy.trans ((sq_le_sq₀ (norm_nonneg residual)
      (div_nonneg (norm_nonneg source) (sub_pos.mpr hsmall).le)).mpr hresidualNorm)
  · have hresidualAE : residual =ᵐ[volume] fun point => complexSource point +
        screenedDefectAction basis defect hdefectMeasurable bound hbound hdefectBound residual point := by
      have h := Lp.coeFn_add complexSource
        (screenedDefectAction basis defect hdefectMeasurable bound hbound hdefectBound residual)
      rwa [← hresidual] at h
    filter_upwards [hequation, hresidualAE, hsourceAE,
      screenedDefectAction_coe basis defect hdefectMeasurable bound hbound hdefectBound residual,
      ae_all_iff.mpr hnormalized] with point hscreened hfixed hsourcePoint haction hnormal
    have hfixedReal := congrArg Complex.re hfixed
    have hscreenedReal := congrArg Complex.re hscreened
    simp only [Complex.add_re, Complex.sub_re, Complex.re_sum] at hfixedReal hscreenedReal
    rw [haction] at hfixedReal
    simp only [defect, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hsourcePoint] at hfixedReal
    simp only [Fintype.sum_prod_type] at hfixedReal
    have hmatrix : (∑ row, ∑ column,
        (matrix row column point - (if row = column then 1 else 0)) *
          (screenedHessian basis residual row column point).re) =
        (∑ row, ∑ column, matrix row column point *
          (screenedHessian basis residual row column point).re) -
            ∑ row, (screenedHessian basis residual row row point).re := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
      simp
    rw [hmatrix] at hfixedReal
    have hmatrixScaled : scale *
        (∑ row, ∑ column, matrix row column point * (second row column point).re) =
          ∑ row, ∑ column, matrix row column point *
            (screenedHessian basis residual row column point).re := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro row _
      apply Finset.sum_congr rfl
      intro column _
      rw [show scale * (matrix row column point * (second row column point).re) =
        matrix row column point * (scale * (second row column point).re) by ring,
        hnormal (row, column)]
    change (value point).re - scale *
      (∑ row, ∑ column, matrix row column point * (second row column point).re) = source point
    rw [hmatrixScaled]
    linarith only [hfixedReal, hscreenedReal]

end JSPPenrose.ScreenedLaplacian
