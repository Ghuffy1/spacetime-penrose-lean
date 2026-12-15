module

public import Mathlib.Analysis.Distribution.Sobolev
public import EllipticPdes.Sobolev.WeakDeriv

/-! Real weak derivatives obtained from actual complex tempered derivatives. -/

@[expose] public section

noncomputable section

namespace JSPPenrose.ScreenedLaplacian

open Filter MeasureTheory TemperedDistribution TopologicalSpace
open scoped SchwartzMap LineDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem real_weak_line_derivative (value derivative : Lp ℂ 2 (volume : Measure E))
    (direction : E)
    (hequation : ∂_{direction} (value : 𝓢'(E, ℂ)) = (derivative : 𝓢'(E, ℂ))) :
    EllipticPdes.HasWeakLineDerivOn (⊤ : Opens E) direction
      (fun point => (value point).re) (fun point => (derivative point).re) volume := by
  apply EllipticPdes.hasWeakLineDerivOn_iff.mpr
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Opens.coe_top,RCLike.re_eq_complex_re] using
      ((Lp.memLp value).re.locallyIntegrable (by norm_num)).locallyIntegrableOn Set.univ
  · simpa only [Opens.coe_top,RCLike.re_eq_complex_re] using
      ((Lp.memLp derivative).re.locallyIntegrable (by norm_num)).locallyIntegrableOn Set.univ
  · intro test htest hcompact _hsubset
    let realTest : 𝓢(E, ℝ) := hcompact.toSchwartzMap htest
    let complexTest : 𝓢(E, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM realTest
    have hderivative (point : E) :
        (∂_{direction} complexTest) point =
          (fderiv ℝ test point direction : ℂ) := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have h := Complex.ofRealCLM.hasFDerivAt.comp point
        (htest.differentiable (by simp) point).hasFDerivAt
      change fderiv ℝ (Complex.ofRealCLM ∘ test) point direction = _
      rw [h.fderiv]
      rfl
    have hidentity := congrArg (fun distribution : 𝓢'(E, ℂ) => distribution complexTest) hequation
    simp only [TemperedDistribution.lineDerivOp_apply_apply,
      Lp.toTemperedDistribution_apply] at hidentity
    have hnormalized :
        (∫ point, (fderiv ℝ test point direction : ℂ) * value point) =
          -(∫ point, (test point : ℂ) * derivative point) := by
      have htestValue (point : E) : complexTest point = (test point : ℂ) := rfl
      simp only [SchwartzMap.neg_apply, hderivative, htestValue, smul_eq_mul, neg_mul,
        integral_neg] at hidentity
      exact neg_eq_iff_eq_neg.mp hidentity
    have hfirstIntegrable : Integrable
        (fun point => (fderiv ℝ test point direction : ℂ) * value point) := by
      have h := L2.integrable_inner
        (𝕜 := ℂ) ((∂_{direction} complexTest).toLp 2) value
      apply h.congr
      filter_upwards [(∂_{direction} complexTest).coeFn_toLp 2 volume] with point hpoint
      rw [hpoint, hderivative, RCLike.inner_apply', Complex.conj_ofReal]
    have hsecondIntegrable : Integrable
        (fun point => (test point : ℂ) * derivative point) := by
      have h := L2.integrable_inner (𝕜 := ℂ) (complexTest.toLp 2) derivative
      apply h.congr
      filter_upwards [complexTest.coeFn_toLp 2 volume] with point hpoint
      rw [hpoint]
      change inner ℂ (test point : ℂ) (derivative point) = _
      rw [RCLike.inner_apply', Complex.conj_ofReal]
    have hreal := congrArg Complex.re hnormalized
    rw [Complex.neg_re, ← RCLike.re_eq_complex_re, ← integral_re hfirstIntegrable,
      ← integral_re hsecondIntegrable] at hreal
    simp only [RCLike.re_eq_complex_re] at hreal
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, smul_eq_mul] using hreal

end JSPPenrose.ScreenedLaplacian
