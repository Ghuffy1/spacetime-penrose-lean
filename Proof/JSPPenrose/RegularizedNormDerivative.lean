module

public import JSPPenrose.RegularizedSourceLipschitz
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
First derivatives of a regularized norm have a bound independent of the
regularizer's value. Differentiability needs only a nonzero vector-regularizer
pair at the point, and the regularizer may have either sign or vanish.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.RegularizedNorm

noncomputable section

open scoped Topology

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem differentiableAt_value
    {vector : E → V} {regularizer : E → ℝ} {point : E}
    (hvector : DifferentiableAt ℝ vector point)
    (hregularizer : DifferentiableAt ℝ regularizer point)
    (hnonzero : vector point ≠ 0 ∨ regularizer point ≠ 0) :
    DifferentiableAt ℝ (fun other => value (regularizer other) (vector other)) point := by
  have hsum : ‖vector point‖ ^ 2 + regularizer point ^ 2 ≠ 0 := by
    rcases hnonzero with hvectorNonzero | hregularizerNonzero
    · exact (add_pos_of_pos_of_nonneg
        (sq_pos_of_pos (norm_pos_iff.mpr hvectorNonzero)) (sq_nonneg _)).ne'
    · exact (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero hregularizerNonzero)).ne'
  exact ((hvector.norm_sq ℝ).add (hregularizer.pow 2)).sqrt hsum

omit [InnerProductSpace ℝ V] in
/-- On the L1 product, the regularized norm is 1-Lipschitz. -/
theorem value_lipschitzOn_sum :
    LipschitzWith 1 (fun pair : WithLp 1 (V × ℝ) => value pair.snd pair.fst) := by
  apply LipschitzWith.of_dist_le_mul
  intro first second
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm,
    WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd, Real.norm_eq_abs] using
    value_abs_sub_le_norm_add_abs first.fst second.fst first.snd second.snd

theorem norm_fderiv_value_le_of_nonzero
    {vector : E → V} {regularizer : E → ℝ} {point : E}
    (hvector : DifferentiableAt ℝ vector point)
    (hregularizer : DifferentiableAt ℝ regularizer point)
    (hnonzero : vector point ≠ 0 ∨ regularizer point ≠ 0) :
    ‖fderiv ℝ (fun other => value (regularizer other) (vector other)) point‖ ≤
      ‖fderiv ℝ vector point‖ + ‖fderiv ℝ regularizer point‖ := by
  let toSum : (V × ℝ) →L[ℝ] WithLp 1 (V × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 1 ℝ V ℝ).symm.toContinuousLinearMap
  let lifted : E → WithLp 1 (V × ℝ) :=
    fun other => WithLp.toLp 1 (vector other, regularizer other)
  let liftedDerivative : E →L[ℝ] WithLp 1 (V × ℝ) :=
    toSum.comp ((fderiv ℝ vector point).prod (fderiv ℝ regularizer point))
  have hlifted : HasFDerivAt lifted liftedDerivative point :=
    toSum.hasFDerivAt.comp point (hvector.hasFDerivAt.prodMk hregularizer.hasFDerivAt)
  have houter : DifferentiableAt ℝ
      (fun pair : WithLp 1 (V × ℝ) => value pair.snd pair.fst) (lifted point) :=
    differentiableAt_value (WithLp.fstL 1 ℝ V ℝ).differentiableAt
      (WithLp.sndL 1 ℝ V ℝ).differentiableAt hnonzero
  have hderivative :
      fderiv ℝ (fun other => value (regularizer other) (vector other)) point =
        (fderiv ℝ (fun pair : WithLp 1 (V × ℝ) => value pair.snd pair.fst)
          (lifted point)).comp liftedDerivative :=
    (houter.hasFDerivAt.comp point hlifted).fderiv
  have houterBound :
      ‖fderiv ℝ (fun pair : WithLp 1 (V × ℝ) => value pair.snd pair.fst)
        (lifted point)‖ ≤ 1 :=
    by simpa only [NNReal.coe_one] using
      (norm_fderiv_le_of_lipschitz ℝ
        (f := fun pair : WithLp 1 (V × ℝ) => value pair.snd pair.fst)
        (x₀ := lifted point) value_lipschitzOn_sum)
  have hliftedBound : ‖liftedDerivative‖ ≤
      ‖fderiv ℝ vector point‖ + ‖fderiv ℝ regularizer point‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    intro direction
    change ‖WithLp.toLp 1
      (fderiv ℝ vector point direction, fderiv ℝ regularizer point direction)‖ ≤ _
    rw [WithLp.prod_norm_eq_of_L1]
    change ‖fderiv ℝ vector point direction‖ + ‖fderiv ℝ regularizer point direction‖ ≤ _
    calc
      _ ≤ ‖fderiv ℝ vector point‖ * ‖direction‖ +
          ‖fderiv ℝ regularizer point‖ * ‖direction‖ :=
        add_le_add ((fderiv ℝ vector point).le_opNorm direction)
          ((fderiv ℝ regularizer point).le_opNorm direction)
      _ = (‖fderiv ℝ vector point‖ + ‖fderiv ℝ regularizer point‖) * ‖direction‖ := by ring
  rw [hderivative]
  calc
    _ ≤ ‖fderiv ℝ (fun pair : WithLp 1 (V × ℝ) => value pair.snd pair.fst)
        (lifted point)‖ * ‖liftedDerivative‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖liftedDerivative‖ :=
      mul_le_mul_of_nonneg_right houterBound (norm_nonneg liftedDerivative)
    _ ≤ ‖fderiv ℝ vector point‖ + ‖fderiv ℝ regularizer point‖ := by
      simpa only [one_mul] using hliftedBound

theorem norm_derivative_value_le_of_nonzero
    {vector : E → V} {regularizer : E → ℝ} {point : E}
    {vectorDerivative : E →L[ℝ] V} {regularizerDerivative valueDerivative : E →L[ℝ] ℝ}
    (hvector : HasFDerivAt vector vectorDerivative point)
    (hregularizer : HasFDerivAt regularizer regularizerDerivative point)
    (hvalue : HasFDerivAt (fun other => value (regularizer other) (vector other))
      valueDerivative point)
    (hnonzero : vector point ≠ 0 ∨ regularizer point ≠ 0) :
    ‖valueDerivative‖ ≤ ‖vectorDerivative‖ + ‖regularizerDerivative‖ := by
  simpa only [hvalue.fderiv, hvector.fderiv, hregularizer.fderiv] using
    norm_fderiv_value_le_of_nonzero hvector.differentiableAt hregularizer.differentiableAt hnonzero

/-- Any existing derivative has the same bound, including at a zero pair. -/
theorem norm_derivative_value_le
    {vector : E → V} {regularizer : E → ℝ} {point : E}
    {vectorDerivative : E →L[ℝ] V} {regularizerDerivative valueDerivative : E →L[ℝ] ℝ}
    (hvector : HasFDerivAt vector vectorDerivative point)
    (hregularizer : HasFDerivAt regularizer regularizerDerivative point)
    (hvalue : HasFDerivAt (fun other => value (regularizer other) (vector other))
      valueDerivative point) :
    ‖valueDerivative‖ ≤ ‖vectorDerivative‖ + ‖regularizerDerivative‖ := by
  by_cases hnonzero : vector point ≠ 0 ∨ regularizer point ≠ 0
  · exact norm_derivative_value_le_of_nonzero hvector hregularizer hvalue hnonzero
  · push Not at hnonzero
    have hminimum : IsLocalMin (fun other => value (regularizer other) (vector other)) point := by
      apply Filter.Eventually.of_forall
      intro other
      simp only [value, hnonzero.1, hnonzero.2, norm_zero, zero_pow two_ne_zero,
        add_zero, Real.sqrt_zero]
      exact Real.sqrt_nonneg _
    rw [hminimum.hasFDerivAt_eq_zero hvalue, norm_zero]
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)

end

end JSPPenrose.RegularizedNorm
