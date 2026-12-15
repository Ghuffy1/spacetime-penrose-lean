module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Tactic

/-!
A measurable uniformly elliptic linear operator realizes the difference
of a strongly monotone Lipschitz map at any two vectors. The skew part
preserves the coercive quadratic form.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open MeasureTheory
open scoped Classical RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def secantEllipticOperator (ellipticity : ℝ) (difference imageDifference : V) : V →L[ℝ] V :=
  if difference = 0 then ellipticity • ContinuousLinearMap.id ℝ V else
    (inner ℝ imageDifference difference / ‖difference‖ ^ 2) • ContinuousLinearMap.id ℝ V +
      (‖difference‖ ^ 2)⁻¹ •
        (InnerProductSpace.rankOne ℝ imageDifference difference -
          InnerProductSpace.rankOne ℝ difference imageDifference)

theorem secantEllipticOperator_apply_difference
    (ellipticity : ℝ) (difference imageDifference : V)
    (hzero : difference = 0 → imageDifference = 0) :
    secantEllipticOperator ellipticity difference imageDifference difference = imageDifference := by
  classical
  by_cases hdifference : difference = 0
  · simp [secantEllipticOperator, hdifference, hzero hdifference]
  · have hnorm : ‖difference‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hdifference)
    simp only [secantEllipticOperator, if_neg hdifference, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.sub_apply,
      InnerProductSpace.rankOne_apply, real_inner_self_eq_norm_sq, smul_sub, smul_smul]
    have hscalar : (inner ℝ imageDifference difference / ‖difference‖ ^ 2) =
        (‖difference‖ ^ 2)⁻¹ * inner ℝ imageDifference difference := div_eq_inv_mul _ _
    rw [hscalar, inv_mul_cancel₀ hnorm, one_smul]
    abel

theorem secantEllipticOperator_quadratic
    (ellipticity : ℝ) (difference imageDifference vector : V) (hdifference : difference ≠ 0) :
    inner ℝ (secantEllipticOperator ellipticity difference imageDifference vector) vector =
      (inner ℝ imageDifference difference / ‖difference‖ ^ 2) * ‖vector‖ ^ 2 := by
  simp only [secantEllipticOperator, if_neg hdifference, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.sub_apply,
    InnerProductSpace.rankOne_apply, inner_add_left, real_inner_smul_left, inner_sub_left,
    real_inner_self_eq_norm_sq]
  ring

theorem secantEllipticOperator_coercive
    (ellipticity : ℝ) (difference imageDifference : V)
    (hmonotone : ellipticity * ‖difference‖ ^ 2 ≤ inner ℝ imageDifference difference) :
    ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤
      inner ℝ (secantEllipticOperator ellipticity difference imageDifference vector) vector := by
  classical
  intro vector
  by_cases hdifference : difference = 0
  · simp only [secantEllipticOperator, if_pos hdifference, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, le_refl]
  · rw [secantEllipticOperator_quadratic ellipticity difference imageDifference vector hdifference]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hdifference))).mpr hmonotone

theorem secantEllipticOperator_norm_le
    (ellipticity bound : ℝ) (hellipticity : 0 ≤ ellipticity) (hbound : 0 ≤ bound)
    (hellipticityBound : ellipticity ≤ bound) (difference imageDifference : V)
    (hlipschitz : ‖imageDifference‖ ≤ bound * ‖difference‖) :
    ‖secantEllipticOperator ellipticity difference imageDifference‖ ≤ 3 * bound := by
  classical
  by_cases hdifference : difference = 0
  · simp only [secantEllipticOperator, if_pos hdifference, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hellipticity]
    have hnorm := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V)
    nlinarith
  · have hnormPositive : 0 < ‖difference‖ := norm_pos_iff.mpr hdifference
    have hnormSquare : 0 < ‖difference‖ ^ 2 := sq_pos_of_pos hnormPositive
    have hscalar : |inner ℝ imageDifference difference / ‖difference‖ ^ 2| ≤ bound := by
      rw [abs_div, abs_of_pos hnormSquare, div_le_iff₀ hnormSquare]
      have hinner := abs_real_inner_le_norm imageDifference difference
      have hproduct := mul_le_mul_of_nonneg_right hlipschitz (norm_nonneg difference)
      nlinarith
    have hrank : ‖(‖difference‖ ^ 2)⁻¹ •
        (InnerProductSpace.rankOne ℝ imageDifference difference -
          InnerProductSpace.rankOne ℝ difference imageDifference)‖ ≤ 2 * bound := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnormSquare)]
      apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hnormSquare.le)).trans
      rw [InnerProductSpace.norm_rankOne, InnerProductSpace.norm_rankOne,
        inv_mul_le_iff₀ hnormSquare]
      have hproduct := mul_le_mul_of_nonneg_right hlipschitz (norm_nonneg difference)
      nlinarith
    have hid : ‖(inner ℝ imageDifference difference / ‖difference‖ ^ 2) •
        ContinuousLinearMap.id ℝ V‖ ≤ bound := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V))
        (abs_nonneg _)).trans (by simpa only [mul_one] using hscalar)
    have hsum := norm_add_le
      ((inner ℝ imageDifference difference / ‖difference‖ ^ 2) • ContinuousLinearMap.id ℝ V)
      ((‖difference‖ ^ 2)⁻¹ •
        (InnerProductSpace.rankOne ℝ imageDifference difference -
          InnerProductSpace.rankOne ℝ difference imageDifference))
    simp only [secantEllipticOperator, if_neg hdifference]
    linarith

theorem measurable_secantEllipticOperator
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (ellipticity : ℝ) : Measurable (fun pair : V × V =>
      secantEllipticOperator ellipticity pair.1 pair.2) := by
  classical
  unfold secantEllipticOperator
  apply Measurable.ite (isClosed_eq continuous_fst continuous_const).measurableSet measurable_const
  have hnormSquare : Measurable (fun pair : V × V => ‖pair.1‖ ^ 2) :=
    (continuous_fst.norm.pow 2).measurable
  have hrank : Continuous (fun pair : V × V => InnerProductSpace.rankOne ℝ pair.1 pair.2) :=
    ((InnerProductSpace.rankOne ℝ).continuous.comp continuous_fst).clm_apply continuous_snd
  exact (((measurable_snd.inner measurable_fst).div hnormSquare).smul
    measurable_const).add
      (hnormSquare.inv.smul ((hrank.comp continuous_swap).measurable.sub hrank.measurable))

theorem secantEllipticOperator_realizes_monotone_map
    (map : V → V) (ellipticity bound : ℝ)
    (hellipticity : 0 ≤ ellipticity) (hbound : 0 ≤ bound) (hellipticityBound : ellipticity ≤ bound)
    (hmonotone : ∀ first second,
      ellipticity * ‖first - second‖ ^ 2 ≤ inner ℝ (map first - map second) (first - second))
    (hlipschitz : ∀ first second, ‖map first - map second‖ ≤ bound * ‖first - second‖)
    (first second : V) :
    let operator := secantEllipticOperator ellipticity (first - second) (map first - map second)
    operator (first - second) = map first - map second ∧
      (∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (operator vector) vector) ∧
      ‖operator‖ ≤ 3 * bound := by
  refine ⟨secantEllipticOperator_apply_difference ellipticity _ _ ?_,
    secantEllipticOperator_coercive ellipticity _ _ (hmonotone first second),
    secantEllipticOperator_norm_le ellipticity bound hellipticity hbound hellipticityBound _ _
      (hlipschitz first second)⟩
  intro hzero
  exact sub_eq_zero.mpr (congrArg map (sub_eq_zero.mp hzero))

end

end JSPPenrose
