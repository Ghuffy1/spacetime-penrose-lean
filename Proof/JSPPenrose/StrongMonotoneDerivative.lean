module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A genuine derivative retains the quadratic lower bound of a strongly monotone map. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped RealInnerProductSpace

namespace JSPPenrose

theorem HasFDerivAt.coercive_of_strongly_monotone
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {function : E → E} {derivative : E →L[ℝ] E} {point : E}
    (hdifferentiable : HasFDerivAt function derivative point) (ellipticity : ℝ)
    (hmonotone : ∀ first second, ellipticity * ‖first - second‖ ^ 2 ≤
      inner ℝ (function first - function second) (first - second)) (vector : E) :
    ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (derivative vector) vector := by
  let path : ℝ → E := fun time => point + time • vector
  let pairing : ℝ → ℝ := fun time =>
    inner ℝ (function (path time)) vector - ellipticity * ‖vector‖ ^ 2 * time
  have hpath : HasDerivAt path vector 0 := by
    simpa only [path, id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const vector).const_add point
  have hchain : HasDerivAt (fun time => function (path time)) (derivative vector) 0 := by
    have hderivative : HasFDerivAt function derivative (path 0) := by
      simpa only [path, zero_smul, add_zero] using hdifferentiable
    exact hderivative.comp_hasDerivAt 0 hpath
  have hpairing : HasDerivAt pairing
      (inner ℝ (derivative vector) vector - ellipticity * ‖vector‖ ^ 2) 0 := by
    have hfirst := hchain.inner ℝ (hasDerivAt_const (0 : ℝ) vector)
    have hsecond := (hasDerivAt_id (0 : ℝ)).const_mul (ellipticity * ‖vector‖ ^ 2)
    have hdifference := hfirst.sub hsecond
    change HasDerivAt pairing
      (inner ℝ (function (path 0)) 0 + inner ℝ (derivative vector) vector -
        ellipticity * ‖vector‖ ^ 2 * 1) 0 at hdifference
    simpa only [inner_zero_right, zero_add, mul_one] using hdifference
  have hmonotonePairing : Monotone pairing := by
    intro first second hle
    rcases eq_or_lt_of_le hle with hequal | hless
    · subst second
      exact le_rfl
    have hpositive : 0 < second - first := sub_pos.mpr hless
    have h := hmonotone (path second) (path first)
    have hdifference : path second - path first = (second - first) • vector := by
      dsimp only [path]
      module
    rw [hdifference, norm_smul, Real.norm_eq_abs, abs_of_pos hpositive,
      inner_smul_right, inner_sub_left] at h
    have hquotient : ellipticity * ‖vector‖ ^ 2 * (second - first) ≤
        inner ℝ (function (path second)) vector - inner ℝ (function (path first)) vector := by
      apply (mul_le_mul_iff_of_pos_left hpositive).mp
      nlinarith only [h]
    dsimp only [pairing]
    linarith only [hquotient]
  have hnonnegative := hpairing.nonneg_of_monotone hmonotonePairing
  linarith only [hnonnegative]

end JSPPenrose

end
