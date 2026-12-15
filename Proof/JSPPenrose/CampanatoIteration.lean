module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
Summable discrete Gronwall estimates and the coupled error/mean iteration
used for local Hessian estimates. The bounds follow directly from the two
recurrences. Geometric radii give an explicit summable weight and bound.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CampanatoIteration

noncomputable section

open scoped BigOperators

theorem summable_discrete_gronwall
    {value weight : ℕ → ℝ} {factor : ℝ}
    (hvalue : ∀ index, 0 ≤ value index)
    (hweight : ∀ index, 0 ≤ weight index) (hfactor : 0 ≤ factor)
    (hsummable : Summable weight)
    (hstep : ∀ index, value (index + 1) ≤ (1 + factor * weight index) * value index) :
    ∀ index, value index ≤ value 0 * Real.exp (factor * ∑' index, weight index) := by
  have hfinite : ∀ index, value index ≤
      value 0 * Real.exp (factor * ∑ previous ∈ Finset.range index, weight previous) := by
    intro index
    induction index with
    | zero => simp
    | succ index hinduction =>
      have hstepFactor : 0 ≤ 1 + factor * weight index :=
        add_nonneg zero_le_one (mul_nonneg hfactor (hweight index))
      have hexponential : 1 + factor * weight index ≤ Real.exp (factor * weight index) := by
        linarith [Real.add_one_le_exp (factor * weight index)]
      calc
        value (index + 1) ≤ (1 + factor * weight index) * value index := hstep index
        _ ≤ (1 + factor * weight index) *
            (value 0 * Real.exp (factor * ∑ previous ∈ Finset.range index, weight previous)) :=
          mul_le_mul_of_nonneg_left hinduction hstepFactor
        _ ≤ Real.exp (factor * weight index) *
            (value 0 * Real.exp (factor * ∑ previous ∈ Finset.range index, weight previous)) :=
          mul_le_mul_of_nonneg_right hexponential
            (mul_nonneg (hvalue 0) (Real.exp_nonneg _))
        _ = value 0 *
            Real.exp (factor * ∑ previous ∈ Finset.range (index + 1), weight previous) := by
          rw [Finset.sum_range_succ, mul_add, Real.exp_add]
          ring
  intro index
  apply (hfinite index).trans
  apply mul_le_mul_of_nonneg_left _ (hvalue 0)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left
    (hsummable.sum_le_tsum (Finset.range index) (fun previous _ => hweight previous)) hfactor

theorem summable_affine_gronwall
    {value weight : ℕ → ℝ} {factor sourceBound driftBound : ℝ}
    (hvalue : ∀ index, 0 ≤ value index)
    (hweight : ∀ index, 0 ≤ weight index)
    (hfactor : 0 ≤ factor) (hsourceBound : 0 ≤ sourceBound) (hdriftBound : 0 ≤ driftBound)
    (hsummable : Summable weight)
    (hstep : ∀ index,
      value (index + 1) ≤ (1 + factor * driftBound * weight index) * value index +
        factor * sourceBound * weight index) :
    ∀ index, value index ≤ (value 0 + sourceBound) *
      Real.exp (factor * (driftBound + 1) * ∑' index, weight index) := by
  have hshifted : ∀ index, value (index + 1) + sourceBound ≤
      (1 + factor * (driftBound + 1) * weight index) * (value index + sourceBound) := by
    intro index
    calc
      value (index + 1) + sourceBound ≤
          (1 + factor * driftBound * weight index) * value index +
            factor * sourceBound * weight index + sourceBound :=
        add_le_add_left (hstep index) sourceBound
      _ ≤ (1 + factor * (driftBound + 1) * weight index) *
          (value index + sourceBound) := by
        nlinarith [mul_nonneg (mul_nonneg hfactor (hweight index)) (hvalue index),
          mul_nonneg (mul_nonneg (mul_nonneg hfactor hdriftBound) (hweight index)) hsourceBound]
  have hbound := summable_discrete_gronwall
    (value := fun index => value index + sourceBound)
    (fun index => add_nonneg (hvalue index) hsourceBound) hweight
    (mul_nonneg hfactor (by linarith)) hsummable hshifted
  intro index
  exact (le_add_of_nonneg_right hsourceBound).trans (hbound index)

theorem coupled_quantity_step
    {error mean weight : ℕ → ℝ}
    {contraction perturbation meanGrowth sourceBound driftBound coupling : ℝ}
    (herror : ∀ index, 0 ≤ error index)
    (hweight : ∀ index, 0 ≤ weight index)
    (hperturbation : 0 ≤ perturbation) (hdriftBound : 0 ≤ driftBound)
    (hcoupling : 1 ≤ coupling) (habsorption : meanGrowth + coupling * contraction ≤ coupling)
    (herrorStep : ∀ index,
      error (index + 1) ≤ contraction * error index + perturbation * weight index *
        (sourceBound + driftBound * (mean index + error index)))
    (hmeanStep : ∀ index, mean (index + 1) ≤ mean index + meanGrowth * error index) :
    ∀ index, mean (index + 1) + coupling * error (index + 1) ≤
      (1 + coupling * perturbation * driftBound * weight index) *
        (mean index + coupling * error index) +
          coupling * perturbation * sourceBound * weight index := by
  intro index
  have hcouplingNonnegative : 0 ≤ coupling := le_trans zero_le_one hcoupling
  have herrorCoefficient : error index ≤ coupling * error index := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoupling (herror index)
  have habsorbed : mean index + meanGrowth * error index +
      coupling * (contraction * error index) ≤ mean index + coupling * error index := by
    nlinarith [mul_le_mul_of_nonneg_right habsorption (herror index)]
  have hperturbed :
      coupling * perturbation * weight index *
          (sourceBound + driftBound * (mean index + error index)) ≤
        coupling * perturbation * weight index *
          (sourceBound + driftBound * (mean index + coupling * error index)) := by
    apply mul_le_mul_of_nonneg_left _
      (mul_nonneg (mul_nonneg hcouplingNonnegative hperturbation) (hweight index))
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left (add_le_add_right herrorCoefficient _) hdriftBound) _
  calc
    mean (index + 1) + coupling * error (index + 1) ≤
        mean index + meanGrowth * error index + coupling *
          (contraction * error index + perturbation * weight index *
            (sourceBound + driftBound * (mean index + error index))) :=
      add_le_add (hmeanStep index)
        (mul_le_mul_of_nonneg_left (herrorStep index) hcouplingNonnegative)
    _ = (mean index + meanGrowth * error index + coupling * (contraction * error index)) +
        coupling * perturbation * weight index *
          (sourceBound + driftBound * (mean index + error index)) := by ring
    _ ≤ (mean index + coupling * error index) + coupling * perturbation * weight index *
        (sourceBound + driftBound * (mean index + coupling * error index)) :=
      add_le_add habsorbed hperturbed
    _ = _ := by ring

theorem coupled_sequences_bound
    {error mean weight : ℕ → ℝ}
    {contraction perturbation meanGrowth sourceBound driftBound : ℝ}
    (herror : ∀ index, 0 ≤ error index) (hmean : ∀ index, 0 ≤ mean index)
    (hweight : ∀ index, 0 ≤ weight index)
    (hcontractionNonnegative : 0 ≤ contraction) (hcontraction : contraction < 1)
    (hperturbation : 0 ≤ perturbation) (hmeanGrowth : 0 ≤ meanGrowth)
    (hsourceBound : 0 ≤ sourceBound) (hdriftBound : 0 ≤ driftBound)
    (hsummable : Summable weight)
    (herrorStep : ∀ index,
      error (index + 1) ≤ contraction * error index + perturbation * weight index *
        (sourceBound + driftBound * (mean index + error index)))
    (hmeanStep : ∀ index, mean (index + 1) ≤ mean index + meanGrowth * error index) :
    let coupling := (meanGrowth + 1) / (1 - contraction)
    ∀ index, mean index + coupling * error index ≤
      (mean 0 + coupling * error 0 + sourceBound) *
        Real.exp (coupling * perturbation * (driftBound + 1) * ∑' index, weight index) := by
  let coupling := (meanGrowth + 1) / (1 - contraction)
  have hdenominator : 0 < 1 - contraction := sub_pos.mpr hcontraction
  have hcoupling : 1 ≤ coupling := by
    apply (le_div_iff₀ hdenominator).mpr
    linarith
  have hcouplingNonnegative : 0 ≤ coupling := le_trans zero_le_one hcoupling
  have hcouplingIdentity : coupling * (1 - contraction) = meanGrowth + 1 :=
    div_mul_cancel₀ _ hdenominator.ne'
  have habsorption : meanGrowth + coupling * contraction ≤ coupling := by
    nlinarith [hcouplingIdentity]
  exact summable_affine_gronwall
    (value := fun index => mean index + coupling * error index)
    (factor := coupling * perturbation)
    (fun index => add_nonneg (hmean index) (mul_nonneg hcouplingNonnegative (herror index)))
    hweight (mul_nonneg hcouplingNonnegative hperturbation) hsourceBound hdriftBound hsummable
    (coupled_quantity_step herror hweight hperturbation hdriftBound hcoupling habsorption
      herrorStep hmeanStep)

theorem geometric_scale_weights
    {initialRadius ratio exponent : ℝ}
    (hinitialRadius : 0 ≤ initialRadius) (hratio : 0 ≤ ratio) (hratioLessOne : ratio < 1)
    (hexponent : 0 < exponent) :
    Summable (fun index : ℕ => (initialRadius * ratio ^ index) ^ exponent) ∧
      (∑' index : ℕ, (initialRadius * ratio ^ index) ^ exponent) =
        initialRadius ^ exponent / (1 - ratio ^ exponent) := by
  have hpower (index : ℕ) : (initialRadius * ratio ^ index) ^ exponent =
      initialRadius ^ exponent * (ratio ^ exponent) ^ index := by
    rw [Real.mul_rpow hinitialRadius (pow_nonneg hratio index),
      ← Real.rpow_natCast_mul hratio index exponent,
      mul_comm (index : ℝ) exponent, Real.rpow_mul_natCast hratio exponent index]
  have hratioPower : 0 ≤ ratio ^ exponent := Real.rpow_nonneg hratio exponent
  have hratioPowerLessOne : ratio ^ exponent < 1 :=
    Real.rpow_lt_one hratio hratioLessOne hexponent
  have hgeometric := summable_geometric_of_lt_one hratioPower hratioPowerLessOne
  constructor
  · simpa only [hpower] using hgeometric.mul_left (initialRadius ^ exponent)
  · simp only [hpower, tsum_mul_left,
      tsum_geometric_of_lt_one hratioPower hratioPowerLessOne, div_eq_mul_inv]

theorem coupled_geometric_sequences_bound
    {error mean : ℕ → ℝ}
    {contraction perturbation meanGrowth sourceBound driftBound initialRadius ratio exponent : ℝ}
    (herror : ∀ index, 0 ≤ error index) (hmean : ∀ index, 0 ≤ mean index)
    (hcontractionNonnegative : 0 ≤ contraction) (hcontraction : contraction < 1)
    (hperturbation : 0 ≤ perturbation) (hmeanGrowth : 0 ≤ meanGrowth)
    (hsourceBound : 0 ≤ sourceBound) (hdriftBound : 0 ≤ driftBound)
    (hinitialRadius : 0 ≤ initialRadius) (hratio : 0 ≤ ratio) (hratioLessOne : ratio < 1)
    (hexponent : 0 < exponent)
    (herrorStep : ∀ index,
      error (index + 1) ≤ contraction * error index +
        perturbation * (initialRadius * ratio ^ index) ^ exponent *
          (sourceBound + driftBound * (mean index + error index)))
    (hmeanStep : ∀ index, mean (index + 1) ≤ mean index + meanGrowth * error index) :
    let coupling := (meanGrowth + 1) / (1 - contraction)
    ∀ index, mean index + coupling * error index ≤
      (mean 0 + coupling * error 0 + sourceBound) *
        Real.exp (coupling * perturbation * (driftBound + 1) *
          (initialRadius ^ exponent / (1 - ratio ^ exponent))) := by
  have hweights := geometric_scale_weights hinitialRadius hratio hratioLessOne hexponent
  have hbound := coupled_sequences_bound herror hmean
    (fun index => Real.rpow_nonneg (mul_nonneg hinitialRadius (pow_nonneg hratio index)) exponent)
    hcontractionNonnegative hcontraction hperturbation hmeanGrowth hsourceBound hdriftBound
    hweights.1 herrorStep hmeanStep
  simpa only [hweights.2] using hbound

end

end JSPPenrose.CampanatoIteration
