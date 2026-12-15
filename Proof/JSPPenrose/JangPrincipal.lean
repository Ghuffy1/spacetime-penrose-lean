module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
The derivative of the normalized graph gradient is the principal
coefficient of the prescribed graph mean-curvature equation. Its
ellipticity lower bound is explicit on every bounded gradient set.
-/

@[expose] public section

namespace JSPPenrose.Jang

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def graphWeight (vector : V) : ℝ := Real.sqrt (1 + ‖vector‖ ^ 2)

def graphFlux (vector : V) : V := (graphWeight vector)⁻¹ • vector

def graphPrincipal (gradient : V) : V →L[ℝ] V :=
  (graphWeight gradient)⁻¹ • ContinuousLinearMap.id ℝ V -
    ((graphWeight gradient) ^ 3)⁻¹ • (innerSL ℝ gradient).smulRight gradient

theorem graphWeight_pos (vector : V) : 0 < graphWeight vector :=
  Real.sqrt_pos.mpr (by positivity)

theorem graphWeight_sq (vector : V) : (graphWeight vector) ^ 2 = 1 + ‖vector‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem one_le_graphWeight (vector : V) : 1 ≤ graphWeight vector := by
  have hsquare := graphWeight_sq vector
  have hpositive := graphWeight_pos vector
  nlinarith [sq_nonneg ‖vector‖]

theorem graphWeight_le_of_norm_le (vector : V) {bound : ℝ} (hbound : ‖vector‖ ≤ bound) :
    graphWeight vector ≤ Real.sqrt (1 + bound ^ 2) := by
  apply Real.sqrt_le_sqrt
  have hnonnegative : 0 ≤ bound := (norm_nonneg vector).trans hbound
  nlinarith [norm_nonneg vector]

theorem hasFDerivAt_graphFlux (vector : V) :
    HasFDerivAt graphFlux (graphPrincipal vector) vector := by
  have hnorm := (hasStrictFDerivAt_norm_sq vector).hasFDerivAt
  have hweight : HasFDerivAt graphWeight
      ((1 / (2 * graphWeight vector)) • (2 • innerSL ℝ vector)) vector :=
    (hnorm.const_add 1).sqrt (by positivity)
  have hinverse := (hasDerivAt_inv (graphWeight_pos vector).ne').comp_hasFDerivAt vector hweight
  have hproduct := hinverse.smul (hasFDerivAt_id vector)
  change HasFDerivAt graphFlux _ vector at hproduct
  apply hproduct.congr_fderiv
  ext direction
  simp only [graphPrincipal, Function.comp_apply, id_eq, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  change (graphWeight vector)⁻¹ • direction +
      (-((graphWeight vector) ^ 2)⁻¹ *
        ((1 / (2 * graphWeight vector)) * (2 * inner ℝ vector direction))) • vector =
    (graphWeight vector)⁻¹ • direction -
      ((graphWeight vector) ^ 3)⁻¹ • ((inner ℝ vector direction) • vector)
  have hcoefficient :
      -((graphWeight vector) ^ 2)⁻¹ *
        ((1 / (2 * graphWeight vector)) * (2 * inner ℝ vector direction)) =
          -((graphWeight vector) ^ 3)⁻¹ * inner ℝ vector direction := by
    field_simp [(graphWeight_pos vector).ne']
  rw [hcoefficient, neg_mul, neg_smul, smul_smul, sub_eq_add_neg]

theorem graphFlux_smooth : ContDiff ℝ ∞ (graphFlux : V → V) := by
  have hsquare : ContDiff ℝ ∞ (fun vector : V => 1 + ‖vector‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hweight : ContDiff ℝ ∞ (graphWeight : V → ℝ) :=
    hsquare.sqrt (fun vector => by positivity)
  exact (hweight.inv (fun vector => (graphWeight_pos vector).ne')).smul contDiff_id

theorem inner_graphPrincipal (gradient vector : V) :
    inner ℝ vector (graphPrincipal gradient vector) =
      ‖vector‖ ^ 2 / graphWeight gradient -
        (inner ℝ gradient vector) ^ 2 / (graphWeight gradient) ^ 3 := by
  simp only [graphPrincipal, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm vector gradient]
  ring

theorem graphPrincipal_lower_bound (gradient vector : V) :
    ‖vector‖ ^ 2 / (graphWeight gradient) ^ 3 ≤
      inner ℝ vector (graphPrincipal gradient vector) := by
  rw [inner_graphPrincipal]
  have hpositive := graphWeight_pos gradient
  have hsquare := graphWeight_sq gradient
  have hcauchy : (inner ℝ gradient vector) ^ 2 ≤ ‖gradient‖ ^ 2 * ‖vector‖ ^ 2 := by
    simpa only [pow_two, real_inner_self_eq_norm_sq] using
      real_inner_mul_inner_self_le gradient vector
  apply (div_le_iff₀ (pow_pos hpositive 3)).mpr
  calc
    ‖vector‖ ^ 2 ≤
        ‖vector‖ ^ 2 * (graphWeight gradient) ^ 2 - (inner ℝ gradient vector) ^ 2 := by
      rw [hsquare]
      nlinarith
    _ = (‖vector‖ ^ 2 / graphWeight gradient -
      (inner ℝ gradient vector) ^ 2 / (graphWeight gradient) ^ 3) *
        (graphWeight gradient) ^ 3 := by
      field_simp [hpositive.ne']

theorem graphPrincipal_upper_bound (gradient vector : V) :
    inner ℝ vector (graphPrincipal gradient vector) ≤ ‖vector‖ ^ 2 := by
  rw [inner_graphPrincipal]
  have hpositive := graphWeight_pos gradient
  calc
    ‖vector‖ ^ 2 / graphWeight gradient -
        (inner ℝ gradient vector) ^ 2 / (graphWeight gradient) ^ 3 ≤
        ‖vector‖ ^ 2 / graphWeight gradient :=
      sub_le_self _ (div_nonneg (sq_nonneg _) (pow_pos hpositive 3).le)
    _ ≤ ‖vector‖ ^ 2 := by
      apply (div_le_iff₀ hpositive).mpr
      nlinarith [one_le_graphWeight gradient, sq_nonneg ‖vector‖]

theorem graphPrincipal_pos (gradient : V) {vector : V} (hvector : vector ≠ 0) :
    0 < inner ℝ vector (graphPrincipal gradient vector) :=
  (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hvector))
    (pow_pos (graphWeight_pos gradient) 3)).trans_le (graphPrincipal_lower_bound gradient vector)

theorem graphPrincipal_uniform_ellipticity (gradient vector : V) {bound : ℝ}
    (hbound : ‖gradient‖ ≤ bound) :
    (Real.sqrt (1 + bound ^ 2))⁻¹ ^ 3 * ‖vector‖ ^ 2 ≤
      inner ℝ vector (graphPrincipal gradient vector) := by
  have hweightBound := graphWeight_le_of_norm_le gradient hbound
  calc
    (Real.sqrt (1 + bound ^ 2))⁻¹ ^ 3 * ‖vector‖ ^ 2 =
        ‖vector‖ ^ 2 / (Real.sqrt (1 + bound ^ 2)) ^ 3 := by
      rw [inv_pow, div_eq_mul_inv, mul_comm]
    _ ≤ ‖vector‖ ^ 2 / (graphWeight gradient) ^ 3 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (graphWeight_pos gradient) 3)
        (pow_le_pow_left₀ (graphWeight_pos gradient).le hweightBound 3)
    _ ≤ inner ℝ vector (graphPrincipal gradient vector) := graphPrincipal_lower_bound gradient vector

end

end JSPPenrose.Jang
