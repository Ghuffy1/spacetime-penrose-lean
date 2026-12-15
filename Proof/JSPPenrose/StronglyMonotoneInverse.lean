module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-!
A globally Lipschitz, strongly monotone Hilbert-space map has an inverse.
The proof constructs a contracting explicit descent map for every source.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem stronglyMonotone_map_bijective (operator : H → H)
    (constant bound : ℝ) (hconstant : 0 < constant) (hbound : 0 ≤ bound)
    (hmonotone : ∀ first second, constant * ‖first - second‖ ^ 2 ≤
      inner ℝ (operator first - operator second) (first - second))
    (hlipschitz : ∀ first second, ‖operator first - operator second‖ ≤ bound * ‖first - second‖) :
    Function.Bijective operator := by
  classical
  have hinjective : Function.Injective operator := by
    intro first second hequal
    have h := hmonotone first second
    rw [hequal, sub_self, inner_zero_left] at h
    have hzero : ‖first - second‖ ^ 2 = 0 := by
      apply le_antisymm _ (sq_nonneg _)
      by_contra hpositive
      exact (not_lt_of_ge h) (mul_pos hconstant (lt_of_not_ge hpositive))
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  refine ⟨hinjective, ?_⟩
  intro source
  let denominator := (bound + constant + 1) ^ 2
  let step := constant / denominator
  have hdenominator : 0 < denominator := by dsimp only [denominator]; positivity
  have hstep : 0 < step := div_pos hconstant hdenominator
  have hconstantDenominator : constant ^ 2 < denominator := by
    dsimp only [denominator]
    nlinarith
  have hboundDenominator : bound ^ 2 ≤ denominator := by
    dsimp only [denominator]
    nlinarith
  have hproduct : step * bound ^ 2 ≤ constant := by
    dsimp only [step]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hdenominator).mpr
    exact mul_le_mul_of_nonneg_left hboundDenominator hconstant.le
  have hsmall : constant * step < 1 := by
    dsimp only [step]
    rw [← mul_div_assoc, div_lt_one hdenominator]
    simpa only [pow_two] using hconstantDenominator
  let contractionSquare := 1 - 2 * constant * step + step ^ 2 * bound ^ 2
  have hcontractionUpper : contractionSquare < 1 := by
    have hscaled := mul_le_mul_of_nonneg_left hproduct hstep.le
    dsimp only [contractionSquare]
    nlinarith [mul_pos hconstant hstep]
  by_cases htrivial : Subsingleton H
  · letI := htrivial
    exact ⟨0, Subsingleton.elim _ _⟩
  have hnonnegative : 0 ≤ contractionSquare := by
    have hconstantBound : constant ≤ bound := by
      letI : Nontrivial H := not_subsingleton_iff_nontrivial.mp htrivial
      obtain ⟨first, second, hne⟩ := exists_pair_ne H
      have hnorm : 0 < ‖first - second‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have h := (hmonotone first second).trans (real_inner_le_norm _ _)
      have h' := mul_le_mul_of_nonneg_right (hlipschitz first second) hnorm.le
      have hmul : constant * ‖first - second‖ ^ 2 ≤ bound * ‖first - second‖ ^ 2 := by
        nlinarith only [h, h']
      exact (mul_le_mul_iff_left₀ (sq_pos_of_pos hnorm)).mp hmul
    dsimp only [contractionSquare]
    have hcomparison := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hconstant.le hconstantBound 2) (sq_nonneg step)
    nlinarith [sq_nonneg (1 - constant * step)]
  let descent : H → H := fun value => value - step • (operator value - source)
  have hdescent : LipschitzWith (NNReal.mk (Real.sqrt contractionSquare) (Real.sqrt_nonneg _)) descent := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro first second
    have hpair := hmonotone first second
    rw [real_inner_comm] at hpair
    have hnorm := hlipschitz first second
    have hsquare := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hbound (norm_nonneg _))).mpr hnorm
    have hdifference : descent first - descent second =
        (first - second) - step • (operator first - operator second) := by
      dsimp only [descent]
      simp only [smul_sub]
      abel
    rw [hdifference]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hstep]
    simp only [mul_pow, Real.sq_sqrt hnonnegative]
    have hscaledPair := mul_le_mul_of_nonneg_left hpair (by positivity : 0 ≤ 2 * step)
    have hscaledNorm := mul_le_mul_of_nonneg_left hsquare (sq_nonneg step)
    dsimp only [contractionSquare]
    nlinarith only [hscaledPair, hscaledNorm]
  have hcontracting : ContractingWith (NNReal.mk (Real.sqrt contractionSquare) (Real.sqrt_nonneg _)) descent := by
    refine ⟨?_, hdescent⟩
    change Real.sqrt contractionSquare < 1
    have hsquare := Real.sq_sqrt hnonnegative
    nlinarith [Real.sqrt_nonneg contractionSquare]
  obtain ⟨solution, hfixed, _, _⟩ := hcontracting.exists_fixedPoint 0 (edist_ne_top _ _)
  refine ⟨solution, ?_⟩
  have hzero : step • (operator solution - source) = 0 := by
    have h := hfixed.eq
    change solution - step • (operator solution - source) = solution at h
    have h' := congrArg (fun value => solution - value) h
    simpa only [sub_sub_cancel, sub_self] using h'
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left hstep.ne')

theorem exists_lipschitz_inverse_of_stronglyMonotone (operator : H → H)
    (constant bound : ℝ) (hconstant : 0 < constant) (hbound : 0 ≤ bound)
    (hmonotone : ∀ first second, constant * ‖first - second‖ ^ 2 ≤
      inner ℝ (operator first - operator second) (first - second))
    (hlipschitz : ∀ first second, ‖operator first - operator second‖ ≤ bound * ‖first - second‖) :
    ∃ inverse : H → H,
      (∀ source, operator (inverse source) = source) ∧
      (∀ value, inverse (operator value) = value) ∧
      LipschitzWith ⟨constant⁻¹, (inv_pos.mpr hconstant).le⟩ inverse := by
  classical
  have hbijective := stronglyMonotone_map_bijective operator constant bound hconstant hbound
    hmonotone hlipschitz
  let inverse := Function.surjInv hbijective.2
  have hright : ∀ source, operator (inverse source) = source := Function.surjInv_eq hbijective.2
  refine ⟨inverse, hright, Function.leftInverse_surjInv hbijective, ?_⟩
  change LipschitzWith (NNReal.mk constant⁻¹ (inv_pos.mpr hconstant).le) inverse
  rw [lipschitzWith_iff_norm_sub_le]
  intro first second
  by_cases hequal : inverse first = inverse second
  · simp only [hequal, sub_self, norm_zero]
    positivity
  have hnorm : 0 < ‖inverse first - inverse second‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hequal)
  have h := hmonotone (inverse first) (inverse second)
  rw [hright, hright] at h
  have hinner := real_inner_le_norm (first - second) (inverse first - inverse second)
  have hlinear : constant * ‖inverse first - inverse second‖ ≤ ‖first - second‖ := by
    apply (mul_le_mul_iff_left₀ hnorm).mp
    calc
      constant * ‖inverse first - inverse second‖ * ‖inverse first - inverse second‖ =
          constant * ‖inverse first - inverse second‖ ^ 2 := by ring
      _ ≤ inner ℝ (first - second) (inverse first - inverse second) := h
      _ ≤ ‖first - second‖ * ‖inverse first - inverse second‖ := hinner
  change ‖inverse first - inverse second‖ ≤ constant⁻¹ * ‖first - second‖
  calc
    ‖inverse first - inverse second‖ = constant⁻¹ * (constant * ‖inverse first - inverse second‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ hconstant.ne', one_mul]
    _ ≤ constant⁻¹ * ‖first - second‖ := mul_le_mul_of_nonneg_left hlinear (inv_pos.mpr hconstant).le

end

end JSPPenrose
