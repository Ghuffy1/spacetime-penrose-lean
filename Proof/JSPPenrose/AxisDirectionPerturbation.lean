module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Bounds for the unit direction, including arbitrary directions at a zero gradient. -/

@[expose] public section

noncomputable section

namespace JSPPenrose

open NormedSpace

theorem axis_direction_perturbation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (reference vector axis : E) (hreference : reference ≠ 0)
    (haxis : ‖axis‖ ≤ 1) (hvector : ‖vector‖ • axis = vector) :
    ‖axis - normalize reference‖ ≤ 2 ∧
      ‖reference‖ * ‖axis - normalize reference‖ ≤ 2 * ‖vector - reference‖ := by
  have hreferenceNorm : ‖normalize reference‖ = 1 := norm_normalize hreference
  have hbounded : ‖axis - normalize reference‖ ≤ 2 := by
    have htriangle := norm_sub_le axis (normalize reference)
    rw [hreferenceNorm] at htriangle
    linarith
  refine ⟨hbounded, ?_⟩
  have hidentity : ‖reference‖ • (axis - normalize reference) =
      (vector - reference) + (‖reference‖ - ‖vector‖) • axis := by
    rw [smul_sub, norm_smul_normalize, sub_smul, hvector]
    abel
  have hnorm : ‖reference‖ * ‖axis - normalize reference‖ =
      ‖(vector - reference) + (‖reference‖ - ‖vector‖) • axis‖ := by
    have h := congrArg norm hidentity
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg reference)] using h
  rw [hnorm]
  calc
    _ ≤ ‖vector - reference‖ + ‖(‖reference‖ - ‖vector‖) • axis‖ := norm_add_le _ _
    _ = ‖vector - reference‖ + |‖reference‖ - ‖vector‖| * ‖axis‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖vector - reference‖ + |‖reference‖ - ‖vector‖| := by
      have h := mul_le_mul_of_nonneg_left haxis (abs_nonneg (‖reference‖ - ‖vector‖))
      simpa only [mul_one] using add_le_add le_rfl h
    _ ≤ ‖vector - reference‖ + ‖vector - reference‖ := by
      apply add_le_add le_rfl
      simpa only [norm_sub_rev] using abs_norm_sub_norm_le reference vector
    _ = _ := by ring

theorem axis_direction_affine_perturbation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (reference derivative axis : E) (scale minimumSlope : ℝ)
    (hscale : 0 ≤ scale) (hminimum : 0 < minimumSlope)
    (hslope : minimumSlope ≤ ‖reference‖)
    (haxis : ‖axis‖ ≤ 1)
    (hvector : ‖reference + scale • derivative‖ • axis = reference + scale • derivative) :
    ‖axis - normalize reference‖ ≤ 2 ∧
      ‖axis - normalize reference‖ ≤ (2 / minimumSlope) * scale * ‖derivative‖ := by
  have hreference : reference ≠ 0 := norm_pos_iff.mp (hminimum.trans_le hslope)
  obtain ⟨hbounded, hscaled⟩ := axis_direction_perturbation reference
    (reference + scale • derivative) axis hreference haxis hvector
  have hnorm : ‖reference + scale • derivative - reference‖ = scale * ‖derivative‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale]
  rw [hnorm] at hscaled
  refine ⟨hbounded, ?_⟩
  have hsmall : minimumSlope * ‖axis - normalize reference‖ ≤ 2 * (scale * ‖derivative‖) :=
    (mul_le_mul_of_nonneg_right hslope (norm_nonneg _)).trans hscaled
  have hdivide : ‖axis - normalize reference‖ ≤ 2 * (scale * ‖derivative‖) / minimumSlope :=
    (le_div_iff₀ hminimum).mpr (by simpa only [mul_comm] using hsmall)
  exact hdivide.trans_eq (by ring)

end JSPPenrose
