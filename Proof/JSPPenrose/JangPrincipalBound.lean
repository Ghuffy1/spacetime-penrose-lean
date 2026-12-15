module

public import JSPPenrose.JangPrincipal

/-!
The graph principal coefficient is bounded independently of the gradient.
This gives a bounded bilinear energy on the intrinsic Sobolev completion.
-/

@[expose] public section

namespace JSPPenrose.Jang

noncomputable section

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem graphPrincipal_norm_le_two (gradient : V) : ‖graphPrincipal gradient‖ ≤ 2 := by
  let weight := graphWeight gradient
  have hweight : 0 < weight := graphWeight_pos gradient
  have hone : 1 ≤ weight := one_le_graphWeight gradient
  have hinverse : weight⁻¹ ≤ 1 := by
    simpa only [one_div] using (div_le_one hweight).mpr hone
  have hratio : (weight ^ 3)⁻¹ * ‖gradient‖ ^ 2 ≤ 1 := by
    have hsquare : ‖gradient‖ ^ 2 ≤ weight ^ 2 := by
      have h := graphWeight_sq gradient
      change weight ^ 2 = 1 + ‖gradient‖ ^ 2 at h
      linarith
    have hcubic : weight ^ 2 ≤ weight ^ 3 := by
      calc
        weight ^ 2 = weight ^ 2 * 1 := (mul_one _).symm
        _ ≤ weight ^ 2 * weight := mul_le_mul_of_nonneg_left hone (sq_nonneg _)
        _ = weight ^ 3 := by ring
    have h := (div_le_one (pow_pos hweight 3)).mpr (hsquare.trans hcubic)
    simpa only [div_eq_mul_inv, mul_comm] using h
  calc
    ‖graphPrincipal gradient‖ ≤
        ‖weight⁻¹ • ContinuousLinearMap.id ℝ V‖ +
          ‖(weight ^ 3)⁻¹ • (innerSL ℝ gradient).smulRight gradient‖ := norm_sub_le _ _
    _ = weight⁻¹ * ‖ContinuousLinearMap.id ℝ V‖ +
        (weight ^ 3)⁻¹ * ‖gradient‖ ^ 2 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hweight), abs_of_pos (inv_pos.mpr (pow_pos hweight 3)),
        ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
      ring
    _ ≤ weight⁻¹ * 1 + (weight ^ 3)⁻¹ * ‖gradient‖ ^ 2 := by
      have hidentity : ‖ContinuousLinearMap.id ℝ V‖ ≤ 1 :=
        ContinuousLinearMap.norm_id_le
      have hweighted := mul_le_mul_of_nonneg_left hidentity (inv_nonneg.mpr hweight.le)
      simpa only using! add_le_add hweighted (le_refl ((weight ^ 3)⁻¹ * ‖gradient‖ ^ 2))
    _ ≤ 2 := by linarith

theorem graphPrincipal_pairing_bound (gradient first second : V) :
    |inner ℝ (graphPrincipal gradient first) second| ≤ 2 * ‖first‖ * ‖second‖ := by
  calc
    |inner ℝ (graphPrincipal gradient first) second| ≤
        ‖graphPrincipal gradient first‖ * ‖second‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖graphPrincipal gradient‖ * ‖first‖) * ‖second‖ :=
      mul_le_mul_of_nonneg_right ((graphPrincipal gradient).le_opNorm first) (norm_nonneg second)
    _ ≤ 2 * ‖first‖ * ‖second‖ := by
      gcongr
      exact graphPrincipal_norm_le_two gradient

end

end JSPPenrose.Jang
