module

public import JSPPenrose.CollarStrictDEC

/-!
An explicit large-parameter choice for the first collar interval. The constants
and lapse scale are fixed before the parameter and the constraint components.
-/

@[expose] public section

namespace JSPPenrose.CollarConstraint

noncomputable section

theorem large_negative_normal_controls_tangential_ratio
    (normal tangential bound gap : ℝ) (hbound : 0 ≤ bound) (hgap : 0 < gap)
    (hnormal : normal ≤ -(1 + 4 * bound ^ 2 / gap))
    (htangential : |tangential| ≤ bound) :
    normal < 0 ∧ tangential ^ 2 / (2 * |normal|) < gap / 4 := by
  have hquotient : 0 ≤ 4 * bound ^ 2 / gap :=
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg bound)) hgap.le
  have hnegative : normal < 0 := by linarith only [hnormal, hquotient]
  have habsolute : 1 + 4 * bound ^ 2 / gap ≤ |normal| := by
    rw [abs_of_neg hnegative]
    linarith only [hnormal]
  have hsquare : tangential ^ 2 ≤ bound ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg tangential) hbound).mpr htangential
    simpa only [sq_abs] using h
  have hproduct : (4 * bound ^ 2 / gap) * gap = 4 * bound ^ 2 :=
    div_mul_cancel₀ _ (ne_of_gt hgap)
  have hscaled := mul_le_mul_of_nonneg_left habsolute hgap.le
  have hdenominator : 0 < 2 * |normal| :=
    mul_pos (by norm_num) (abs_pos.mpr (ne_of_lt hnegative))
  refine ⟨hnegative, (div_lt_iff₀ hdenominator).mpr ?_⟩
  nlinarith only [hsquare, hproduct, hscaled, hgap, sq_nonneg bound]

theorem exists_large_parameter_controlling_momentum
    (constant coefficient scale gap : ℝ) (hconstant : 0 ≤ constant)
    (hcoefficient : 0 < coefficient) (hscale : 0 < scale) (hgap : 0 < gap) :
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ parameter : ℝ, threshold ≤ parameter →
      ∀ normal tangential : ℝ,
        normal ≤ constant - coefficient * parameter / scale →
        |tangential| ≤ constant / scale →
        normal ≤ -(1 + 4 * (constant / scale) ^ 2 / gap) ∧
        normal < 0 ∧ tangential ^ 2 / (2 * |normal|) < gap / 4 := by
  let target := constant + 1 + 4 * (constant / scale) ^ 2 / gap
  let threshold := scale * target / coefficient
  have hquotient : 0 ≤ 4 * (constant / scale) ^ 2 / gap :=
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hgap.le
  have htarget : 0 < target := by
    dsimp only [target]
    linarith only [hconstant, hquotient]
  have hthreshold : 0 < threshold := div_pos (mul_pos hscale htarget) hcoefficient
  have hthresholdIdentity : coefficient * threshold / scale = target := by
    dsimp only [threshold]
    field_simp [ne_of_gt hscale, ne_of_gt hcoefficient] <;> ring
  refine ⟨threshold, hthreshold, ?_⟩
  intro parameter hparameter normal tangential hnormal htangential
  have hparameterBound : target ≤ coefficient * parameter / scale := by
    calc
      target = coefficient * threshold / scale := hthresholdIdentity.symm
      _ ≤ coefficient * parameter / scale :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hparameter hcoefficient.le) hscale.le
  have hnormalBound : normal ≤ -(1 + 4 * (constant / scale) ^ 2 / gap) := by
    dsimp only [target] at hparameterBound
    linarith only [hnormal, hparameterBound]
  have hratio := large_negative_normal_controls_tangential_ratio normal tangential
    (constant / scale) gap (div_nonneg hconstant hscale.le) hgap hnormalBound htangential
  exact ⟨hnormalBound, hratio⟩

theorem exists_large_parameter_for_strict_energy_margin
    (constant coefficient scale gap : ℝ) (hconstant : 0 ≤ constant)
    (hcoefficient : 0 < coefficient) (hscale : 0 < scale) (hgap : 0 < gap) :
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ parameter : ℝ, threshold ≤ parameter →
      ∀ energy normal tangential : ℝ,
        gap / 2 ≤ energy + normal →
        normal ≤ constant - coefficient * parameter / scale →
        |tangential| ≤ constant / scale →
        gap / 4 < energy - Real.sqrt (normal ^ 2 + tangential ^ 2) := by
  obtain ⟨threshold, hthreshold, hcontrol⟩ :=
    exists_large_parameter_controlling_momentum constant coefficient scale gap
      hconstant hcoefficient hscale hgap
  refine ⟨threshold, hthreshold, ?_⟩
  intro parameter hparameter energy normal tangential hnull hnormal htangential
  obtain ⟨_, hnegative, hratio⟩ :=
    hcontrol parameter hparameter normal tangential hnormal htangential
  exact first_interval_energy_margin energy normal (tangential ^ 2) gap
    (sq_nonneg tangential) hnull hnegative hratio

end

end JSPPenrose.CollarConstraint
