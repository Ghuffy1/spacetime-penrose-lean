module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
Pointwise quadratic estimates from the reflected deformation argument.
The geometric curvature identity and the global PDE construction are separate
proof obligations. Here `transverseSq` and `mixedSq` denote squared tensor norms.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

def axialWeight (p d : ℝ) : ℝ :=
  4 * d / (4 + p * (1 - d))

theorem axialDenominator_pos {p d : ℝ} (hp : 0 ≤ p) (hd : d ≤ 1) :
    0 < 4 + p * (1 - d) := by
  have : 0 ≤ p * (1 - d) := mul_nonneg hp (sub_nonneg.mpr hd)
  linarith

theorem axialWeight_pos {p d : ℝ} (hp : 0 ≤ p) (hd : 0 < d) (hd₁ : d ≤ 1) :
    0 < axialWeight p d := by
  exact div_pos (mul_pos (by norm_num) hd) (axialDenominator_pos hp hd₁)

theorem axialWeight_le_one {p d : ℝ} (hp : 0 ≤ p) (hd : d ≤ 1) :
    axialWeight p d ≤ 1 := by
  unfold axialWeight
  apply (div_le_one (axialDenominator_pos hp hd)).2
  have : 0 ≤ p * (1 - d) := mul_nonneg hp (sub_nonneg.mpr hd)
  linarith

theorem axialWeight_le_self {p d : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d) (hd₁ : d ≤ 1) :
    axialWeight p d ≤ d := by
  unfold axialWeight
  apply (div_le_iff₀ (axialDenominator_pos hp hd₁)).2
  have : 0 ≤ d * (p * (1 - d)) :=
    mul_nonneg hd (mul_nonneg hp (sub_nonneg.mpr hd₁))
  nlinarith

def floorQuadratic (χ transverseSq mixedSq q F : ℝ) : ℝ :=
  transverseSq / 2 + mixedSq + χ * (1 - χ / 4) * q ^ 2
    - χ / 2 * F * q + 3 / 4 * F ^ 2

theorem floorQuadratic_square (χ transverseSq mixedSq q F : ℝ) :
    floorQuadratic χ transverseSq mixedSq q F =
      transverseSq / 2 + mixedSq + χ * (1 - χ / 3) * q ^ 2
        + 3 / 4 * (F - χ / 3 * q) ^ 2 := by
  unfold floorQuadratic
  ring

theorem floorQuadratic_coercivity_identity (χ transverseSq mixedSq q F : ℝ) :
    floorQuadratic χ transverseSq mixedSq q F -
        (transverseSq / 2 + mixedSq + χ / 2 * q ^ 2 + F ^ 2 / 2) =
      χ / 4 * (F - q) ^ 2 + χ * (1 - χ) / 4 * q ^ 2
        + (1 - χ) / 4 * F ^ 2 := by
  unfold floorQuadratic
  ring

theorem floorQuadratic_coercive {χ : ℝ} (hχ : 0 ≤ χ) (hχ₁ : χ ≤ 1)
    (transverseSq mixedSq q F : ℝ) :
    transverseSq / 2 + mixedSq + χ / 2 * q ^ 2 + F ^ 2 / 2 ≤
      floorQuadratic χ transverseSq mixedSq q F := by
  have hsub : 0 ≤ 1 - χ := sub_nonneg.mpr hχ₁
  have h₁ : 0 ≤ χ / 4 * (F - q) ^ 2 := by positivity
  have h₂ : 0 ≤ χ * (1 - χ) / 4 * q ^ 2 := by positivity
  have h₃ : 0 ≤ (1 - χ) / 4 * F ^ 2 := by positivity
  linarith [floorQuadratic_coercivity_identity χ transverseSq mixedSq q F]

theorem floorQuadratic_nonneg {χ transverseSq mixedSq q F : ℝ}
    (hχ : 0 ≤ χ) (hχ₁ : χ ≤ 1) (ht : 0 ≤ transverseSq) (hm : 0 ≤ mixedSq) :
    0 ≤ floorQuadratic χ transverseSq mixedSq q F := by
  have hlower : 0 ≤ transverseSq / 2 + mixedSq + χ / 2 * q ^ 2 + F ^ 2 / 2 := by
    positivity
  exact hlower.trans (floorQuadratic_coercive hχ hχ₁ transverseSq mixedSq q F)

theorem axial_floorQuadratic_nonneg {p d transverseSq mixedSq q F : ℝ}
    (hp : 0 ≤ p) (hd : 0 < d) (hd₁ : d ≤ 1)
    (ht : 0 ≤ transverseSq) (hm : 0 ≤ mixedSq) :
    0 ≤ floorQuadratic (axialWeight p d) transverseSq mixedSq q F := by
  exact floorQuadratic_nonneg (axialWeight_pos hp hd hd₁).le
    (axialWeight_le_one hp hd₁) ht hm

end

end JSPPenrose
