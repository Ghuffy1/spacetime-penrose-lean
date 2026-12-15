module

public import JSPPenrose.MorreyTailScale
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Scalar identities for the near/far distribution exponent. -/

@[expose] public section

namespace JSPPenrose

theorem near_kernel_coefficient_product
    (cutoff bound beta epsilon : ℝ) (hcutoff : 0 < cutoff) :
    (((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) * cutoff ^ epsilon) /
      (1 - (1 / 2 : ℝ) ^ epsilon)) *
      (((2 : ℝ) ^ (1 + epsilon) * bound * cutoff ^ (beta - epsilon)) /
        (1 - (1 / 2 : ℝ) ^ (beta - epsilon))) =
      (16 * (Real.pi * 4 / 3) * bound /
        ((1 - (1 / 2 : ℝ) ^ epsilon) * (1 - (1 / 2 : ℝ) ^ (beta - epsilon)))) * cutoff ^ beta := by
  have htwo : (2 : ℝ) ^ (3 - epsilon) * (2 : ℝ) ^ (1 + epsilon) = 16 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (3 - epsilon) + (1 + epsilon) = (4 : ℝ) by ring, Real.rpow_ofNat (2 : ℝ) 4]
    norm_num
  have hcutoffPower : cutoff ^ epsilon * cutoff ^ (beta - epsilon) = cutoff ^ beta := by
    rw [← Real.rpow_add hcutoff]
    congr 1
    ring
  have hproduct : ((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) * cutoff ^ epsilon) *
      ((2 : ℝ) ^ (1 + epsilon) * bound * cutoff ^ (beta - epsilon)) =
      16 * (Real.pi * 4 / 3) * bound * cutoff ^ beta := by
    calc
      _ = ((2 : ℝ) ^ (3 - epsilon) * (2 : ℝ) ^ (1 + epsilon)) *
          (Real.pi * 4 / 3) * bound * (cutoff ^ epsilon * cutoff ^ (beta - epsilon)) := by ring
      _ = _ := by rw [htwo, hcutoffPower]
  rw [div_mul_div_comm, hproduct]
  ring

theorem balanced_distribution_coefficient
    (coefficient nearConstant threshold power exponent : ℝ)
    (hcoefficient : 0 < coefficient) (hthreshold : 0 < threshold) :
    (nearConstant * (((coefficient / threshold ^ (2 : ℕ)) ^ power⁻¹) ^ exponent)) /
        (threshold / 2) ^ (2 : ℕ) =
      (4 * nearConstant * coefficient ^ (exponent / power)) *
        threshold ^ (-(2 + 2 * exponent / power)) := by
  rw [balanced_cutoff_power coefficient threshold power exponent hcoefficient hthreshold]
  have hpower : threshold ^ (-(2 + 2 * exponent / power)) =
      (threshold ^ (2 : ℕ))⁻¹ * threshold ^ (-2 * exponent / power) := by
    have hnegativeTwo : threshold ^ (-2 : ℝ) = (threshold ^ (2 : ℕ))⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hthreshold.le, Real.rpow_two]
    rw [show -(2 + 2 * exponent / power) = (-2 : ℝ) + (-2 * exponent / power) by ring,
      Real.rpow_add hthreshold, hnegativeTwo]
  rw [hpower]
  field_simp [hthreshold.ne']
  <;> ring

end JSPPenrose
