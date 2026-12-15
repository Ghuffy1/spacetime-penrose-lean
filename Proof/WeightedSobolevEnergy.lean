import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum

namespace JSPPenrose.ClosedFloorEstimates

open Filter MeasureTheory
open scoped ENNReal

theorem weighted_derivative_energy {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (weight gradientNorm : α → ℝ) (hweight : ∀ x, 0 < weight x)
    (hfirst : MemLp (fun x => (|gradientNorm x| ^ 2 / weight x) ^ (2 / 3 : ℝ))
      (ENNReal.ofReal (3 / 2)) μ)
    (hsecond : MemLp (fun x => weight x ^ (2 / 3 : ℝ)) (ENNReal.ofReal 3) μ) :
    (∫ x, |gradientNorm x| ^ (4 / 3 : ℝ) ∂μ) ^ (3 / 2 : ℝ) ≤
      (∫ x, |gradientNorm x| ^ 2 / weight x ∂μ) *
        (∫ x, weight x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  let density := fun x => |gradientNorm x| ^ 2 / weight x
  have hdensity (x : α) : 0 ≤ density x := div_nonneg (sq_nonneg _) (hweight x).le
  have hpair : (3 / 2 : ℝ).HolderConjugate 3 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have bound := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpair
    (Eventually.of_forall fun x => Real.rpow_nonneg (hdensity x) (2 / 3))
    (Eventually.of_forall fun x => Real.rpow_nonneg (hweight x).le (2 / 3)) hfirst hsecond
  have hleft (x : α) : density x ^ (2 / 3 : ℝ) * weight x ^ (2 / 3 : ℝ) =
      |gradientNorm x| ^ (4 / 3 : ℝ) := by
    rw [← Real.mul_rpow (hdensity x) (hweight x).le]
    dsimp [density]
    rw [div_mul_cancel₀ _ (hweight x).ne', ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have hright1 (x : α) : (density x ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = density x := by
    rw [← Real.rpow_mul (hdensity x)]
    norm_num [Real.rpow_one]
  have hright2 (x : α) : (weight x ^ (2 / 3 : ℝ)) ^ (3 : ℝ) = weight x ^ 2 := by
    rw [← Real.rpow_mul (hweight x).le]
    norm_num [Real.rpow_two]
  change (∫ x, density x ^ (2 / 3 : ℝ) * weight x ^ (2 / 3 : ℝ) ∂μ) ≤
    (∫ x, (density x ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) ∂μ) ^ (1 / (3 / 2) : ℝ) *
      (∫ x, (weight x ^ (2 / 3 : ℝ)) ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) at bound
  simp only [hleft, hright1, hright2] at bound
  have hleftNonneg : 0 ≤ ∫ x, |gradientNorm x| ^ (4 / 3 : ℝ) ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hdensityIntegral := integral_nonneg (μ := μ) hdensity
  have hweightIntegral : 0 ≤ ∫ x, weight x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have raised := Real.rpow_le_rpow hleftNonneg bound (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [Real.mul_rpow (Real.rpow_nonneg hdensityIntegral _) (Real.rpow_nonneg hweightIntegral _),
    ← Real.rpow_mul hdensityIntegral, ← Real.rpow_mul hweightIntegral] at raised
  norm_num [Real.rpow_one] at raised
  exact raised

theorem weighted_eleven_fifths_energy {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (weight value : α → ℝ) (hweight : ∀ x, 0 ≤ weight x)
    (hfirst : MemLp (fun x => weight x * |value x|) (ENNReal.ofReal 2) μ)
    (hsecond : MemLp (fun x => |value x| ^ (6 / 5 : ℝ)) (ENNReal.ofReal 2) μ)
    (energy : ℝ) (henergy : 0 ≤ energy)
    (hmass : (∫ x, (weight x * |value x|) ^ 2 ∂μ) ≤ energy)
    (hbase : (∫ x, |value x| ^ (12 / 5 : ℝ) ∂μ) ^ (5 / 6 : ℝ) ≤ energy) :
    (∫ x, weight x * |value x| ^ (11 / 5 : ℝ) ∂μ) ^ (10 / 11 : ℝ) ≤ energy := by
  let mass := ∫ x, (weight x * |value x|) ^ 2 ∂μ
  let base := ∫ x, |value x| ^ (12 / 5 : ℝ) ∂μ
  have hmassNonneg : 0 ≤ mass := integral_nonneg fun x => sq_nonneg _
  have hbaseNonneg : 0 ≤ base := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hpair : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hpoint (x : α) : |value x| * |value x| ^ (6 / 5 : ℝ) =
      |value x| ^ (11 / 5 : ℝ) := by
    calc
      _ = |value x| ^ (1 : ℝ) * |value x| ^ (6 / 5 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
          (by norm_num : (0 : ℝ) ≤ 6 / 5)]
        norm_num
  have hpow (x : α) : (|value x| ^ (6 / 5 : ℝ)) ^ (2 : ℝ) =
      |value x| ^ (12 / 5 : ℝ) := by
    rw [← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have bound := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpair
    (Eventually.of_forall fun x => mul_nonneg (hweight x) (abs_nonneg _))
    (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg (value x)) (6 / 5)) hfirst hsecond
  simp only [mul_assoc, hpoint, hpow, Real.rpow_two] at bound
  have hleftNonneg : 0 ≤ ∫ x, weight x * |value x| ^ (11 / 5 : ℝ) ∂μ :=
    integral_nonneg fun x => mul_nonneg (hweight x) (Real.rpow_nonneg (abs_nonneg _) _)
  calc
    _ ≤ (mass ^ (1 / 2 : ℝ) * base ^ (1 / 2 : ℝ)) ^ (10 / 11 : ℝ) := by
      apply Real.rpow_le_rpow hleftNonneg ?_ (by norm_num)
      exact bound
    _ = mass ^ (5 / 11 : ℝ) * (base ^ (5 / 6 : ℝ)) ^ (6 / 11 : ℝ) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hmassNonneg _) (Real.rpow_nonneg hbaseNonneg _),
        ← Real.rpow_mul hmassNonneg, ← Real.rpow_mul hbaseNonneg, ← Real.rpow_mul hbaseNonneg]
      norm_num
    _ ≤ energy ^ (5 / 11 : ℝ) * energy ^ (6 / 11 : ℝ) := by
      exact mul_le_mul (Real.rpow_le_rpow hmassNonneg hmass (by norm_num))
        (Real.rpow_le_rpow (Real.rpow_nonneg hbaseNonneg _) hbase (by norm_num))
        (Real.rpow_nonneg (Real.rpow_nonneg hbaseNonneg _) _) (Real.rpow_nonneg henergy _)
    _ = energy := by
      rw [← Real.rpow_add_of_nonneg henergy (by norm_num : (0 : ℝ) ≤ 5 / 11)
        (by norm_num : (0 : ℝ) ≤ 6 / 11)]
      norm_num [Real.rpow_one]

end JSPPenrose.ClosedFloorEstimates

#print axioms JSPPenrose.ClosedFloorEstimates.weighted_derivative_energy
#print axioms JSPPenrose.ClosedFloorEstimates.weighted_eleven_fifths_energy
