module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Scalar estimates for the original profile quadratic expression. -/

@[expose] public section

namespace JSPPenrose

theorem abs_le_mul_of_abs_le
    {first second firstBound secondBound : ℝ}
    (hfirst : |first| ≤ firstBound) (hsecond : |second| ≤ secondBound) :
    |first * second| ≤ firstBound * secondBound := by
  rw [abs_mul]
  exact mul_le_mul hfirst hsecond (abs_nonneg _) ((abs_nonneg _).trans hfirst)

theorem abs_sq_le_of_abs_le {value bound : ℝ} (hvalue : |value| ≤ bound) :
    |value ^ 2| ≤ bound ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  have h := (sq_le_sq₀ (abs_nonneg value) ((abs_nonneg value).trans hvalue)).mpr hvalue
  simpa only [sq_abs] using h

theorem profile_quadratic_growth_algebra
    (size differenceBound slopeBound heightBound traceBound sumBound profileBound quotientBound : ℝ)
    (hsize : 0 ≤ size) (hdifferenceBound : 0 ≤ differenceBound)
    (hslopeBound : 0 ≤ slopeBound) (hheightBound : 0 ≤ heightBound)
    (htraceBound : 0 ≤ traceBound) (hsumBound : 0 ≤ sumBound)
    (hprofileBound : 0 ≤ profileBound) (hquotientBound : 0 ≤ quotientBound)
    (differenceNorm differenceTrace mixedPair slopeHeight heightNorm trace sumPair profile quotient : ℝ)
    (hDifferenceNorm : |differenceNorm| ≤ 9 * differenceBound ^ 2 * size ^ 2)
    (hDifferenceTrace : |differenceTrace| ≤ 3 * differenceBound * size)
    (hMixedPair : |mixedPair| ≤ differenceBound * slopeBound * heightBound * size ^ 2)
    (hSlopeHeight : |slopeHeight| ≤ slopeBound * heightBound * size)
    (hHeightNorm : |heightNorm| ≤ heightBound ^ 2 * size ^ 2)
    (hTrace : |trace| ≤ traceBound * size)
    (hSumPair : |sumPair| ≤ sumBound * slopeBound ^ 2 * size)
    (hProfile : |profile| ≤ profileBound) (hQuotient : |quotient| ≤ quotientBound) :
    |(differenceNorm - differenceTrace ^ 2) / 2 +
        2 * (mixedPair - differenceTrace * slopeHeight) +
        4 * (profile + 1) * (heightNorm - slopeHeight ^ 2) +
        trace * (trace + quotient * sumPair + 2 * (profile + 1) * slopeHeight)| ≤
      (9 * differenceBound ^ 2 + 8 * differenceBound * slopeBound * heightBound +
        4 * (profileBound + 1) * (1 + slopeBound ^ 2) * heightBound ^ 2 +
        traceBound * (traceBound + quotientBound * sumBound * slopeBound ^ 2 +
          2 * (profileBound + 1) * slopeBound * heightBound)) * size ^ 2 := by
  have hfirst : |(differenceNorm - differenceTrace ^ 2) / 2| ≤
      9 * differenceBound ^ 2 * size ^ 2 := by
    rw [abs_div]
    norm_num only [Nat.abs_ofNat]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have htraceSquare := abs_sq_le_of_abs_le hDifferenceTrace
    have h := (abs_sub differenceNorm (differenceTrace ^ 2)).trans
      (add_le_add hDifferenceNorm htraceSquare)
    nlinarith only [h]
  have hsecond : |2 * (mixedPair - differenceTrace * slopeHeight)| ≤
      8 * differenceBound * slopeBound * heightBound * size ^ 2 := by
    have hproduct := abs_le_mul_of_abs_le hDifferenceTrace hSlopeHeight
    have hdifference := (abs_sub mixedPair (differenceTrace * slopeHeight)).trans
      (add_le_add hMixedPair hproduct)
    rw [abs_mul]
    norm_num only [Nat.abs_ofNat]
    have h := mul_le_mul_of_nonneg_left hdifference (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith only [h]
  have hprofileOne : |profile + 1| ≤ profileBound + 1 := by
    exact (abs_add_le profile 1).trans (by simpa only [abs_one] using add_le_add_left hProfile 1)
  have hheightDifference : |heightNorm - slopeHeight ^ 2| ≤
      (1 + slopeBound ^ 2) * heightBound ^ 2 * size ^ 2 := by
    have h := (abs_sub heightNorm (slopeHeight ^ 2)).trans
      (add_le_add hHeightNorm (abs_sq_le_of_abs_le hSlopeHeight))
    nlinarith only [h]
  have hthird : |4 * (profile + 1) * (heightNorm - slopeHeight ^ 2)| ≤
      4 * (profileBound + 1) * (1 + slopeBound ^ 2) * heightBound ^ 2 * size ^ 2 := by
    have hscalar : |4 * (profile + 1)| ≤ 4 * (profileBound + 1) := by
      rw [abs_mul]
      norm_num only [Nat.abs_ofNat]
      exact mul_le_mul_of_nonneg_left hprofileOne (by norm_num)
    convert abs_le_mul_of_abs_le hscalar hheightDifference using 1 <;> ring
  have hsumProduct : |quotient * sumPair| ≤ quotientBound * sumBound * slopeBound ^ 2 * size := by
    convert abs_le_mul_of_abs_le hQuotient hSumPair using 1 <;> ring
  have hheightProduct : |2 * (profile + 1) * slopeHeight| ≤
      2 * (profileBound + 1) * slopeBound * heightBound * size := by
    have hscalar : |2 * (profile + 1)| ≤ 2 * (profileBound + 1) := by
      rw [abs_mul]
      norm_num only [Nat.abs_ofNat]
      exact mul_le_mul_of_nonneg_left hprofileOne (by norm_num)
    convert abs_le_mul_of_abs_le hscalar hSlopeHeight using 1 <;> ring
  have hsum : |trace + quotient * sumPair + 2 * (profile + 1) * slopeHeight| ≤
      (traceBound + quotientBound * sumBound * slopeBound ^ 2 +
        2 * (profileBound + 1) * slopeBound * heightBound) * size := by
    have h := (abs_add_le (trace + quotient * sumPair) (2 * (profile + 1) * slopeHeight)).trans
      (add_le_add ((abs_add_le trace (quotient * sumPair)).trans (add_le_add hTrace hsumProduct)) hheightProduct)
    nlinarith only [h]
  have hfourth : |trace * (trace + quotient * sumPair + 2 * (profile + 1) * slopeHeight)| ≤
      traceBound * (traceBound + quotientBound * sumBound * slopeBound ^ 2 +
        2 * (profileBound + 1) * slopeBound * heightBound) * size ^ 2 := by
    convert abs_le_mul_of_abs_le hTrace hsum using 1 <;> ring
  have htotal := (abs_add_le
    ((differenceNorm - differenceTrace ^ 2) / 2 + 2 * (mixedPair - differenceTrace * slopeHeight) +
      4 * (profile + 1) * (heightNorm - slopeHeight ^ 2))
    (trace * (trace + quotient * sumPair + 2 * (profile + 1) * slopeHeight))).trans
      (add_le_add ((abs_add_le
        ((differenceNorm - differenceTrace ^ 2) / 2 + 2 * (mixedPair - differenceTrace * slopeHeight))
        (4 * (profile + 1) * (heightNorm - slopeHeight ^ 2))).trans
          (add_le_add ((abs_add_le ((differenceNorm - differenceTrace ^ 2) / 2)
            (2 * (mixedPair - differenceTrace * slopeHeight))).trans (add_le_add hfirst hsecond)) hthird)) hfourth)
  nlinarith only [htotal]

end JSPPenrose
