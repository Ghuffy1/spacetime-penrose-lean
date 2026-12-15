module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Distribution control from an actual near/far decomposition of a nonnegative potential. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

theorem measure_high_potential_le_near_energy
    {X : Type*} [MeasurableSpace X] (measure : Measure X)
    (potential nearPart farPart : X → ℝ≥0∞) (threshold : ℝ) (hthreshold : 0 < threshold)
    (hnear : Measurable nearPart)
    (hdecomposition : ∀ᵐ point ∂measure, potential point = nearPart point + farPart point)
    (hfar : ∀ᵐ point ∂measure, farPart point ≤ ENNReal.ofReal (threshold / 2)) :
    measure {point | ENNReal.ofReal threshold ≤ potential point} ≤
      (∫⁻ point, nearPart point ^ (2 : ℕ) ∂measure) /
        ENNReal.ofReal ((threshold / 2) ^ (2 : ℕ)) := by
  let half := ENNReal.ofReal (threshold / 2)
  have hhalf : half ≠ ∞ := ENNReal.ofReal_ne_top
  have hhalfPositive : half ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith : 0 < threshold / 2)).ne'
  have hdouble : half + half = ENNReal.ofReal threshold := by
    dsimp only [half]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    ring
  have hsubset : {point | ENNReal.ofReal threshold ≤ potential point} ≤ᵐ[measure]
      {point | half ^ (2 : ℕ) ≤ nearPart point ^ (2 : ℕ)} := by
    filter_upwards [hdecomposition, hfar] with point hsum hfarAt hhigh
    have hnearAt : half ≤ nearPart point := by
      by_contra hnot
      have hstrict : nearPart point + half < half + half := by
        rw [add_comm (nearPart point) half]
        exact ENNReal.add_lt_add_left hhalf (lt_of_not_ge hnot)
      have hupper : potential point < ENNReal.ofReal threshold := by
        rw [hsum]
        exact (add_le_add le_rfl hfarAt).trans_lt (by simpa only [hdouble] using hstrict)
      exact (not_lt_of_ge hhigh) hupper
    exact pow_le_pow_left₀ zero_le hnearAt 2
  have hmeasure := measure_mono_ae hsubset
  have hmarkov := meas_ge_le_lintegral_div (μ := measure) (hnear.pow_const 2).aemeasurable
    (pow_ne_zero 2 hhalfPositive) (ENNReal.pow_ne_top hhalf)
  apply hmeasure.trans
  simpa only [half, ENNReal.ofReal_pow (by linarith : 0 ≤ threshold / 2)] using hmarkov

end

end JSPPenrose
