module

public import ProfileEstimates.CriticalBochner
public import ProfileEstimates.FiniteJetScalarCutoff

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open CoupledWarp ClosedFloorEstimates

/-- Strict comparison of the canonical second-equation load with the
critical Bochner tensor and capillary derivative on a prepared product face. -/
theorem scalarLoad_lt_product_face_critical_terms
    (scale : ℝ) (hscale : 0 < scale) (jet : Input)
    (haxis : ∀ index ≠ (0 : SpatialIndex), jet.2.2.1 index = 0)
    (hsym : ∀ row column, jet.2.2.2 row column = jet.2.2.2 column row)
    (htangent : ∀ i j : SpatialIndex, i ≠ 0 → j ≠ 0 → jet.2.2.2 i j = 0)
    (htrace : traceValue 1 0 scale hscale jet = 0)
    (hcritical : heightCovector 1 scale hscale jet = 0)
    (homotopy delta capillarity epsilon penaltySize sourceWeight penaltyZero penaltyOne : ℝ)
    (penalty : ℝ → ℝ) (hpenalty : penalty 0 = 1)
    (hfloor : height 1 scale hscale jet = -epsilon)
    (hhomo : homotopy < 4) (hdelta : delta ≤ 1) (hcapillarity : 0 ≤ capillarity)
    (hcharge : sourceWeight <
      penaltySize * (penaltyZero + (1 - (denominator 1 scale hscale jet)⁻¹) * penaltyOne)) :
    scalarLoad 1 0 scale hscale homotopy delta capillarity epsilon penaltySize
      sourceWeight penaltyZero penaltyOne penalty jet <
      conformalWeight 1 scale hscale jet *
        (criticalBochnerTensor (sumTensor 1 0 scale hscale jet)
          (slopeVector 1 scale hscale jet) (traceValue 1 0 scale hscale jet) +
          capillarity * profileCapillarySlope scale (height 1 scale hscale jet) (slopeNormSq 1 jet)) := by
  let energy := quadratic 1 0 scale hscale jet
  let d := (denominator 1 scale hscale jet)⁻¹
  let η := min 1 (4 - homotopy)
  let u := conformalWeight 1 scale hscale jet
  let charge := penaltySize * (penaltyZero + (1 - d) * penaltyOne)
  let cap := capillarity *
    profileCapillarySlope scale (height 1 scale hscale jet) (slopeNormSq 1 jet)
  obtain ⟨henergy, hbochner⟩ := product_face_critical_quadratics scale hscale jet
    haxis hsym htangent htrace hcritical
  have hE : 0 ≤ energy := by
    change 0 ≤ quadratic 1 0 scale hscale jet
    rw [henergy]
    positivity
  have hu : 0 < u := by
    unfold u
    rw [conformalWeight_eq_prescribed_exponential]
    exact mul_pos (profileLapse_pos _ _) (Real.exp_pos _)
  have hη : 0 < η := lt_min (by norm_num) (sub_pos.mpr hhomo)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hd : 0 ≤ d := (inv_pos.mpr (denominator_pos 1 scale hscale jet)).le
  have hcap : 0 ≤ cap := mul_nonneg hcapillarity
    (div_nonneg (mul_nonneg (profileLapse_pos _ _).le (le_max_left _ _)) (Real.sqrt_nonneg _))
  have hcoef : η * delta ≤ 1 := (mul_le_mul_of_nonneg_left hdelta hη.le).trans_eq
    (mul_one η) |>.trans hη1
  have hbase : η * delta * (energy + cap) ≤ energy + cap := by
    calc
      _ ≤ 1 * (energy + cap) := mul_le_mul_of_nonneg_right hcoef (add_nonneg hE hcap)
      _ = _ := one_mul _
  have hchargeGap : η * (sourceWeight - charge) < 0 := mul_neg_of_pos_of_neg hη (sub_neg.mpr hcharge)
  have hbound : η * (delta * (energy + cap) + sourceWeight - charge) <
      (1 + d) * energy + cap := by
    nlinarith only [hbase, hchargeGap, mul_nonneg hd hE]
  have hactivation : penalty (scale * (height 1 scale hscale jet + epsilon)) = 1 := by
    simpa only [hfloor, neg_add_cancel, mul_zero] using hpenalty
  have hload : scalarLoad 1 0 scale hscale homotopy delta capillarity epsilon penaltySize
      sourceWeight penaltyZero penaltyOne penalty jet =
        u * (η * (delta * (energy + cap) + sourceWeight - charge)) := by
    unfold scalarLoad
    rw [hactivation, one_mul]
    unfold u η energy cap charge d profileCapillarySlope profileRootDenominator
    change _ * (_ + _ + _ / Real.sqrt (denominator 1 scale hscale jet) - _) =
      _ * (_ * (_ * (_ + _ * (_ / Real.sqrt (denominator 1 scale hscale jet))) + _ - _))
    ring
  rw [hload, hbochner]
  exact mul_lt_mul_of_pos_left hbound hu

end JSPPenrose.FixedProfileJet
