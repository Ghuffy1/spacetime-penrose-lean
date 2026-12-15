module

public import ProfileEstimates.FiniteProfileJet
public import FacePenrose.UniformSourceThreshold

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open CoupledWarp ClosedFloorEstimates

theorem height_eq_residual (inverseMetric : CovariantTensor) (scale : ℝ) (hscale : 0 < scale)
    (jet : Input) :
    heightResidual (profileLapse scale) (slopeNormSq inverseMetric jet)
      (height inverseMetric scale hscale jet) = jet.1 := by
  have hnonnegative : 0 ≤ slopeNormSq inverseMetric jet := le_max_left _ _
  have h := profileHeight_equation (V := ℝ) scale hscale
    (jet.1, Real.sqrt (slopeNormSq inverseMetric jet))
  simpa only [height, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hnonnegative]
    using h

theorem conformalWeight_eq_prescribed_exponential (inverseMetric : CovariantTensor)
    (scale : ℝ) (hscale : 0 < scale) (jet : Input) :
    conformalWeight inverseMetric scale hscale jet =
      profileLapse scale (height inverseMetric scale hscale jet) *
        Real.exp (4 * jet.1 - 2 * height inverseMetric scale hscale jet) := by
  let root := profileRootDenominator scale (height inverseMetric scale hscale jet)
    (slopeNormSq inverseMetric jet)
  have hroot : root = Real.exp (4 * (jet.1 - height inverseMetric scale hscale jet)) :=
    profileRootDenominator_eq_exp (le_max_left _ _) (height_eq_residual inverseMetric scale hscale jet)
  change Real.exp (2 * height inverseMetric scale hscale jet) *
    profileLapse scale (height inverseMetric scale hscale jet) * root = _
  rw [hroot, mul_comm (Real.exp (2 * height inverseMetric scale hscale jet)), mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The transition region of the high-value cutoff has bounded conformal
weight, using the given height floor and an upper bound for the prescribed value. -/
theorem conformalWeight_le_of_height_floor
    (inverseMetric : CovariantTensor) (scale : ℝ) (hscale : 0 < scale) (jet : Input)
    (floor valueBound : ℝ) (hfloor : floor ≤ height inverseMetric scale hscale jet)
    (hvalue : jet.1 ≤ valueBound) :
    conformalWeight inverseMetric scale hscale jet ≤
      Real.exp 1 * Real.exp (4 * valueBound - 2 * floor) := by
  rw [conformalWeight_eq_prescribed_exponential]
  exact mul_le_mul (profileLapse_le_exp_one hscale _)
    (Real.exp_le_exp.mpr (by linarith only [hfloor, hvalue])) (Real.exp_pos _).le (Real.exp_pos 1).le

/-- The actual scalar load of the finite-jet second map obeys the uniform
high-value cutoff inequality. The threshold is independent of the jet and homotopy parameter. -/
theorem exists_high_cutoff_for_scalarLoad
    (scale delta capillarity epsilon penaltySize penaltyBound : ℝ)
    (hscale : 0 < scale) (hdelta : 0 < delta) (hcapillarity : 0 < capillarity)
    (penalty : ℝ → ℝ) (hpenalty : ∀ argument, 0 ≤ penalty argument ∧ penalty argument ≤ 1)
    (hpenaltyZero : ∀ argument, 1 ≤ argument → penalty argument = 0) :
    ∃ threshold > (0 : ℝ), ∀ (inverseMetric tensor : CovariantTensor) (jet : Input)
      (homotopy sourceWeight penaltyZero penaltyOne : ℝ),
      homotopy ≤ 4 → threshold ≤ jet.1 →
      0 ≤ penaltySize * (penaltyZero + (1 - (denominator inverseMetric scale hscale jet)⁻¹) * penaltyOne) →
      penaltySize * (penaltyZero + (1 - (denominator inverseMetric scale hscale jet)⁻¹) * penaltyOne)
        ≤ penaltyBound →
      min 1 (4 - homotopy) * conformalWeight inverseMetric scale hscale jet *
        (delta * quadratic inverseMetric tensor scale hscale jet + sourceWeight +
          delta * capillarity *
            profileCapillarySlope scale (height inverseMetric scale hscale jet) (slopeNormSq inverseMetric jet) / 2) ≤
        scalarLoad inverseMetric tensor scale hscale homotopy delta capillarity epsilon penaltySize
          sourceWeight penaltyZero penaltyOne penalty jet := by
  obtain ⟨threshold, hthreshold, hcutoff⟩ := exists_uniform_profile_cutoff_threshold
    (-epsilon) scale penaltyBound delta capillarity hscale hdelta hcapillarity
  refine ⟨threshold, hthreshold, ?_⟩
  intro inverseMetric tensor jet homotopy sourceWeight penaltyZero penaltyOne hhomotopy hvalue hbudget hbound
  let time := height inverseMetric scale hscale jet
  let activation := penalty (scale * (time + epsilon))
  let charge := penaltySize *
    (penaltyZero + (1 - (denominator inverseMetric scale hscale jet)⁻¹) * penaltyOne)
  let square := slopeNormSq inverseMetric jet
  let quad := quadratic inverseMetric tensor scale hscale jet
  let cape := profileCapillarySlope scale time square
  have hactive : 0 < activation → time ≤ -epsilon + scale⁻¹ := by
    intro hpositive
    have hbelow : scale * (time + epsilon) < 1 := lt_of_not_ge fun habove => by
      have hzero : activation = 0 := hpenaltyZero _ habove
      exact (ne_of_gt hpositive) hzero
    have htime : time + epsilon < scale⁻¹ := by
      rw [← one_div]
      exact (lt_div_iff₀ hscale).mpr (by nlinarith only [hbelow])
    linarith only [htime]
  have hboundCore : delta * quad + sourceWeight + delta * capillarity * cape / 2 ≤
      delta * (quad + capillarity * cape) + sourceWeight - activation * charge :=
    hcutoff time jet.1 square quad sourceWeight activation charge (le_max_left _ _)
      (height_eq_residual inverseMetric scale hscale jet) hvalue
      (hpenalty _).1 (hpenalty _).2 hactive hbudget hbound
  have hweight : 0 ≤ conformalWeight inverseMetric scale hscale jet := by
    rw [conformalWeight_eq_prescribed_exponential]
    exact mul_nonneg (profileLapse_pos _ _).le (Real.exp_pos _).le
  have hfactor : 0 ≤ min 1 (4 - homotopy) * conformalWeight inverseMetric scale hscale jet :=
    mul_nonneg (le_min (by norm_num) (sub_nonneg.mpr hhomotopy)) hweight
  refine (mul_le_mul_of_nonneg_left hboundCore hfactor).trans_eq ?_
  unfold scalarLoad activation charge quad cape profileCapillarySlope profileRootDenominator
  change _ * (delta * (_ + capillarity * (profileLapse scale time * square /
    Real.sqrt (denominator inverseMetric scale hscale jet))) + _ - _) = _
  ring

end JSPPenrose.FixedProfileJet
