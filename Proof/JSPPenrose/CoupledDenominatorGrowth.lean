module

public import JSPPenrose.CoupledProfileHeight
public import JSPPenrose.CoupledScalarFlux

/-!
The actual implicit profile has at most linear graph-denominator growth
in the slope norm when its prescribed value is bounded above.
-/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem profileHeight_exponential_equation (scale : ℝ) (hscale : 0 < scale)
    (point : ℝ × V) :
    Real.exp (8 * point.1) =
      Real.exp (8 * profileHeight scale hscale point) *
        heightDenominator (profileLapse scale) (profileHeight scale hscale point) point.2 := by
  have hequation := profileHeight_equation scale hscale point
  change profileHeight scale hscale point +
    Real.log (heightDenominator (profileLapse scale) (profileHeight scale hscale point) point.2) / 8 =
      point.1 at hequation
  have hscaled : 8 * point.1 = 8 * profileHeight scale hscale point +
      Real.log (heightDenominator (profileLapse scale) (profileHeight scale hscale point) point.2) := by
    linarith
  rw [hscaled, Real.exp_add, Real.exp_log (heightDenominator_pos _ _ _)]

theorem profileHeight_denominator_le {scale bound : ℝ} (hscale : 4 ≤ scale)
    (hbound : 0 ≤ bound) (point : ℝ × V) (hvalue : point.1 ≤ bound) :
    heightDenominator (profileLapse scale)
        (profileHeight scale (by linarith) point) point.2 ≤
      (1 + Real.exp (8 * bound)) * (1 + ‖point.2‖) := by
  have hscalePositive : 0 < scale := by linarith
  let height := profileHeight scale hscalePositive point
  let denominator := heightDenominator (profileLapse scale) height point.2
  let slope := ‖point.2‖
  let factor := Real.exp (4 * bound)
  have hdenominator : 1 ≤ denominator := one_le_heightDenominator _ _ _
  have hslope : 0 ≤ slope := norm_nonneg _
  have hfactor : 0 < factor := Real.exp_pos _
  have hfactorOne : 1 ≤ factor := by
    dsimp only [factor]
    exact Real.one_le_exp_iff.mpr (by positivity)
  have hfactorSquare : factor ^ 2 = Real.exp (8 * bound) := by
    dsimp only [factor]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hfactorLe : factor ≤ factor ^ 2 := by nlinarith
  have hexponential : Real.exp (8 * point.1) = Real.exp (8 * height) * denominator :=
    profileHeight_exponential_equation scale hscalePositive point
  have hexponentialBound : Real.exp (8 * point.1) ≤ factor ^ 2 := by
    rw [hfactorSquare]
    exact Real.exp_le_exp.mpr (by linarith)
  have hlinear : denominator ≤ (1 + factor ^ 2) * (1 + slope) := by
    by_cases hheight : height ≤ 0
    · have hlapse : profileLapse scale height = Real.exp (scale * height) :=
        profileLapse_of_nonpos hscalePositive.le hheight
      have hlapseSquare : profileLapse scale height ^ 2 ≤ Real.exp (8 * height) := by
        rw [hlapse, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        norm_num only [Nat.cast_ofNat]
        linarith only [mul_le_mul_of_nonpos_right hscale hheight]
      have hproduct : (denominator - 1) * denominator ≤ factor ^ 2 * slope ^ 2 := by
        have hscaled := mul_le_mul_of_nonneg_left hlapseSquare
          (mul_nonneg (sq_nonneg slope) (le_trans zero_le_one hdenominator))
        have hidentity : denominator - 1 = profileLapse scale height ^ 2 * slope ^ 2 := by
          dsimp only [denominator, heightDenominator, slope]
          ring
        rw [hidentity]
        calc
          _ ≤ Real.exp (8 * height) * denominator * slope ^ 2 := by
            nlinarith only [hscaled]
          _ = Real.exp (8 * point.1) * slope ^ 2 := by rw [hexponential]
          _ ≤ factor ^ 2 * slope ^ 2 :=
            mul_le_mul_of_nonneg_right hexponentialBound (sq_nonneg slope)
      have hfirst : denominator ≤ 1 + factor * slope := by
        by_contra hnot
        have hlarge : 1 + factor * slope < denominator := lt_of_not_ge hnot
        have hpositive : 0 < denominator - (1 + factor * slope) := sub_pos.mpr hlarge
        have hother : 0 < denominator - 1 + factor * slope := by nlinarith
        have hstrict := mul_pos hpositive hother
        nlinarith [mul_nonneg hfactor.le hslope]
      apply hfirst.trans
      nlinarith [mul_nonneg (sub_nonneg.mpr hfactorLe) hslope, sq_nonneg factor]
    · have hheightPositive : 0 ≤ height := (lt_of_not_ge hheight).le
      have hExpHeight : 1 ≤ Real.exp (8 * height) :=
        Real.one_le_exp_iff.mpr (by positivity)
      have hsmall : denominator ≤ factor ^ 2 := by
        calc
          denominator ≤ Real.exp (8 * height) * denominator :=
            le_mul_of_one_le_left (le_trans zero_le_one hdenominator) hExpHeight
          _ = Real.exp (8 * point.1) := hexponential.symm
          _ ≤ factor ^ 2 := hexponentialBound
      apply hsmall.trans
      nlinarith [mul_nonneg (sq_nonneg factor) hslope]
  simpa only [height, denominator, slope, hfactorSquare] using hlinear

theorem profileHeight_axial_lower_bound {scale bound : ℝ} (hscale : 4 ≤ scale)
    (hbound : 0 ≤ bound) (point : ℝ × V) (hvalue : point.1 ≤ bound) :
    (4 / ((4 + scale) * (1 + Real.exp (8 * bound)))) / (1 + ‖point.2‖) ≤
      axialCoefficient (profileLapse scale) (profileHeight scale (by linarith) point) point.2 := by
  have hscalePositive : 0 < scale := by linarith
  let height := profileHeight scale hscalePositive point
  let denominator := heightDenominator (profileLapse scale) height point.2
  let response := heightResponse (profileLapse scale) height point.2
  let boundDenominator := (4 + scale) * (1 + Real.exp (8 * bound)) * (1 + ‖point.2‖)
  have hdenominator : 0 < denominator := heightDenominator_pos _ _ _
  have hresponse : 0 < response :=
    heightResponse_pos _ (profileLapse_pos scale) (profileLapse_monotone hscalePositive.le) _ _
  have hresponseBound : response ≤ 4 + scale := by
    have hprofile := profileSlope_bounds hscalePositive.le height
    have hfraction := heightFraction_nonneg (profileLapse scale) height point.2
    have hfractionUpper : heightFraction (profileLapse scale) height point.2 ≤ 1 := by
      unfold heightFraction
      exact sub_le_self _ (inv_nonneg.mpr hdenominator.le)
    change 4 + logarithmicSlope (profileLapse scale) height *
      heightFraction (profileLapse scale) height point.2 ≤ _
    rw [logarithmicSlope_profileLapse]
    nlinarith [mul_nonneg hprofile.1 (sub_nonneg.mpr hfractionUpper)]
  have hdenominatorBound := profileHeight_denominator_le hscale hbound point hvalue
  have hproductBound : denominator * response ≤ boundDenominator := by
    calc
      denominator * response ≤ denominator * (4 + scale) :=
        mul_le_mul_of_nonneg_left hresponseBound hdenominator.le
      _ ≤ ((1 + Real.exp (8 * bound)) * (1 + ‖point.2‖)) * (4 + scale) :=
        mul_le_mul_of_nonneg_right hdenominatorBound (by linarith)
      _ = boundDenominator := by dsimp only [boundDenominator]; ring
  have hboundPositive : 0 < boundDenominator := by
    dsimp only [boundDenominator]
    positivity
  have hbound := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4)
    (mul_pos hdenominator hresponse) hproductBound
  change _ ≤ 4 / (denominator * response)
  calc
    _ = 4 / boundDenominator := by dsimp only [boundDenominator]; rw [div_div]
    _ ≤ _ := hbound

end

end JSPPenrose.CoupledWarp
