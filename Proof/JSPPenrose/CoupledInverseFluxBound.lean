module

public import JSPPenrose.CoupledProfileHeight
public import JSPPenrose.CoupledScalarFlux

/-!
The inverse flux weight of the actual implicit profile grows at most
linearly in the slope norm when the prescribed value is bounded below.
-/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def inverseFluxBound (scale bound : ℝ) : ℝ :=
  2 * (1 + Real.exp (scale * (bound + Real.log 2 / 8)))

theorem inverseFluxBound_pos (scale bound : ℝ) : 0 < inverseFluxBound scale bound := by
  unfold inverseFluxBound
  positivity

theorem profileHeight_inverse_flux_le {scale bound : ℝ} (hscale : 0 < scale)
    (hbound : 0 ≤ bound) (point : ℝ × V) (hvalue : -bound ≤ point.1) :
    1 / fluxWeight (profileLapse scale) (profileHeight scale hscale point) point.2 ≤
      inverseFluxBound scale bound * (1 + ‖point.2‖) := by
  let height := profileHeight scale hscale point
  let lapseValue := profileLapse scale height
  let denominator := heightDenominator (profileLapse scale) height point.2
  let slope := ‖point.2‖
  let exponent := Real.exp (scale * (bound + Real.log 2 / 8))
  have hlapse : 0 < lapseValue := profileLapse_pos scale height
  have hdenominator : 0 < denominator := heightDenominator_pos _ _ _
  have hslope : 0 ≤ slope := norm_nonneg _
  have hexponent : 0 < exponent := Real.exp_pos _
  have hroot : 0 < Real.sqrt denominator := Real.sqrt_pos.mpr hdenominator
  have hdenominatorEq : denominator = 1 + (lapseValue * slope) ^ 2 := by
    dsimp only [denominator, heightDenominator, lapseValue, slope]
    ring
  have hinverse :
      1 / fluxWeight (profileLapse scale) height point.2 = Real.sqrt denominator / lapseValue := by
    change 1 / (lapseValue / Real.sqrt denominator) = Real.sqrt denominator / lapseValue
    field_simp [hlapse.ne', hroot.ne']
  rw [hinverse]
  change Real.sqrt denominator / lapseValue ≤ 2 * (1 + exponent) * (1 + slope)
  by_cases hlarge : 1 ≤ lapseValue * slope
  · have hproduct : 0 ≤ lapseValue * slope := mul_nonneg hlapse.le hslope
    have hrootBound : Real.sqrt denominator ≤ 2 * (lapseValue * slope) := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · rw [hdenominatorEq]
        nlinarith [sq_nonneg (lapseValue * slope - 1)]
    have hquotient : Real.sqrt denominator / lapseValue ≤ 2 * slope := by
      apply (div_le_iff₀ hlapse).mpr
      nlinarith only [hrootBound]
    apply hquotient.trans
    nlinarith [mul_nonneg hexponent.le hslope]
  · have hsmall : lapseValue * slope ≤ 1 := (lt_of_not_ge hlarge).le
    have hproduct : 0 ≤ lapseValue * slope := mul_nonneg hlapse.le hslope
    have hdenominatorBound : denominator ≤ 2 := by
      rw [hdenominatorEq]
      nlinarith [mul_nonneg hproduct (sub_nonneg.mpr hsmall)]
    have hrootBound : Real.sqrt denominator ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hlogBound : Real.log denominator ≤ Real.log 2 :=
      Real.log_le_log hdenominator hdenominatorBound
    have hequation := profileHeight_equation scale hscale point
    change height + Real.log denominator / 8 = point.1 at hequation
    have hheight : -(bound + Real.log 2 / 8) ≤ height := by linarith
    have hbase : -(bound + Real.log 2 / 8) ≤ 0 := by
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    have hlower : Real.exp (scale * -(bound + Real.log 2 / 8)) ≤ lapseValue := by
      have hmonotone := profileLapse_monotone hscale.le hheight
      rw [profileLapse_of_nonpos hscale.le hbase] at hmonotone
      exact hmonotone
    have hreciprocal :
        Real.exp (scale * -(bound + Real.log 2 / 8)) * exponent = 1 := by
      dsimp only [exponent]
      have hzero : scale * -(bound + Real.log 2 / 8) +
          scale * (bound + Real.log 2 / 8) = 0 := by ring
      rw [← Real.exp_add, hzero, Real.exp_zero]
    have hone : 1 ≤ lapseValue * exponent := by
      have hmul := mul_le_mul_of_nonneg_right hlower hexponent.le
      rwa [hreciprocal] at hmul
    have hquotient : Real.sqrt denominator / lapseValue ≤ 2 * exponent := by
      apply (div_le_iff₀ hlapse).mpr
      nlinarith only [hrootBound, hone]
    apply hquotient.trans
    nlinarith [mul_nonneg hexponent.le hslope]

end

end JSPPenrose.CoupledWarp
