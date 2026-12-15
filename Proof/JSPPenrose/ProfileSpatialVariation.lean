module

public import JSPPenrose.CoupledSpatialFlux

/-! Variation of the actual profile flux in its prescribed scalar input. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Set
open scoped ContDiff RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem profileSpatialFlux_prescribed_difference (scale : ℝ) (hscale : 0 < scale)
    (first second : ℝ) (slope : V) :
    ‖scalarFlux (profileLapse scale) (profileHeight scale hscale) (first, slope) -
        scalarFlux (profileLapse scale) (profileHeight scale hscale) (second, slope)‖ ≤
      (scale * Real.exp 1) * ‖slope‖ * |first - second| := by
  let derivative := fun value =>
    (logarithmicSlope (profileLapse scale) (profileHeight scale hscale (value, slope)) *
      axialCoefficient (profileLapse scale) (profileHeight scale hscale (value, slope)) slope) •
        normalizedSlope (profileLapse scale) (profileHeight scale hscale (value, slope)) slope
  have hderivative (value : ℝ) :
      HasDerivAt (fun value => scalarFlux (profileLapse scale)
        (profileHeight scale hscale) (value, slope)) (derivative value) value :=
    hasDerivAt_scalarFlux_value (profileLapse scale) (profileLapse_contDiff scale)
      (profileLapse_pos scale) (profileLapse_monotone hscale.le)
      (profileHeight scale hscale) (profileHeight_equation scale hscale) value slope
  have hbound (value : ℝ) : ‖derivative value‖ ≤ (scale * Real.exp 1) * ‖slope‖ := by
    let height := profileHeight scale hscale (value, slope)
    have hslope := profileSlope_bounds hscale.le height
    have haxial := axialCoefficient_pos (profileLapse scale) (profileLapse_pos scale)
      (profileLapse_monotone hscale.le) height slope
    have haxialUpper := axialCoefficient_le_one (profileLapse scale) (profileLapse_pos scale)
      (profileLapse_monotone hscale.le) height slope
    have hweight := fluxWeight_pos (profileLapse scale) (profileLapse_pos scale) height slope
    have hweightUpper : fluxWeight (profileLapse scale) height slope ≤ Real.exp 1 :=
      (fluxWeight_le_lapse (profileLapse scale) (profileLapse_pos scale) height slope).trans
        (profileLapse_le_exp_one hscale height)
    have hlog : logarithmicSlope (profileLapse scale) height = profileSlope scale height :=
      logarithmicSlope_profileLapse scale height
    have hfactor : profileSlope scale height *
        axialCoefficient (profileLapse scale) height slope ≤ scale := by
      calc
        _ ≤ scale * 1 := mul_le_mul hslope.2 haxialUpper haxial.le hscale.le
        _ = scale := mul_one _
    change ‖(logarithmicSlope (profileLapse scale) height *
      axialCoefficient (profileLapse scale) height slope) •
        (fluxWeight (profileLapse scale) height slope • slope)‖ ≤ _
    simp only [norm_smul, Real.norm_eq_abs, hlog,
      abs_of_nonneg (mul_nonneg hslope.1 haxial.le), abs_of_pos hweight]
    calc
      _ = (profileSlope scale height * axialCoefficient (profileLapse scale) height slope *
          fluxWeight (profileLapse scale) height slope) * ‖slope‖ := by ring
      _ ≤ (scale * Real.exp 1) * ‖slope‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hfactor hweightUpper hweight.le hscale.le)
          (norm_nonneg _)
  have hcomparison := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun value _ => (hderivative value).hasDerivWithinAt)
    (fun value _ => hbound value) (mem_univ second) (mem_univ first)
  simpa only [Real.norm_eq_abs] using hcomparison

def viscousProfileFlux (scale : ℝ) (hscale : 0 < scale) (viscosity value : ℝ) (slope : V) : V :=
  scalarFlux (profileLapse scale) (profileHeight scale hscale) (value, slope) + viscosity • slope

theorem viscousProfileFlux_zero (scale : ℝ) (hscale : 0 < scale) (viscosity value : ℝ) :
    viscousProfileFlux (V := V) scale hscale viscosity value 0 = 0 := by
  simpa only [viscousProfileFlux, scalarFlux, normalizedSlope, smul_zero, add_zero]

theorem viscousProfileFlux_lipschitz (scale : ℝ) (hscale : 0 < scale)
    (viscosity value : ℝ) (first second : V) :
    ‖viscousProfileFlux scale hscale viscosity value first -
        viscousProfileFlux scale hscale viscosity value second‖ ≤
      (Real.exp 1 + |viscosity|) * ‖first - second‖ := by
  have hprofile := (profileSpatialFlux_lipschitz scale hscale
    (fun _ : Unit => value) ()).norm_sub_le first second
  have hprofileBound :
      ‖scalarFlux (profileLapse scale) (profileHeight scale hscale) (value, first) -
        scalarFlux (profileLapse scale) (profileHeight scale hscale) (value, second)‖ ≤
        Real.exp 1 * ‖first - second‖ := by
    exact hprofile
  have hsplit : viscousProfileFlux scale hscale viscosity value first -
      viscousProfileFlux scale hscale viscosity value second =
      (scalarFlux (profileLapse scale) (profileHeight scale hscale) (value, first) -
        scalarFlux (profileLapse scale) (profileHeight scale hscale) (value, second)) +
          viscosity • (first - second) := by
    simp only [viscousProfileFlux, smul_sub]
    abel
  rw [hsplit]
  calc
    _ ≤ ‖scalarFlux (profileLapse scale) (profileHeight scale hscale) (value, first) -
        scalarFlux (profileLapse scale) (profileHeight scale hscale) (value, second)‖ +
          ‖viscosity • (first - second)‖ := norm_add_le _ _
    _ ≤ Real.exp 1 * ‖first - second‖ + |viscosity| * ‖first - second‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using
        add_le_add hprofileBound (le_refl ‖viscosity • (first - second)‖)
    _ = _ := by ring

theorem viscousProfileFlux_norm_le (scale : ℝ) (hscale : 0 < scale)
    (viscosity value : ℝ) (slope : V) :
    ‖viscousProfileFlux scale hscale viscosity value slope‖ ≤
      (Real.exp 1 + |viscosity|) * ‖slope‖ := by
  simpa only [viscousProfileFlux_zero, sub_zero] using
    viscousProfileFlux_lipschitz scale hscale viscosity value slope 0

theorem viscousProfileFlux_prescribed_difference (scale : ℝ) (hscale : 0 < scale)
    (viscosity first second : ℝ) (slope : V) :
    ‖viscousProfileFlux scale hscale viscosity first slope -
        viscousProfileFlux scale hscale viscosity second slope‖ ≤
      (scale * Real.exp 1) * ‖slope‖ * |first - second| := by
  have hcancel : viscousProfileFlux scale hscale viscosity first slope -
      viscousProfileFlux scale hscale viscosity second slope =
      scalarFlux (profileLapse scale) (profileHeight scale hscale) (first, slope) -
        scalarFlux (profileLapse scale) (profileHeight scale hscale) (second, slope) := by
    simp only [viscousProfileFlux]
    abel
  rw [hcancel]
  exact profileSpatialFlux_prescribed_difference scale hscale first second slope

end

end JSPPenrose.CoupledWarp
