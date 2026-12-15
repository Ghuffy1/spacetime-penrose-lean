module

public import JSPPenrose.CoupledSpatialFlux
public import JSPPenrose.CoupledDenominatorGrowth
public import JSPPenrose.CoupledInverseFluxBound

/-! Uniform strong monotonicity of the actual profile flux on bounded slopes. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Metric Set
open scoped Topology RealInnerProductSpace

def profileCoercivity (scale valueBound slopeBound : ℝ) : ℝ :=
  (4 / ((4 + scale) * (1 + Real.exp (8 * valueBound)))) /
    (inverseFluxBound scale valueBound * (1 + slopeBound) ^ 2)

theorem profileCoercivity_pos (scale valueBound slopeBound : ℝ)
    (hscale : 4 ≤ scale) (hslopeBound : 0 ≤ slopeBound) :
    0 < profileCoercivity scale valueBound slopeBound := by
  unfold profileCoercivity
  exact div_pos (div_pos (by norm_num) (mul_pos (by linarith) (by positivity)))
    (mul_pos (inverseFluxBound_pos _ _) (sq_pos_of_pos (by positivity)))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private theorem profile_derivative_lower_bound
    (scale valueBound slopeBound : ℝ) (hscale : 4 ≤ scale)
    (hvalueBound : 0 ≤ valueBound) (hslopeBound : 0 ≤ slopeBound)
    (value : ℝ) (hvalue : |value| ≤ valueBound)
    (slope direction : V) (hslope : ‖slope‖ ≤ slopeBound) :
    ((4 / ((4 + scale) * (1 + Real.exp (8 * valueBound)))) /
      (inverseFluxBound scale valueBound * (1 + slopeBound) ^ 2)) * ‖direction‖ ^ 2 ≤
        inner ℝ direction
          (fderiv ℝ (fun vector : V => profileSpatialFlux scale (by linarith)
            (fun _ : Unit => value) () vector) slope direction) := by
  have hscalePositive : 0 < scale := by linarith only [hscale]
  let height := profileHeight scale hscalePositive (value, slope)
  let weight := fluxWeight (profileLapse scale) height slope
  let axial := axialCoefficient (profileLapse scale) height slope
  let lower := 4 / ((4 + scale) * (1 + Real.exp (8 * valueBound)))
  let inverseBound := inverseFluxBound scale valueBound
  let diameter := 1 + slopeBound
  have hweight : 0 < weight := fluxWeight_pos _ (profileLapse_pos scale) _ _
  have haxial : 0 < axial := axialCoefficient_pos _ (profileLapse_pos scale)
    (profileLapse_monotone hscalePositive.le) _ _
  have hlower : 0 < lower := by dsimp only [lower]; positivity
  have hinverseBound : 0 < inverseBound := inverseFluxBound_pos _ _
  have hdiameter : 0 < diameter := by dsimp only [diameter]; positivity
  have hsmallDiameter : 0 < 1 + ‖slope‖ := by positivity
  have hinverse : 1 / weight ≤ inverseBound * diameter := by
    have h := profileHeight_inverse_flux_le hscalePositive hvalueBound
      (value, slope) (abs_le.mp hvalue).1
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa only [diameter] using add_le_add (le_refl 1) hslope)
      hinverseBound.le)
  have hweightLower : 1 / (inverseBound * diameter) ≤ weight := by
    apply (div_le_iff₀ (mul_pos hinverseBound hdiameter)).mpr
    have h := (div_le_iff₀ hweight).mp hinverse
    nlinarith only [h]
  have haxialLower : lower / diameter ≤ axial := by
    have h := profileHeight_axial_lower_bound hscale hvalueBound (value, slope) (abs_le.mp hvalue).2
    apply (div_le_div_of_nonneg_left hlower.le hsmallDiameter
      (by simpa only [diameter] using add_le_add (le_refl 1) hslope)).trans h
  have hcoefficient : lower / (inverseBound * diameter ^ 2) ≤ weight * axial := by
    have hproduct := mul_le_mul hweightLower haxialLower
      (div_nonneg hlower.le hdiameter.le) hweight.le
    have hequal : (1 / (inverseBound * diameter)) * (lower / diameter) =
        lower / (inverseBound * diameter ^ 2) := by
      field_simp [hinverseBound.ne', hdiameter.ne']
    rwa [hequal] at hproduct
  have hprincipal := (coupledPrincipal_quadratic_bounds (profileLapse scale)
    (profileLapse_pos scale) (profileLapse_monotone hscalePositive.le) height slope direction).1
  have hderivative := hasFDerivAt_scalarFlux_slope (profileLapse scale) (profileLapse_contDiff scale)
    (profileLapse_pos scale) (profileLapse_monotone hscalePositive.le) (profileHeight scale hscalePositive)
    (profileHeight_equation scale hscalePositive) value slope
  change _ ≤ inner ℝ direction
    (fderiv ℝ (fun vector : V => scalarFlux (profileLapse scale)
      (profileHeight scale hscalePositive) (value, vector)) slope direction)
  rw [hderivative.fderiv, smul_apply, real_inner_smul_right]
  calc
    _ ≤ (weight * axial) * ‖direction‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoefficient (sq_nonneg _)
    _ = weight * (axial * ‖direction‖ ^ 2) := by ring
    _ ≤ weight * inner ℝ direction (coupledPrincipal (profileLapse scale) height slope direction) :=
      mul_le_mul_of_nonneg_left hprincipal hweight.le

theorem profile_bounded_slope_strongly_monotone
    (scale valueBound slopeBound : ℝ) (hscale : 4 ≤ scale)
    (hvalueBound : 0 ≤ valueBound) (hslopeBound : 0 ≤ slopeBound)
    (value : ℝ) (hvalue : |value| ≤ valueBound)
    (first second : V) (hfirst : ‖first‖ ≤ slopeBound) (hsecond : ‖second‖ ≤ slopeBound) :
    profileCoercivity scale valueBound slopeBound * ‖first - second‖ ^ 2 ≤ inner ℝ
      (profileSpatialFlux scale (by linarith) (fun _ : Unit => value) () first -
        profileSpatialFlux scale (by linarith) (fun _ : Unit => value) () second)
      (first - second) := by
  let ellipticity := profileCoercivity scale valueBound slopeBound
  let flux : V → V := profileSpatialFlux scale (by linarith) (fun _ : Unit => value) ()
  let direction := first - second
  let path : ℝ → V := fun time => second + time • direction
  let pairing : ℝ → ℝ := fun time => inner ℝ (flux (path time)) direction
  have hpath (time : ℝ) : HasDerivAt path direction time := by
    simpa only [path, id_eq, one_smul] using
      ((hasDerivAt_id time).smul_const direction).const_add second
  have hflux (slope : V) : HasFDerivAt flux
      (fluxWeight (profileLapse scale) (profileHeight scale (by linarith) (value, slope)) slope •
        coupledPrincipal (profileLapse scale) (profileHeight scale (by linarith) (value, slope)) slope) slope :=
    hasFDerivAt_scalarFlux_slope (profileLapse scale) (profileLapse_contDiff scale)
      (profileLapse_pos scale) (profileLapse_monotone (by linarith))
      (profileHeight scale (by linarith)) (profileHeight_equation scale (by linarith)) value slope
  have hpairing (time : ℝ) : HasDerivAt pairing
      (inner ℝ (fderiv ℝ flux (path time) direction) direction) time := by
    have h := (hflux (path time)).comp_hasDerivAt time (hpath time)
    simpa only [pairing, Function.comp_apply, (hflux (path time)).fderiv, inner_zero_right, zero_add]
      using h.inner ℝ (hasDerivAt_const time direction)
  have hpathBound {time : ℝ} (htime : time ∈ Icc (0 : ℝ) 1) : ‖path time‖ ≤ slopeBound := by
    have hfirstBall : first ∈ closedBall (0 : V) slopeBound := by
      simpa only [mem_closedBall, dist_zero_right] using hfirst
    have hsecondBall : second ∈ closedBall (0 : V) slopeBound := by
      simpa only [mem_closedBall, dist_zero_right] using hsecond
    have h := (convex_closedBall (0 : V) slopeBound).add_smul_sub_mem hsecondBall hfirstBall htime
    simpa only [path, direction, mem_closedBall, dist_zero_right] using h
  have hcomparison := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv
    (fun time _ => (hpairing time).continuousAt.continuousWithinAt)
    (fun time _ => (hpairing time).differentiableAt.differentiableWithinAt)
    (C := ellipticity * ‖direction‖ ^ 2)
    (fun time htime => by
      rw [(hpairing time).deriv, real_inner_comm]
      exact profile_derivative_lower_bound scale valueBound slopeBound hscale hvalueBound hslopeBound
        value hvalue (path time) direction (hpathBound (interior_subset htime)))
    0 (by simp) 1 (by simp) (by norm_num)
  have hzero : path 0 = second := by simp only [path, zero_smul, add_zero]
  have hone : path 1 = first := by simp only [path, direction, one_smul]; abel
  simpa only [pairing, hzero, hone, flux, direction, sub_zero, mul_one, inner_sub_left]
    using hcomparison

theorem exists_profile_bounded_slope_coercivity
    (scale valueBound slopeBound : ℝ) (hscale : 4 ≤ scale)
    (hvalueBound : 0 ≤ valueBound) (hslopeBound : 0 ≤ slopeBound) :
    ∃ ellipticity > (0 : ℝ), ∀ value : ℝ, |value| ≤ valueBound →
      ∀ first second : V, ‖first‖ ≤ slopeBound → ‖second‖ ≤ slopeBound →
        ellipticity * ‖first - second‖ ^ 2 ≤ inner ℝ
          (profileSpatialFlux scale (by linarith) (fun _ : Unit => value) () first -
            profileSpatialFlux scale (by linarith) (fun _ : Unit => value) () second)
          (first - second) :=
  ⟨profileCoercivity scale valueBound slopeBound, profileCoercivity_pos _ _ _ hscale hslopeBound,
    profile_bounded_slope_strongly_monotone scale valueBound slopeBound hscale hvalueBound hslopeBound⟩

end

end JSPPenrose.CoupledWarp
