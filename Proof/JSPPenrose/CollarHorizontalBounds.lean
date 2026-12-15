module

public import JSPPenrose.CollarPrimitive
public import Mathlib.Topology.Order.Compact

/-!
Horizontal C2 estimates for an actual collar primitive. A compact set of
profile parameters determines the common constant before any smooth time
curve through that set or any scale is chosen.
-/

@[expose] public section

namespace JSPPenrose.CollarConstraint

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval ContDiff

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem timePrimitive_norm_le_of_bound (integrand : ℝ → E → F)
    (constant time : ℝ) (point : E) (hconstant : 0 ≤ constant) (htime : time ∈ Icc (0 : ℝ) 1)
    (hbound : ∀ parameter ∈ Icc (0 : ℝ) 1, ‖integrand parameter point‖ ≤ constant) :
    ‖timePrimitive integrand time point‖ ≤ constant := by
  have hintegral : ‖timePrimitive integrand time point‖ ≤ constant * |time - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro parameter hparameter
    rw [uIoc_of_le htime.1] at hparameter
    exact hbound parameter ⟨hparameter.1.le, hparameter.2.trans htime.2⟩
  rw [sub_zero, abs_of_nonneg htime.1] at hintegral
  exact hintegral.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left htime.2 hconstant)

def scaledTimePrimitive (profile : P → E → F) (curve : ℝ → P)
    (scale time : ℝ) (point : E) : F :=
  (-scale) • timePrimitive (fun parameter => profile (curve parameter)) time point

theorem scaledTimePrimitive_horizontal_derivatives (profile : P → E → F)
    (hprofile : ContDiff ℝ ∞ (Function.uncurry profile)) (curve : ℝ → P)
    (hcurve : ContDiff ℝ ∞ curve) (scale time : ℝ) (point : E) :
    fderiv ℝ (scaledTimePrimitive profile curve scale time) point =
      (-scale) • timePrimitive (fun parameter point =>
        fderiv ℝ (profile (curve parameter)) point) time point ∧
    fderiv ℝ (fderiv ℝ (scaledTimePrimitive profile curve scale time)) point =
      (-scale) • timePrimitive (fun parameter point =>
        fderiv ℝ (fderiv ℝ (profile (curve parameter))) point) time point := by
  have hintegrand : ContDiff ℝ ∞
      (fun pair : ℝ × E => profile (curve pair.1) pair.2) :=
    hprofile.comp ((hcurve.comp contDiff_fst).prodMk contDiff_snd)
  have hfirst : fderiv ℝ (scaledTimePrimitive profile curve scale time) =
      (-scale) • fderiv ℝ (timePrimitive (fun parameter => profile (curve parameter)) time) := by
    change fderiv ℝ ((-scale) • timePrimitive (fun parameter => profile (curve parameter)) time) = _
    exact fderiv_const_smul_field (-scale)
  constructor
  · rw [hfirst]
    change (-scale) • fderiv ℝ (timePrimitive (fun parameter => profile (curve parameter)) time) point = _
    exact congrArg (fun derivative : E →L[ℝ] F => (-scale) • derivative)
      (fderiv_timePrimitive _ hintegrand time point)
  · have hsecond : fderiv ℝ (fderiv ℝ (scaledTimePrimitive profile curve scale time)) =
        (-scale) • fderiv ℝ
          (fderiv ℝ (timePrimitive (fun parameter => profile (curve parameter)) time)) := by
      rw [hfirst]
      simpa +instances only using!
        (fderiv_const_smul_field (𝕜 := ℝ) (E := E) (F := E →L[ℝ] F)
          (f := fderiv ℝ (timePrimitive (fun parameter => profile (curve parameter)) time))
          (-scale))
    rw [hsecond]
    change (-scale) • fderiv ℝ
      (fderiv ℝ (timePrimitive (fun parameter => profile (curve parameter)) time)) point = _
    exact congrArg (fun derivative : E →L[ℝ] E →L[ℝ] F => (-scale) • derivative)
      (second_fderiv_timePrimitive _ hintegrand time point)

theorem exists_uniform_horizontal_C2_primitive_bound
    (profile : P → E → F) (hprofile : ContDiff ℝ ∞ (Function.uncurry profile))
    {parameters : Set P} {points : Set E}
    (hparameters : IsCompact parameters) (hpoints : IsCompact points) :
    ∃ constant : ℝ, 0 < constant ∧ ∀ curve : ℝ → P, ContDiff ℝ ∞ curve →
      (∀ time ∈ Icc (0 : ℝ) 1, curve time ∈ parameters) →
      ∀ scale : ℝ, 0 ≤ scale → ∀ time ∈ Icc (0 : ℝ) 1, ∀ point ∈ points,
        ‖scaledTimePrimitive profile curve scale time point‖ ≤ scale * constant ∧
        ‖fderiv ℝ (scaledTimePrimitive profile curve scale time) point‖ ≤ scale * constant ∧
        ‖fderiv ℝ (fderiv ℝ (scaledTimePrimitive profile curve scale time)) point‖ ≤
          scale * constant := by
  have hfirst := horizontal_fderiv_smooth profile hprofile
  have hsecond := horizontal_fderiv_smooth
    (fun parameter point => fderiv ℝ (profile parameter) point) hfirst
  have hcompact := hparameters.prod hpoints
  obtain ⟨boundZero, hboundZero⟩ := hcompact.bddAbove_image hprofile.continuous.norm.continuousOn
  obtain ⟨boundOne, hboundOne⟩ := hcompact.bddAbove_image hfirst.continuous.norm.continuousOn
  obtain ⟨boundTwo, hboundTwo⟩ := hcompact.bddAbove_image hsecond.continuous.norm.continuousOn
  let constant := |boundZero| + |boundOne| + |boundTwo| + 1
  have hconstant : 0 < constant := by
    dsimp only [constant]
    linarith only [abs_nonneg boundZero, abs_nonneg boundOne, abs_nonneg boundTwo]
  have hzero : boundZero ≤ constant := by
    dsimp only [constant]
    linarith only [le_abs_self boundZero, abs_nonneg boundOne, abs_nonneg boundTwo]
  have hone : boundOne ≤ constant := by
    dsimp only [constant]
    linarith only [le_abs_self boundOne, abs_nonneg boundZero, abs_nonneg boundTwo]
  have htwo : boundTwo ≤ constant := by
    dsimp only [constant]
    linarith only [le_abs_self boundTwo, abs_nonneg boundZero, abs_nonneg boundOne]
  refine ⟨constant, hconstant, ?_⟩
  intro curve hcurve hcurveRange scale hscale time htime point hpoint
  have hvalueBound (parameter : ℝ) (hparameter : parameter ∈ Icc (0 : ℝ) 1) :
      ‖profile (curve parameter) point‖ ≤ constant :=
    by
      simpa +instances only [Function.uncurry] using
        (hboundZero (mem_image_of_mem _
          (show (curve parameter, point) ∈ parameters ×ˢ points from
            ⟨hcurveRange parameter hparameter, hpoint⟩))).trans hzero
  have hfirstBound (parameter : ℝ) (hparameter : parameter ∈ Icc (0 : ℝ) 1) :
      ‖fderiv ℝ (profile (curve parameter)) point‖ ≤ constant :=
    by
      simpa +instances only [Function.uncurry] using
        (hboundOne (mem_image_of_mem _
          (show (curve parameter, point) ∈ parameters ×ˢ points from
            ⟨hcurveRange parameter hparameter, hpoint⟩))).trans hone
  have hsecondBound (parameter : ℝ) (hparameter : parameter ∈ Icc (0 : ℝ) 1) :
      ‖fderiv ℝ (fderiv ℝ (profile (curve parameter))) point‖ ≤ constant :=
    by
      simpa +instances only [Function.uncurry] using
        (hboundTwo (mem_image_of_mem _
          (show (curve parameter, point) ∈ parameters ×ˢ points from
            ⟨hcurveRange parameter hparameter, hpoint⟩))).trans htwo
  have hvalueIntegral := timePrimitive_norm_le_of_bound
    (fun parameter => profile (curve parameter)) constant time point hconstant.le htime hvalueBound
  have hfirstIntegral := timePrimitive_norm_le_of_bound
    (fun parameter point => fderiv ℝ (profile (curve parameter)) point)
    constant time point hconstant.le htime hfirstBound
  have hsecondIntegral := timePrimitive_norm_le_of_bound
    (fun parameter point => fderiv ℝ (fderiv ℝ (profile (curve parameter))) point)
    constant time point hconstant.le htime hsecondBound
  have hderivatives := scaledTimePrimitive_horizontal_derivatives profile hprofile curve hcurve scale time point
  refine ⟨?_, ?_, ?_⟩
  · change ‖(-scale) • timePrimitive (fun parameter => profile (curve parameter)) time point‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hscale]
    exact mul_le_mul_of_nonneg_left hvalueIntegral hscale
  · rw [hderivatives.1, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hscale]
    exact mul_le_mul_of_nonneg_left hfirstIntegral hscale
  · rw [hderivatives.2]
    have hscaled := ContinuousLinearMap.opNorm_smul_le (𝕜' := ℝ) (-scale)
      (timePrimitive (fun parameter point =>
        fderiv ℝ (fderiv ℝ (profile (curve parameter))) point) time point)
    have hscaledBound : ‖(-scale) • timePrimitive (fun parameter point =>
        fderiv ℝ (fderiv ℝ (profile (curve parameter))) point) time point‖ ≤
        scale * ‖timePrimitive (fun parameter point =>
          fderiv ℝ (fderiv ℝ (profile (curve parameter))) point) time point‖ := by
      simpa +instances only [Real.norm_eq_abs, abs_neg, abs_of_nonneg hscale] using! hscaled
    exact hscaledBound.trans (mul_le_mul_of_nonneg_left hsecondIntegral hscale)

theorem exists_uniform_small_horizontal_C2_primitive
    (profile : P → E → F) (hprofile : ContDiff ℝ ∞ (Function.uncurry profile))
    {parameters : Set P} {points : Set E}
    (hparameters : IsCompact parameters) (hpoints : IsCompact points)
    (error : ℝ) (herror : 0 < error) :
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ curve : ℝ → P, ContDiff ℝ ∞ curve →
      (∀ time ∈ Icc (0 : ℝ) 1, curve time ∈ parameters) →
      ∀ scale : ℝ, 0 ≤ scale → scale < threshold →
        ∀ time ∈ Icc (0 : ℝ) 1, ∀ point ∈ points,
          ‖scaledTimePrimitive profile curve scale time point‖ < error ∧
          ‖fderiv ℝ (scaledTimePrimitive profile curve scale time) point‖ < error ∧
          ‖fderiv ℝ (fderiv ℝ (scaledTimePrimitive profile curve scale time)) point‖ < error := by
  obtain ⟨constant, hconstant, hbounds⟩ :=
    exists_uniform_horizontal_C2_primitive_bound profile hprofile hparameters hpoints
  refine ⟨error / constant, div_pos herror hconstant, ?_⟩
  intro curve hcurve hcurveRange scale hscale hscaleSmall time htime point hpoint
  have hproduct : scale * constant < error := (lt_div_iff₀ hconstant).mp hscaleSmall
  have h := hbounds curve hcurve hcurveRange scale hscale time htime point hpoint
  exact ⟨h.1.trans_lt hproduct, h.2.1.trans_lt hproduct, h.2.2.trans_lt hproduct⟩

end

end JSPPenrose.CollarConstraint
